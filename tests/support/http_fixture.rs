use std::{
    io::{self, BufRead, BufReader, Read, Write},
    net::{SocketAddr, TcpListener, TcpStream},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc::{Receiver, Sender, channel},
    },
    thread,
    time::Duration,
};

#[derive(Clone, Debug)]
pub(super) struct Request {
    pub method: String,
    pub target: String,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

#[derive(Default)]
pub(super) struct Reply {
    pub status: u16,
    pub headers: Vec<(&'static str, &'static str)>,
    pub body: Vec<u8>,
    /// Bytes that the declared length has beyond `body`: the connection closes before them.
    pub undelivered: usize,
}

pub(super) struct HttpFixture {
    pub address: SocketAddr,
    received: Receiver<Request>,
    shutdown: Arc<AtomicBool>,
}

impl HttpFixture {
    pub(super) fn new(
        handler: impl Fn(&Request) -> Reply + Send + Sync + 'static,
    ) -> io::Result<Self> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let address = listener.local_addr()?;
        let shutdown = Arc::new(AtomicBool::new(false));
        let (log, received) = channel();
        let (stop, handler) = (shutdown.clone(), Arc::new(handler));
        thread::spawn(move || {
            for stream in listener.incoming() {
                if stop.load(Ordering::Relaxed) {
                    break;
                }
                let (handler, log) = (handler.clone(), log.clone());
                thread::spawn(move || {
                    if let Err(error) = stream.and_then(|stream| serve(&stream, &*handler, &log)) {
                        eprintln!("HTTP fixture: {error}");
                    }
                });
            }
        });
        Ok(Self {
            address,
            received,
            shutdown,
        })
    }

    /// The requests received since the last call.
    pub(super) fn requests(&self) -> Vec<Request> {
        self.received.try_iter().collect()
    }
}

impl Drop for HttpFixture {
    fn drop(&mut self) {
        self.shutdown.store(true, Ordering::Relaxed);
        let _ = TcpStream::connect(self.address);
    }
}

fn serve(
    mut stream: &TcpStream,
    handler: &impl Fn(&Request) -> Reply,
    log: &Sender<Request>,
) -> io::Result<()> {
    let request = read_request(stream)?;
    let reply = handler(&request);
    log.send(request).map_err(io::Error::other)?;
    write!(
        stream,
        "HTTP/1.1 {} Test\r\nContent-Length: {}\r\nConnection: close\r\n",
        reply.status,
        reply.body.len() + reply.undelivered
    )?;
    for (name, value) in reply.headers {
        write!(stream, "{name}: {value}\r\n")?;
    }
    stream.write_all(b"\r\n")?;
    stream.write_all(&reply.body)
}

fn read_request(stream: &TcpStream) -> io::Result<Request> {
    let malformed = || io::Error::from(io::ErrorKind::InvalidData);
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    let mut reader = BufReader::new(stream);
    let first = read_line(&mut reader)?;
    let mut words = first.split_whitespace().map(str::to_owned);
    let method = words.next().ok_or_else(malformed)?;
    let target = words.next().ok_or_else(malformed)?;
    let mut headers = Vec::new();
    while let Some((name, value)) = read_line(&mut reader)?.split_once(':') {
        headers.push((name.to_ascii_lowercase(), value.trim().to_owned()));
    }
    let header = |wanted: &str| {
        headers
            .iter()
            .find_map(|(name, value)| (name == wanted).then_some(value.as_str()))
    };
    let mut body = Vec::new();
    if header("transfer-encoding").is_some_and(|value| value.eq_ignore_ascii_case("chunked")) {
        loop {
            let size = read_line(&mut reader)?;
            let size = size.split(';').next().unwrap_or_default();
            let size = u64::from_str_radix(size, 16).map_err(io::Error::other)?;
            read_body(&mut reader, size, &mut body)?;
            if !read_line(&mut reader)?.is_empty() {
                return Err(malformed());
            }
            if size == 0 {
                break;
            }
        }
    } else if let Some(length) = header("content-length") {
        let length = length.parse().map_err(io::Error::other)?;
        read_body(&mut reader, length, &mut body)?;
    }
    Ok(Request {
        method,
        target,
        headers,
        body,
    })
}

fn read_line(reader: &mut impl BufRead) -> io::Result<String> {
    let mut line = String::new();
    reader.read_line(&mut line)?;
    Ok(line.trim_end().to_owned())
}

fn read_body(reader: &mut impl BufRead, length: u64, body: &mut Vec<u8>) -> io::Result<()> {
    if reader.take(length).read_to_end(body)? as u64 == length {
        Ok(())
    } else {
        Err(io::ErrorKind::UnexpectedEof.into())
    }
}
