//! At the first cyclic header serialize both the initial edge and every
//! backedge as parallel transfers. The block itself still binds its arguments.
use super::super::data::Header;
use super::*;

fn header(body: &[MirOp]) -> Option<(usize, usize)> {
    let mut positions = HashMap::new();
    let mut first = None;
    for (i, op) in body.iter().enumerate() {
        match op {
            MirOp::Block(label, _) => {
                positions.insert(*label, i);
            }
            MirOp::Br(edge) => {
                if let Some(&position) = positions.get(&edge.label)
                    && first.is_none_or(|(earlier, _)| position < earlier)
                {
                    first = Some((position, edge.label));
                }
            }
            _ => {}
        }
    }
    first
}

impl Capture<'_> {
    pub(super) fn cut_loop(&mut self) -> Option<Vec<Option<Kind>>> {
        let Some((at, label)) = header(&self.body) else {
            return Some(Vec::new());
        };
        let body = std::mem::take(&mut self.body);
        let MirOp::Block(_, params) = &body[at] else {
            return None;
        };
        let width = params.len();
        let cells: Vec<_> = body[..at]
            .iter()
            .filter_map(|op| match op {
                MirOp::Cell(id, _, _) => Some(*id),
                _ => None,
            })
            .collect();
        let mut kinds = Vec::new();
        for &id in params.iter().chain(&cells) {
            let Definition::Value(value) = self.values.get_index(id)? else {
                return None;
            };
            kinds.push(self.kind(value.get_type(self.ctx)));
        }
        let resume = self.blocks.len();
        let test = self.step();
        self.body.push(MirOp::Header(test, Header::Resuming));
        self.body.push(MirOp::CondBr(
            test,
            Edge {
                label: resume,
                args: Vec::new(),
            },
            Edge {
                label: 0,
                args: Vec::new(),
            },
        ));
        self.body.push(MirOp::Block(0, Vec::new()));
        for (i, op) in body.into_iter().enumerate() {
            if i == at {
                self.body.push(MirOp::Block(resume, Vec::new()));
                let mut args = Vec::new();
                for slot in 0..width {
                    let id = self.step();
                    self.body.push(MirOp::Header(id, Header::Slot(slot)));
                    args.push(id);
                }
                for (offset, &cell) in cells.iter().enumerate() {
                    self.body
                        .push(MirOp::Header(cell, Header::Slot(width + offset)));
                }
                self.body.push(MirOp::Br(Edge { label, args }));
            }
            match op {
                MirOp::Br(edge) if edge.label == label => {
                    (edge.args.len() == width).then_some(())?;
                    let values = edge.args.into_iter().chain(cells.iter().copied());
                    let slots = values
                        .enumerate()
                        .map(|(name, value)| Slot { name, value })
                        .collect();
                    let row = self.row(slots);
                    self.body.push(MirOp::Backedge(row));
                }
                MirOp::CondBr(_, ref a, ref b) if a.label == label || b.label == label => {
                    return None;
                }
                _ => self.body.push(op),
            }
        }
        Some(kinds)
    }
}
