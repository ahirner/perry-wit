use super::execute;
use crate::{loops::LOOPS, node_oracle};
use anyhow::Result;
use std::fmt::Write;

#[tokio::test(flavor = "current_thread")]
async fn loops_agree_with_node() -> Result<()> {
    let mut script = String::new();
    for (name, text) in LOOPS {
        writeln!(
            script,
            "{text}
for (let n = -1; n < 12; n++) {{
    try {{ console.log('{name}', n, {name}(n)); }} catch (error) {{ console.log('{name}', n, 'throws', String(error)); }}
}}"
        )?;
    }
    let run = execute(&script).await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, node_oracle::run(&script)?);
    Ok(())
}
