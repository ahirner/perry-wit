use super::execute;
use crate::{
    node_oracle,
    random_records::{CALLEES, PROGRAMS, program},
};
use anyhow::Result;
use std::fmt::Write;

#[tokio::test(flavor = "multi_thread")]
async fn random_programs_agree_with_node_on_every_input() -> Result<()> {
    const BATCH: u64 = 100;
    let batches: Vec<_> = (0..PROGRAMS)
        .step_by(BATCH as usize)
        .map(|first| {
            tokio::spawn(async move {
                let script = script(first..first + BATCH)?;
                let run = execute(&script).await?;
                assert!(run.ok, "{}", run.stderr);
                let expected = node_oracle::run(&script)?;
                for (actual, expected) in run.stdout.lines().zip(expected.lines()) {
                    assert_eq!(actual, expected);
                }
                assert_eq!(run.stdout.lines().count(), expected.lines().count());
                anyhow::Ok(())
            })
        })
        .collect();
    for batch in batches {
        batch.await??;
    }
    Ok(())
}

fn script(seeds: std::ops::Range<u64>) -> Result<String> {
    let mut script = format!("{CALLEES}\n");
    for seed in seeds {
        let text = program(&format!("f{seed}"), seed);
        writeln!(
            script,
            "{text}
for (let m = 0; m < 8; m++) {{
    trace = 0;
    try {{
        const result = f{seed}((m & 1) !== 0, (m & 2) !== 0, (m & 4) !== 0, m - 3);
        console.log({seed}, m, JSON.stringify(result), trace);
    }} catch (error) {{
        console.log({seed}, m, String(error), trace);
    }}
}}"
        )?;
    }
    Ok(script)
}
