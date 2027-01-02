use super::execute;
use anyhow::Result;

#[path = "../../support/loops.rs"]
mod programs;

#[tokio::test(flavor = "current_thread")]
async fn loop_exits_and_retained_bindings_agree_with_node() -> Result<()> {
    let capture = "capture(4); console.log(first());";
    for (program, calls, output) in [
        (
            programs::WHILE,
            "console.log(sum(0), sum(1), sum(3), sum(6));",
            "0 1 4 4\n",
        ),
        (
            programs::FOR,
            "console.log(count(0), count(3), count(4)); try { count(6); } catch (e) { console.log(e, trace); }",
            "0 17 5\n4 4\n",
        ),
        (programs::CALLER, "console.log(run(3), run(-1));", "0 -1\n"),
        (programs::VALUE, capture, "0\n"),
        (
            programs::FRESH,
            "console.log(capture(4), first());",
            "4 1\n",
        ),
        (programs::OUTER, capture, "4\n"),
        (programs::VAR, capture, "4\n"),
    ] {
        let source = format!("{program}\n{calls}");
        let expected = crate::node_oracle::run(&source)?;
        assert_eq!(expected, output, "{program}");
        let run = execute(&source).await?;
        assert!(run.ok, "{program}\n{}", run.stderr);
        assert_eq!(run.stdout, expected, "{program}");
    }
    Ok(())
}
