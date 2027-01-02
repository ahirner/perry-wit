"""Run a verified validator on live compilations and isolated negative controls."""

import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FLAGS = ['--edition=2024', '--no-cheating', '--rlimit', '30']
WITNESSES = 'lower::tests::translation::witnesses'
PROGRAMS = 'lower::tests::translation::every_function_validates'
RANDOM = 'lower::tests::translation::random_programs'
CENSUS = 'lower::tests::translation::census::conformance_programs'
MUTANTS = 'lower::tests::translation::mutants::reject'


def tests(validator, *names, workspace=ROOT, rejected=None):
    result = subprocess.run(
        [
            'cargo',
            'test',
            '--locked',
            '--manifest-path',
            workspace / 'Cargo.toml',
            '-p',
            'perry-frontend',
            '--lib',
            '--',
            '--ignored',
            '--exact',
            *names,
            '--nocapture',
        ],
        env={**os.environ, 'PERRY_VALIDATOR': str(validator)},
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if rejected:
        if result.returncode == 101 and f'rejected export function {rejected}(' in result.stdout:
            return
        print(result.stdout)
        raise SystemExit(f'Expected the positive {rejected} witness to reject the mutant')
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    if f'test result: ok. {len(names)} passed' not in result.stdout:
        raise SystemExit(f'Missing one of the tests {names}')


def validator_controls(verus, scratch):
    (scratch / 'model').symlink_to(HERE.parent / 'model')
    source = scratch / 'refinement'
    shutil.copytree(HERE, source)
    path = source / 'validator.rs'
    text = path.read_text()
    if text.count('pub fn validate(') != 1:
        raise SystemExit('Missing or ambiguous validate function')
    start = text.index('\n{', text.index('pub fn validate(')) + 2
    end = text.index('\n}', start)

    path.write_text(text[:start] + '\n    Verdict::Proven' + text[end:])
    result = subprocess.run(
        [verus, *FLAGS, '--multiple-errors', '5', '--crate-type', 'lib', source / 'verify.rs'],
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if not (
        result.returncode
        and 'postcondition not satisfied' in result.stdout
        and 'validator.rs:' in result.stdout
        and 'refines(' in result.stdout
    ):
        print(result.stdout)
        raise SystemExit('Always accept must fail the universal agreement postcondition')
    print('Always accept failed the soundness proof', flush=True)

    # A validator that always rejects is sound. Only a real witness detects it.
    path.write_text(text[:start] + '\n    Verdict::Rejected' + text[end:])
    reject = scratch / 'reject'
    subprocess.run(
        [verus, '--edition=2024', '--compile', '--no-verify', source / 'verify.rs', '-o', reject],
        check=True,
    )
    tests(reject, WITNESSES, rejected='select')
    print('Always reject failed the positive witness', flush=True)


def compiler_control(validator, workspace):
    workspace.mkdir()
    for name in ('Cargo.toml', 'Cargo.lock', 'runtime', 'src', 'build.rs', 'tests', 'proofs'):
        (workspace / name).symlink_to(ROOT / name)
    crates = workspace / 'crates'
    crates.mkdir()
    for crate in (ROOT / 'crates').iterdir():
        if crate.name != 'perry-frontend':
            (crates / crate.name).symlink_to(crate)
    frontend = crates / 'perry-frontend'
    shutil.copytree(ROOT / 'crates/perry-frontend', frontend)
    # Share dependency artifacts, but never let Cargo reuse the mutant as
    # the real frontend test executable (or vice versa).
    with (frontend / 'Cargo.toml').open('a') as manifest:
        manifest.write('\n[lib]\nname = "perry_frontend_mutant"\n')
    path = frontend / 'src/lower/aggregates/literal.rs'
    text = path.read_text()
    call = 'AllocOp::ordered(self.ctx, record, values, order)'
    if text.count(call) != 1:
        raise SystemExit('Missing or ambiguous record lowering mutation target')
    path.write_text(text.replace(call, call.replace('order)', 'order.into_iter().rev().collect())')))
    tests(validator, WITNESSES, workspace=workspace, rejected='nested')
    print('Reversed compiler insertion order failed the positive witness', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=('witnesses', 'mutants'))
    parser.add_argument('verus', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='perry-refinement-') as directory:
        scratch = Path(directory)
        validator = scratch / 'validate'
        subprocess.run(
            [args.verus, *FLAGS, '-D', 'warnings', '--compile', HERE / 'verify.rs', '-o', validator],
            check=True,
        )
        if args.stage == 'witnesses':
            tests(validator, WITNESSES, PROGRAMS, RANDOM, CENSUS)
        else:
            tests(validator, MUTANTS)
            validator_controls(args.verus, scratch)
            compiler_control(validator, scratch / 'compiler')


if __name__ == '__main__':
    main()
