"""Check the frontend's Rust bodies and the validator in the same Verus crate."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[1] / 'crates'
FRONTEND = CRATES / 'perry-frontend/src/lower/aggregates'
MIR = CRATES / 'perry-mir/src/types'
REFINEMENT = HERE.parent / 'refinement'
FLAGS = ['--edition=2024', '--no-cheating', '--rlimit', '30', '-D', 'warnings', '--crate-type', 'lib']
FEATURES = '#![feature(proc_macro_hygiene)]\n'
PRODUCTION = '''
type Value = usize;
type TypeHandle = data::Sort;
mod allocation;
mod selection;
'''


def replace_once(path, source, before, after):
    if source.count(before) != 1:
        raise ValueError(f'Expected exactly one {before} in {path.name}')
    return source.replace(before, after)


def annotate(path, attributes):
    source = path.read_text()
    # Insert attributes and ghost assertions at unique anchors. Keep every executable line.
    for item, attribute in attributes.items():
        source = replace_once(path, source, item, f'{attribute}\n{item}')
    return source


def allocation():
    attributes = {
        'pub(super) enum Operand ': '#[verus_verify]',
        'pub(super) struct Destination ': '#[verus_verify]',
        'impl Destination ': '#[verus_verify]',
        'pub(super) struct Allocation ': '#[verus_verify]',
        'impl Allocation ': '#[verus_verify]',
    }
    ensures = {
        'new': 'out.values@.len() == 0, out.order@.len() == width',
        'push': 'appended(*old(self), rank, value, out, *final(self))',
        'reserve': '''out.is_some() == (index < old(fields)@.len() && index <= u32::MAX),
            out matches Some(d) ==> {
                &&& d.position() == index
                &&& d.expected() == old(fields)@[index as int].0
                &&& (final(fields)@, final(order)@) == reserve(old(fields)@, old(order)@, index)
            }''',
        'write': 'written(old(fields)@, self, value, out, final(fields)@)',
    }
    for method, condition in ensures.items():
        attributes[f'pub(super) fn {method}('] = f'#[verus_spec(out => ensures {condition})]'
    return annotate(FRONTEND / 'allocation.rs', attributes) + (HERE / 'contracts.rs').read_text()


def selection():
    attributes = {
        'pub struct RecordField ': '#[verus_verify]',
        'pub(super) fn lookup(': '''#[verus_spec(out =>
            requires searchable(slots@, by_name, compare)
            ensures found(slots@, by_name, compare, out)
        )]''',
        'let (name, ty) = slots.get(index)?;': 'proof! { assert(index == position(by_name, mid as int)); }',
        'while lo < hi {': '''#[verus_spec(
            invariant
                searchable(slots@, by_name, compare),
                lo <= hi <= slots@.len(),
                forall|i: int| #[trigger] seeks(slots@, by_name, compare, i) ==> lo <= i < hi,
            decreases hi - lo
        )]''',
    }
    return annotate(MIR / 'selection.rs', attributes) + (HERE / 'selection.rs').read_text()


def failed_contracts(diagnostics):
    failed = set()
    for line in diagnostics.splitlines():
        error = json.loads(line)
        if error['level'] != 'error' or error['message'].startswith('aborting due to '):
            continue
        if error['message'] != 'postcondition not satisfied':
            raise SystemExit(error['rendered'])
        for span in error['spans']:
            if span['is_primary']:
                first = span['text'][0]
                predicate = first['text'][first['highlight_start'] - 1:].partition('(')[0]
                failed.add((Path(span['file_name']), predicate))
    return failed


def production_controls(verus, work):
    # These bodies are independent. Verify all three mutations in one small crate.
    mutations = [
        ('allocation.rs', 'appended', '*destination = slot;', '*destination = slot ^ 1;'),
        ('allocation.rs', 'written', 'self.slot as usize', '(self.slot ^ 1) as usize'),
        ('selection.rs', 'found', 'RecordField { index,', 'RecordField { index: mid,'),
    ]
    expected = set()
    for module, predicate, before, after in mutations:
        path = work / module
        path.write_text(replace_once(path, path.read_text(), before, after))
        expected.add((path, predicate))

    entry = work / 'mutants.rs'
    entry.write_text(
        FEATURES + '#![allow(dead_code)]\nuse vstd::prelude::verus;\nmod data;\n' + PRODUCTION
    )
    result = subprocess.run(
        [verus, *FLAGS, '--error-format=json', entry],
        capture_output=True, text=True, check=False,
    )
    if result.returncode != 1:
        print(result.stdout, result.stderr)
        raise SystemExit('Expected Verus to reject the mutated production bodies')
    failed = failed_contracts(result.stderr)
    if failed != expected:
        raise SystemExit(f'Missing failures {expected - failed}, unexpected failures {failed - expected}')
    print('Verus rejected each production mutation at its expected postcondition')


def main():
    with tempfile.TemporaryDirectory(prefix='perry-lowering-') as scratch:
        root = Path(scratch)
        (root / 'model').symlink_to(HERE.parent / 'model')
        work = root / 'refinement'
        work.mkdir()
        for module in REFINEMENT.glob('*.rs'):
            if module.name == 'data.rs':
                derives = {'pub enum Sort ': '#[derive(Debug, PartialEq, Eq)]'}
                (work / module.name).write_text(annotate(module, derives))
            elif module.name != 'verify.rs':
                (work / module.name).symlink_to(module)
        for module in ('construction.rs', 'rows.rs', 'declaration.rs', 'initializers.rs'):
            (work / module).symlink_to(HERE / module)
        (work / 'allocation.rs').write_text(allocation())
        (work / 'selection.rs').write_text(selection())
        entry = work / 'verify.rs'
        entry.write_text(
            FEATURES + (REFINEMENT / 'verify.rs').read_text() + PRODUCTION
            + 'mod construction;\nmod declaration;\n'
        )
        verus = sys.argv[1]
        subprocess.run([verus, *FLAGS, entry], check=True)
        production_controls(verus, work)


if __name__ == '__main__':
    main()
