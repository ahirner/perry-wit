"""Check the frontend's Rust bodies and the validator in the same Verus crate."""

import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parents[1] / 'crates/perry-frontend/src/lower/aggregates'
REFINEMENT = HERE.parent / 'refinement'


def annotated(source):
    # Only insert attributes. Fail if a contract no longer has a unique target.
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
    for item, attribute in attributes.items():
        if source.count(item) != 1:
            raise ValueError(f'Expected exactly one {item} in allocation.rs')
        source = source.replace(item, f'{attribute}\n{item}')
    return source + (HERE / 'contracts.rs').read_text()


def main():
    with tempfile.TemporaryDirectory(prefix='perry-lowering-') as scratch:
        root = Path(scratch)
        (root / 'model').symlink_to(HERE.parent / 'model')
        work = root / 'refinement'
        work.mkdir()
        for module in REFINEMENT.glob('*.rs'):
            if module.name != 'verify.rs':
                (work / module.name).symlink_to(module)
        for module in ('construction.rs', 'rows.rs'):
            (work / module).symlink_to(HERE / module)
        (work / 'allocation.rs').write_text(annotated((FRONTEND / 'allocation.rs').read_text()))
        entry = work / 'verify.rs'
        entry.write_text((REFINEMENT / 'verify.rs').read_text() + '''
type Value = usize;
type TypeHandle = data::Sort;
mod allocation;
mod construction;
''')
        return subprocess.run(
            [sys.argv[1], '--edition=2024', '--no-cheating', '--rlimit', '30',
             '-D', 'warnings', '--crate-type', 'lib', entry],
            check=False,
        ).returncode


if __name__ == '__main__':
    sys.exit(main())
