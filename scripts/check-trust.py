#!/usr/bin/env python3
"""Checks that proofs/README.md names exactly the contracts that proofs/adapters.rs trusts."""

import pathlib
import re
import sys

PROOFS = pathlib.Path(__file__).resolve().parent.parent / "proofs"
SCOPE = re.compile(r"(?:pub )?(?:mod|impl(?:<.*?>)?(?: [\w:]+(?:<.*?>)? for)?) (\w+)[^;]*\{$")
MARKER = re.compile(r"\bexternal\w*|\bassume_specification\b|\baxiom\b")
ITEM = re.compile(r"\b(?:fn|struct|enum|trait) (\w+)|\[ (.+?)(?:::<\w+>)? \]")


def trusted(source):
    names, scopes, marked = [], [], False
    for line in source.splitlines():
        code = line.strip()
        if code.startswith("//"):
            continue
        indent = len(line) - len(line.lstrip())
        if code == "}" and scopes and scopes[-1][0] == indent:
            scopes.pop()
        if re.search(r"\b(?:assume|admit)\(", code):
            sys.exit(f"proofs/adapters.rs assumes a fact outside a contract: {code}")
        marked |= bool(MARKER.search(code))
        if marked and (item := ITEM.search(code)):
            names.append("::".join([*(name for _, name in scopes), item[1] or item[2]]))
            marked = False
        elif scope := SCOPE.fullmatch(code):
            scopes.append((indent, scope[1]))
    return set(names)


def named(readme):
    section = readme.split("### Trusted contracts\n", 1)[1].split("\n#", 1)[0]
    return set(re.findall(r"`([^`]+)`", section))


contracts = trusted((PROOFS / "adapters.rs").read_text())
boundary = named((PROOFS / "README.md").read_text())
for name in sorted(contracts - boundary):
    print(f"proofs/README.md does not name the trusted contract `{name}`")
for name in sorted(boundary - contracts):
    print(f"proofs/README.md names `{name}`, which proofs/adapters.rs does not trust")
sys.exit(contracts != boundary)
