#!/usr/bin/env python3
"""Check record field annotation lowering through the public Yulang CLI.

Usage: python3 check.py /path/to/yulang [--before-grouping /path/to/yulang]
                             [--before-singleton /path/to/yulang]
The optional binaries let the same checks reproduce the earlier rejections.
Run the native and real-Wasm test suites separately for compiler/API coverage.
"""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile


GROUPING = {'children-grouped': 'pub keep(p: {field:(({child:(int)}))}): {field:(({child:(int)}))} = p\n'
                     'pub saved = keep({field:{child:42,sneak:8},visible:4})\n'
                     'say saved.field.child\n',
 'children-plain': 'pub keep(p: {field:{child:int}}): {field:{child:int}} = p\n'
                   'pub saved = keep({field:{child:42,sneak:8},visible:4})\n'
                   'say saved.field.child\n',
 'empty-grouped': 'pub keep(p: {field:({})}): {field:({})} = p\n'
                  'pub saved = keep({field:{hidden:7,},visible:4})\n'
                  'say saved\n',
 'empty-plain': 'pub keep(p: {field:{}}): {field:{}} = p\n'
                'pub saved = keep({field:{hidden:7,},visible:4})\n'
                'say saved\n',
 'negative-grouped': 'pub keep(p:{field:((int))}):{field:((int))}=p\nkeep {field:"wrong",}\n',
 'negative-plain': 'pub keep(p:{field:int}):{field:int}=p\nkeep {field:"wrong",}\n',
 'optional-grouped': 'type number = int\n'
                     'pub type shape = {field?:((number))}\n'
                     'pub echo(p:shape): [out] shape = {say "effect"; p}\n'
                     'pub shown = echo({field:42,visible:4})\n'
                     'my {field=17} = echo({})\n'
                     'say field\n',
 'optional-plain': 'type number = int\n'
                   'pub type shape = {field?:int}\n'
                   'pub echo(p:shape): [out] shape = {say "effect"; p}\n'
                   'pub shown = echo({field:42,visible:4})\n'
                   'my {field=17} = echo({})\n'
                   'say field\n',
 'packet-input': 'act evt:\n    our run: {value:(int)} -> int\n0\n',
 'packet-output': 'act evt:\n    our run: int -> {value:(int)}\n0\n',
 'scalar-grouped': 'pub keep(p: {field:((int))}): {field:((int))} = p\n'
                   'pub saved = keep({field:42,visible:9})\n'
                   'say saved.field\n',
 'scalar-plain': 'pub keep(p: {field:int}): {field:int} = p\n'
                 'pub saved = keep({field:42,visible:9})\n'
                 'say saved.field\n',
 'singleton': 'pub keep(p:{field:((int,))}):{field:((int,))}=p\nkeep {field:42,}\n',
 'tuple-grouped': 'pub keep(p: {field:((int,str))}): {field:((int,str))} = p\n'
                  'pub saved = keep({field:(42,"ok"),visible:4})\n'
                  'say saved.field\n',
 'tuple-plain': 'pub keep(p: {field:(int,str)}): {field:(int,str)} = p\n'
                'pub saved = keep({field:(42,"ok"),visible:4})\n'
                'say saved.field\n',
 'unit-grouped': 'pub keep(p: {field:(())}): {field:(())} = p\n'
                 'pub saved = keep({field:(),visible:4})\n'
                 'say saved.field\n',
 'unit-plain': 'pub keep(p: {field:()}): {field:()} = p\n'
               'pub saved = keep({field:(),visible:4})\n'
               'say saved.field\n'}

SINGLETON = {'alias': 'pub type payload = {one:(int,), more?:(list int,)}\n'
          'pub pass(p: payload): [out] payload = {say "seen"; p}\n'
          'pub result = pass {one:(42,), hidden:7}\n'
          'my {more:fallback=([8],)} = result\n'
          'say result.one.0\n'
          'say fallback\n',
 'arity': 'pub pass(p: {item:(int,)}): {item:(int,)} = p\npass {item:(42,9),}\n',
 'direct': 'pub pass(p: {item:(int,)}): {item:(int,)} = p\n'
           'pub result = pass {item:(42,), hidden:7}\n'
           'say result\n'
           'say result.item.0\n',
 'empty': 'pub pass(p: {item:(int,)}): {item:(int,)} = p\npass {item:(),}\n',
 'grouped': 'pub pass(p: {item:((int,))}): {item:((int,))} = p\n'
            'pub result = pass {item:(42,), hidden:7}\n'
            'say result\n'
            'say result.item.0\n',
 'packet-input': 'act evt:\n    our run: (int,) -> int\n0\n',
 'packet-output': 'act evt:\n    our run: int -> (int,)\n0\n',
 'scalar': 'pub pass(p: {item:(int,)}): {item:(int,)} = p\npass {item:42,}\n'}


def read_result(exe, mode, path):
    args = [exe, mode] + (["--types-full"] if mode == "check" else [])
    proc = subprocess.run(
        args + [str(path)], capture_output=True, text=True, timeout=15, check=False
    )
    # Compare the highlighted source, not offsets altered by parentheses.
    concise = re.fullmatch(
        re.escape(str(path)) + r":(\d+)\.\.(\d+): ([^\n]+)\n?", proc.stderr
    )
    if concise:
        start, end, kind = concise.groups()
        excerpt = path.read_bytes()[int(start) : int(end)].decode()
        diagnostic = (kind, excerpt)
    else:
        diagnostic = (proc.stderr.replace(str(path), "<source>"), "")
    return proc.returncode, proc.stdout, diagnostic


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda p: str(Path(p).resolve()))
    parser.add_argument("--before-grouping", type=lambda p: str(Path(p).resolve()))
    parser.add_argument("--before-singleton", type=lambda p: str(Path(p).resolve()))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for group, cases in (("grouping", GROUPING), ("singleton", SINGLETON)):
            folder = directory / group
            folder.mkdir()
            for label, source in cases.items():
                (folder / (label + ".yu")).write_text(source, encoding="utf-8")

        def call(binary, mode, group, label):
            return read_result(binary, mode, directory / group / (label + ".yu"))

        for mode in ("check", "run"):
            for label, output in (
                ("scalar", "42\n"),
                ("children", "42\n"),
                ("empty", "{field: {}}\n"),
                ("tuple", "(42, ok)\n"),
                ("unit", "()\n"),
                ("optional", "effect\neffect\n17\n"),
            ):
                plain, grouped = label + "-plain", label + "-grouped"
                direct = call(args.candidate, mode, "grouping", plain)
                result = call(args.candidate, mode, "grouping", grouped)
                assert result == direct and result[0] == 0, (mode, label, result, direct)
                if mode == "run":
                    assert result[1] == output, (label, result)
                if args.before_grouping:
                    before = call(args.before_grouping, mode, "grouping", plain)
                    rejected = call(args.before_grouping, mode, "grouping", grouped)
                    assert before == result and rejected[0] == 1, (mode, label, rejected)
            good = call(args.candidate, mode, "grouping", "negative-plain")
            bad = call(args.candidate, mode, "grouping", "negative-grouped")
            assert good == bad and bad[0] == 1 and bad[2][0] == "InconsistentTypes", bad
            assert call(args.candidate, mode, "grouping", "singleton")[0] == 1
            for group, baseline in (
                ("grouping", args.before_grouping),
                ("singleton", args.before_singleton),
            ):
                for label in ("packet-input", "packet-output"):
                    result = call(args.candidate, mode, group, label)
                    assert result[0] == 1 and result[2][0] == (
                        "Unsupported(ParenthesizedTypeGroup)"
                    ), (mode, group, label, result)
                    if baseline:
                        assert result == call(baseline, mode, group, label), (mode, label)
            direct = call(args.candidate, mode, "singleton", "direct")
            grouped = call(args.candidate, mode, "singleton", "grouped")
            alias = call(args.candidate, mode, "singleton", "alias")
            assert direct == grouped and direct[0] == 0 and alias[0] == 0
            if mode == "run":
                assert direct[1] == "{item: (42,)}\n42\n", direct
                assert alias[1] == "seen\n42\n([8],)\n", alias
            else:
                assert "pass: {item: (int,)} -> {item: (int,)}" in direct[1].splitlines()
                assert "[out]" in alias[1] and "more?: (list int,)" in alias[1], alias
            if args.before_singleton:
                for label in ("direct", "grouped", "alias"):
                    result = call(args.before_singleton, mode, "singleton", label)
                    assert result[0] == 1 and result[2][0] == (
                        "Unsupported(ParenthesizedTypeGroup)"
                    ), (mode, label, result)
            for label in ("empty", "scalar", "arity"):
                result = call(args.candidate, mode, "singleton", label)
                assert result[0] == 1 and not result[1] and "Unsupported(" not in result[2][0], (
                    mode, label, result
                )
            print(f"{mode}: record field grouping, singleton tuples and packet controls passed")


if __name__ == "__main__":
    main()
