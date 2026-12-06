"""Check the source pins and reviewed operations of two ordinary comment loops."""
from pathlib import Path
import hashlib
import re
import sys

def read(path, expected):
    data = Path(path).read_bytes()
    actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    assert actual == expected, (actual, expected)
    return data.decode()

def check_in_order(source, patterns):
    i = 0
    for pattern in patterns:
        m = re.search(pattern, source[i:])
        assert m is not None, pattern
        i += m.end()

lexer = read(sys.argv[1], "1b47f67fc2fe515f973713b83c4e476a0dc67d9a")
trivia = read(sys.argv[2], "5551806e918544158871304d4df61f709651fb3e")
scan = lexer.split("fn scan_block_comment(mut", 1)[1].split("/// Fence-aware", 1)[0]
suffix = trivia.split("fn ordinary_block_comment_suffix", 1)[1].split("fn observe_line", 1)[0]
check_in_order(scan, [
    r"scan_pair\(comment\.rb\(\), '/', '\*'\)\?", r"depth = 1usize",
    r"if comment\.token\(scan_block_open\)\.is_some\(\)", r"depth \+= 1",
    r"if comment\.token\(scan_block_close\)\.is_some\(\)", r"depth -= 1",
    r"if depth == 0", r"return Some\(\(\)\)", r"comment\.next\(\)\.is_none\(\)",
    r"return Some\(\(\)\)",
])
check_in_order(suffix, [
    r"source = &source\[2\.\.\]", r"depth = 1usize", r"while !source\.is_empty\(\)",
    r'source\.starts_with\("/\*"\)', r"depth \+= 1", r"source = &source\[2\.\.\]",
    r'source\.starts_with\("\*/"\)', r"depth -= 1", r"source = &source\[2\.\.\]",
    r"if depth == 0", r"return source", r"source = &source\[character\.len_utf8\(\)\.\.\]",
])
print("PASS two pinned ordinary Rust block-comment loops checked in source")
