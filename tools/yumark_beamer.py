"""Fit a fresh, review-only Beamer import using the actual Yumark layout engine.

Run with a source and a project-relative new .yu path from the project root.
Never execute TeX. Only run the draft that --tex-document just generated.
"""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def encode(data):
    return json.dumps(data, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()


def sha(data):
    return sha256(data).hexdigest()


def splice(mapping, start, end, replacement):
    """Only edit gaps between mapped tokens, or an exact whole formula."""
    draft = mapping["draft"]
    raw = draft["source"].encode()
    updated = raw[:start] + replacement + raw[end:]
    delta = len(updated) - len(raw)

    def shift(row):
        a, b = row["yu_start"], row["yu_end"]
        if b <= start:
            return
        if a >= end:
            row["yu_start"] += delta
        elif a > start or b < end:
            raise ValueError("edit crosses a mapped token")
        row["yu_end"] += delta

    for item in mapping["items"]:
        shift(item)
    math = mapping["math"]
    for row in math["formulas"] + math["definitions"]:
        shift(row)
        for use in row["uses"]:
            shift(use)
    draft["source"] = updated.decode()


def seal(mapping):
    mapping["draft"]["revision"] = sha(mapping["draft"]["source"].encode())
    mapping["spans_revision"] = sha(b"".join(
        item[key].to_bytes(8, "big") for item in mapping["items"]
        for key in ("start", "end", "yu_start", "yu_end")))
    math = mapping["math"]
    math.pop("revision", None)
    math["revision"] = sha(encode(math))


@contextmanager
def layout(binary, fonts):
    with tempfile.TemporaryDirectory() as root, subprocess.Popen(
            [binary, "main.yu", fonts, ""], cwd=root,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        revision = 0

        def probe(data):
            nonlocal revision
            revision += 1
            request = dict(op="build", revision=revision, changes={"main.yu": data.decode()}, english=False)
            process.stdin.write(encode(request) + b"\n")
            process.stdin.flush()
            reply = json.loads(process.stdout.readline())
            if "error" in reply:
                return str(reply["error"])
            if not reply.get("info"):
                raise ValueError("missing layout")
            return None

        yield probe


def warn(item, reason):
    item["review"] = sorted(set(item.get("review", [])) | {reason})


def frames(raw):
    starts = [m.start() for m in re.finditer(rb"(?m)^\\slide\[", raw)]
    if not starts:
        raise ValueError("no imported slides")
    return list(zip(starts, starts[1:] + [len(raw)]))


def split_point(raw, begin, end, formulas):
    """Prefer paragraph boundaries. Reopen any active size wrapper."""
    candidates = []
    active = b""
    # A paragraph match may consume every newline before a size wrapper
    # ends. Recognize the closing brace itself at the beginning of the line.
    par = re.compile(rb'(?m)\\tex_fit\(\d+\)\{|^\}|\n\n+|\\[a-z_]+\("(?:\\.|[^"\\])*"\)|[ \t]+|[.,;!?]|\xe3\x80\x82')
    cuts = [(f["yu_start"], f["yu_end"]) for f in formulas]
    j = 0
    for match in par.finditer(raw, begin, end):
        token = match.group()
        pos = match.start()
        while j < len(cuts) and cuts[j][1] <= pos:
            j += 1
        if j < len(cuts) and cuts[j][0] <= pos < cuts[j][1]:
            continue
        if token.startswith(b"\\tex_fit("):
            active = token
            continue
        if token == b"}":
            active = b""
            continue
        if token.startswith(b"\\"):
            continue
        if token.strip():
            pos = match.end()
        left, right = raw[begin:pos].rstrip(), raw[pos:end].lstrip()
        if not left or not right or left.endswith(b"{") or right.startswith(b"}"):
            continue
        priority = 0 if token.startswith(b"\n") else 1
        candidates.append((priority, abs(len(left)-len(right)), pos, active))
    if not candidates:
        return None
    _, _, pos, active = min(candidates)
    return pos, (b"\n}" if active else b"") + "\n\n}\n\n\\slide[続き]{\n\n".encode() + (active+b"\n\n" if active else b"")


def isolate(prefix, raw, spans, probe):
    """A width error can report a paragraph number instead of a frame."""
    lo, hi = 0, len(spans)-1
    while lo < hi:
        mid = (lo+hi)//2
        if probe(prefix + raw[spans[lo][0]:spans[mid][1]]):
            hi = mid
        else:
            lo = mid + 1
    return lo


def wrap_literals(mapping, raw, begin, end):
    """Add visible break opportunities to long, otherwise unbreakable TeX."""
    edits = []
    for match in re.compile(rb'\\tex_literal\("((?:\\.|[^"\\])*)"\)').finditer(raw, begin, end):
        value = match[1].decode()
        length = 0
        for token in re.finditer(r"\\u\{[a-f0-9]+\}|\\\\|.", value):
            length = 0 if token[0].isspace() else length+1
            if length >= 24 or (length >= 12 and token[0] in ",;}"):
                pos = match.start(1)+len(value[:token.end()].encode())
                if pos < match.end(1) and not value[token.end()].isspace():
                    edits.append(pos)
                length = 0
    for pos in reversed(edits):
        splice(mapping, pos, pos, b" ")
    return bool(edits)


def fit(mapping, tex, probe):
    """Preserve TeX byte ranges and the association of every continuation."""
    source = tex.encode()
    # After the first failure reflow only short batches starting at the
    # offending slide. Citations depend on the rest of the manuscript.
    # Always verify the whole deck once all the batches fit.
    cursor = None
    for _ in range(4096):
        raw = mapping["draft"]["source"].encode()
        spans = frames(raw)
        prefix = raw[:spans[0][0]]
        if cursor is None:
            error = probe(raw)
            if not error:
                seal(mapping)
                return
            start, batch = 0, spans
        else:
            start = cursor
            batch = spans[start:start+8]
            error = probe(prefix+raw[batch[0][0]:batch[-1][1]])
            if not error:
                cursor += len(batch)
                if cursor == len(spans):
                    cursor = None
                continue
        if not ("exceeds" in error or "TooWide" in error):
            raise ValueError(error[:240])
        found = re.search(r"slide (\d+):", error)
        index = start + (int(found[1])-1 if found else isolate(prefix, raw, batch, probe))
        if not mapping["citation_keys"]:
            cursor = index
        a, b = spans[index]
        item = next((row for row in mapping["items"] if row["yu_start"] <= a < row["yu_end"]), None)
        if not item:
            raise ValueError(f"unmapped slide {index+1}: {error}")
        begin = raw.index(b"]{\n", a, b) + 3
        end = raw.rindex(b"\n}", begin, b)
        formulas = [f for f in mapping["math"]["formulas"] if a <= f["yu_start"] < b]
        if "TooWide" in error and not found:
            error = probe(prefix+raw[a:b]) or error
        if "TooWide" in error:
            candidates = [f for f in formulas if "reason" not in f]
            def too_wide(group):
                frame = raw[a:b]
                for f in reversed(group):
                    x, y = f["yu_start"]-a, f["yu_end"]-a
                    frame = frame[:x] + b"x" + frame[y:]
                return "TooWide" in (probe(prefix+frame) or "")
            if not candidates or too_wide(candidates):
                if wrap_literals(mapping, raw, begin, end):
                    warn(item, "breaks added inside literal TeX")
                    continue
                raise ValueError(f"width error outside formula on slide {index+1}: {error}")
            lo, hi = 1, len(candidates)
            while lo < hi:
                mid = (lo+hi)//2
                if too_wide(candidates[:mid]):
                    lo = mid + 1
                else:
                    hi = mid
            formula = candidates[lo-1]
            reason = "formula exceeds Beamer width"
            formula.update(reason=reason, uses=[])
            warn(item, reason)
            text = source[formula["start"]:formula["end"]].decode()
            literal = "".join("\\\\" if c == "\\" else f"\\u{{{ord(c):x}}}" if c in '"%' or ord(c)<32 else c for c in text)
            splice(mapping, formula["yu_start"], formula["yu_end"], ('\\tex_literal("'+literal+'")').encode())
            continue
        if b"\\place(" in raw[begin:end]:
            raise ValueError(f"column overflow slide {index+1}")
        cut = split_point(raw, begin, end, formulas)
        if cut is None:
            raise ValueError(f"no split point slide {index+1}")
        pos, insertion = cut
        warn(item, "frame split (height)")
        splice(mapping, pos, pos, insertion)
    raise ValueError("too many continuations")


def migrate(binary, fonts, origin, draft):
    def request(mode, payload):
        command = subprocess.run([binary, mode], input=encode(payload)+b"\n",
                                 stdout=subprocess.PIPE, check=True)
        result = json.loads(command.stdout)
        if "error" in result:
            raise ValueError(result["error"])
        return result

    if draft.suffix != ".yu" or draft.is_absolute() or origin.is_absolute():
        raise ValueError("use project-relative input and .yu output paths")
    sidecar = draft.with_suffix(".yu.map.json")
    if draft.exists() or sidecar.exists():
        raise FileExistsError("a draft or its map already exists")
    tex = origin.read_bytes().decode()
    result = request("--tex-document", dict(source=tex, path=origin.as_posix(),
                                            draft_path=draft.as_posix()))
    mapping = result["map"]
    if not any(item["kind"] == "frame" for item in mapping["items"]):
        raise ValueError("expected a Beamer document with frames")
    with layout(binary, fonts) as probe:
        fit(mapping, tex, probe)
    yu = mapping["draft"]["source"]
    request("--check-map", dict(map=mapping, tex=tex, yu=yu))
    if origin.read_bytes() != tex.encode():
        raise ValueError("source changed during import")
    created = []
    try:
        for path, data in [(draft, yu.encode()), (sidecar, encode(mapping)+b"\n")]:
            with path.open("xb") as file:
                created.append(path)
                file.write(data)
    except BaseException:
        for path in created:
            path.unlink()
        raise
    return mapping


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("draft", type=Path)
    parser.add_argument("--canvas", type=Path, default=Path("target/release/examples/yumark_canvas"))
    parser.add_argument("--fonts", type=Path, default=os.environ.get("YUMARK_FONTS"),
                        required=not os.environ.get("YUMARK_FONTS"))
    args = parser.parse_args()
    result = migrate(args.canvas.resolve(), args.fonts.resolve(), args.source, args.draft)
    print(f"{len(frames(result['draft']['source'].encode()))} slides, review pending")
