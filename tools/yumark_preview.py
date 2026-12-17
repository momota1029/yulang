"""Build a local, self-contained, bidirectional preview of an ordered Yumark map.

Usage: python3 tools/yumark_preview.py SOURCE MAP PDF > preview.html
All three inputs must be from one build. The HTML includes the source excerpt.
"""
import base64
from collections import defaultdict
from html import escape
import json
from pathlib import Path
import subprocess
import sys

from pypdf import PdfReader


def preview(source, mapping, pdf):
    data = json.loads(mapping.read_bytes())
    if Path(data["file"]).name != source.name:
        raise ValueError("source filename differs from the map")
    raw = source.read_bytes()
    # Keep CRLF in the byte count. Repeated glyphs at one embedding share
    # a button in the source and multiple rectangles on paper.
    lines = raw.split(b"\n")
    groups = defaultdict(list)
    kind = {}
    pages = [page.mediabox for page in PdfReader(pdf).pages]
    marks = [[] for _ in pages]
    for entry in data["entries"]:
        s, p = entry["source"], entry["placement"]
        groups[s["start"], s["end"]].append(p)
        kind[s["start"], s["end"]] = {
            "literal": "本文", "embedding": "埋め込み", "paragraph": "段落全体"
        }[entry["kind"]]
    if not groups:
        raise ValueError("no visible text")
    spans = sorted(groups)
    # The coarse origin of a mixed paragraph can span physical source lines.
    # Split only its display, keeping a shared ID for all of the pieces.
    parts = []
    last = 0
    for index, (a, b) in enumerate(spans):
        if not last <= a < b <= len(raw):
            raise ValueError("invalid or overlapping source ranges")
        offset = a
        for chunk in raw[a:b].split(b"\n"):
            if chunk.rstrip(b"\r"):
                parts.append((offset, offset + len(chunk.rstrip(b"\r")), index))
            offset += len(chunk) + 1
        for pos in groups[a, b]:
            page = pos["page"]
            box = pages[page]
            x = 100 / float(box.width)
            y = 100 / float(box.height)
            style = (f'left:{x*pos["left"]}%;top:{y*pos["top"]}%;'
                     f'width:{x*(pos["right"]-pos["left"])}%;'
                     f'height:{y*(pos["bottom"]-pos["top"])}%')
            marks[page].append(
                f'<button data-id="{index}" data-page="{page+1}" data-row="{pos["row"]+1}" '
                f'aria-label="原稿の範囲 {index+1}" style="{style}"></button>')
        last = b
    start = raw.count(b"\n", 0, spans[0][0])
    stop = raw.count(b"\n", 0, spans[-1][1]) + 1
    body = []
    cursor = sum(len(line) + 1 for line in lines[:start])
    part = 0
    for number in range(start, stop):
        end = cursor + len(lines[number])
        text = []
        while part < len(parts) and parts[part][0] < end:
            a, b, index = parts[part]
            text.append(escape(raw[cursor:a].decode()))
            label = escape(raw[a:b].decode())
            origin = kind[spans[index]]
            text.append(f'<span role="button" tabindex="0" data-id="{index}" '
                        f'data-kind="{origin}" data-line="{number+1}">{label}</span>')
            cursor = b
            part += 1
        text.append(escape(raw[cursor:end].decode()))
        body.append(f'<div><small>{number+1}</small><code>{"".join(text)}</code></div>')
        cursor = end + 1
    print(HEAD)
    print(f'<section><h2>{escape(source.name)}</h2><article>{"".join(body)}</article></section><aside>')
    for page, overlays in enumerate(marks, 1):
        png = subprocess.check_output([
            "mutool", "draw", "-q", "-F", "png", "-r", "144", "-o", "-", pdf, str(page)
        ])
        print(f'<figure><img src="data:image/png;base64,{base64.b64encode(png).decode()}" '
              f'alt="{page} 頁">{"".join(overlays)}</figure>')
    print(TAIL)


HEAD = """<!doctype html><html lang="ja"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Yumark ・ 原稿と紙面</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#eff1ef;color:#182f37;font:16px system-ui}
header{position:sticky;top:0;z-index:2;background:#123d42;color:white;padding:16px 5vw;
display:flex;align-items:baseline;justify-content:space-between;gap:8px;flex-wrap:wrap}
b{font:italic 26px Georgia,serif}output{font-size:14px;color:#acf0de}
main{display:grid;grid-template-columns:1.2fr 1fr;gap:4vw;max-width:1250px;margin:auto;padding:4vw}
section{align-self:start;position:sticky;top:100px}
h2{font:15px monospace;letter-spacing:.03em;color:#476268}
article{padding:20px 16px;background:white;border-top:3px solid #0d847b;max-height:64vh;overflow:auto}
article div{display:flex;line-height:1.9}small{flex:none;color:#728385;width:3em;text-align:right;padding-right:1.2em}
code{min-width:0;white-space:pre-wrap;overflow-wrap:anywhere}[data-id]{font:inherit;color:inherit;border:none;
padding:0;cursor:pointer;background:none;scroll-margin:105px}
code span[data-id]{display:inline;color:#00655e;white-space:pre-wrap}
figure{position:relative;margin:0 0 22px;box-shadow:0 4px 16px #00333817}
img{width:100%;display:block}figure button{position:absolute}
[data-id]:hover,[data-id]:focus-visible{outline:2px solid #019787;z-index:1}
.on{background:#ffbf3680;box-shadow:0 0 0 1px #bd7300}
@media(max-width:760px){main{display:block}section{top:84px;background:#eff1ef;z-index:1}
article{max-height:32vh;font-size:14px}h2{margin:0;padding:8px 0}aside{padding-top:12px}
figure button{scroll-margin:42vh}header{padding:10px}output{font-size:13px}}
</style><header><b>Yumark</b><output>原稿か紙面の文字を選ぶと、対応する位置が光る</output></header><main>"""

TAIL = """</aside></main><script>
const groups=new Map();
let active=[];
for (const el of document.querySelectorAll('[data-id]')) {
  const key=el.dataset.id;
  if(!groups.has(key)) groups.set(key,[]);
  groups.get(key).push(el);
  if(el.dataset.line)el.onkeydown=e=>{
    if(e.key==='Enter'||e.key===' '){e.preventDefault();el.click()}
  };
  el.onclick=()=>{
    for(const old of active)old.classList.remove('on');
    active=groups.get(key);
    const src=active[0];
    const first=active.find(item=>item.dataset.page);
    for(const item of active)item.classList.add('on');
    const page=el.dataset.line?first:el;
    const target=el.dataset.line?first:src;
    target.scrollIntoView({block:'nearest'});
    document.querySelector('output').textContent=src.dataset.kind+' '+src.dataset.line+' 行目　↔　'+page.dataset.page+' 頁・'+page.dataset.row+' 行目';
  };
}
</script></html>"""


if __name__ == "__main__":
    preview(*map(Path, sys.argv[1:]))
