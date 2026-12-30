"""Yumark. Check manuscripts in their named format without generating a PDF."""
from pathlib import Path

EXAMPLES = Path(__file__).resolve().parents[3] / "examples"
FORMAT = 'use std::mark::format::*\n'
HTML = FORMAT + 'use std::mark::html::*\nuse std::mark::paper::*\n'
ARTICLE = (FORMAT + 'use std::mark::typeset::*\nuse std::mark::ams::theorem::*\n'
           'use std::mark::ams::*\nwrite_article manuscript::get()\n')
PRINT = (FORMAT + 'use std::mark::typeset::*\nuse std::mark::*\nuse std::mark::print::*\n')
SLIDES = (PRINT + 'use std::mark::beamer::theme::*\nuse std::mark::beamer::flow::*\n'
          'use std::mark::beamer::*\nflow(manuscript::get())\n...\n')
RENDER = 'say: (html {tag:0,}).render manuscript::get()\n'


def cases(book):
    ch = book.chapter('yumark')
    for anchor in [
        '前の行', r'\theorem:odd:', '9. 長さ',
        r'\my norm x', r'\ref:step', 'multline(', '$$::system', '$$:square',
        r'\intertext(', r'\theorem(ref=',
    ]:
        ch(anchor).add(before=ARTICLE + '...\n')
    ch(r'overset(\eqnum("later")').add(
        before=PRINT + 'use std::mark::js::*\nuse std::mark::ams::math::{*, overset}\n'
        'jsarticle(equations="document", manuscript::get())\n...\n')
    ch(r'\multicolumn(2, "left")').add(
        before=PRINT + 'use std::mark::js::*\njsarticle(manuscript::get())\n...\n')
    ch('# 二つの式').add(before=FORMAT + 'use std::mark::notes::*\nwrite_notes {} manuscript::get()\n...\n')
    ch(r'\enumerate(').add(before='use std::mark::ams::article::*\n' + ARTICLE + '...\n')
    ch(r'\callout[').add(before=PRINT + 'use std::mark::article::*\n'
                        'article(chars=40,lines=37,manuscript::get())\n...\n')
    # A single physical line break is part of the inline text (spec/yumark.md, 行内列の木).
    ch(r'\answer(1').run('<p>式 <code>\\answer(1 + 2)</code> を載せ、結果 3 を添える。\n'
                         '<code>[名前](url)</code> はリンクの書き方を示す。</p>\n',
                         before=HTML + 'my answer(n:int) = n.show\n' + RENDER + '...\n')
    ch('our build f').run('<p>行間と余白</p><p>0 &lt; x &amp;&amp; x &lt; 1</p>\n'
                          '[行間と余白, 0 < x && x < 1]\n', before=HTML)
    ch(r'\embed closing').run('<p>紙面を分ける</p><p>A</p><p>B</p>\n',
        before=HTML + 'mod closing;\n' + RENDER,
        files={name+'.yu': 'emit manuscript::get()\n...\n'+value+'\n'
               for name, value in [('opening', 'A'), ('closing', 'B')]})
    ch(r'\odd;を示す').add(before=ARTICLE)
    ch('case args::get').run('usage: --format html | --format paper\n',
                             before='my html_doc() = say "html"\nmy paper_doc() = say "paper"')
    ch(r'\frame(plain').add(before=SLIDES)
    ch(r'\frame[手順]').add(before=SLIDES)
    ch(r'\eq; とする').add(before=FORMAT + "use std::mark::ams::math::*\nmy eq = '$x$")
    ch("struct blocks 'b").add()
    roles = ch("role Format 'f")
    roles.add()
    ch("role JoinInline 'f").add(before=roles.code)
    chart = ch(r'\chart;')
    fixture = HTML + '''struct plot {n:int}
impl RenderBlock html plot:
    type effects = []
    our f.render_block p = "chart"
my chart = plot {n:1}
'''
    chart.roots('"chart"', before=fixture, after='doc (html {tag:0,})')
    chart.reject('Unknown("RenderBlock")', at=r'\chart;', before=fixture,
                 after='doc (paper {tag:0,})')
    ch(r'\my compare h').run('2\n2\n<p>2。</p><p>2。</p>\n',
        before=HTML + 'my sample h = { say h; h }\nmy summary(n:int) = n.show\n' + RENDER + '...\n')
    drawing = (EXAMPLES / "yumark_drawing.yu").read_text(encoding="utf-8")
    ch(r'\drawing({').add(before=drawing.split('\n...\n')[0] + '\n...\n')
    ch(r'\drawing(24000').add(before=FORMAT + 'use std::mark::jlreq::*\n'
        'use std::mark::drawing::*\nuse std::mark::diagram::*\nwrite_japanese(manuscript::get())\n...\n')
    ch('my focus').add()
    ch('my document = manuscript::get').add()
