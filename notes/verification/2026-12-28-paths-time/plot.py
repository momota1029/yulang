"""Render the 64 comparisons in the order of the default run in each pair."""
from pathlib import Path
import sys

from record import read

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
rows = [r for r in read(root, 'arena') if r['trial']]
off = {(r['trial'], r['version']): r for r in rows if r['arena_changed']}
pairs = [(r, off[r['trial'], r['version']]) for r in rows if not r['arena_changed']]
assert len(pairs) == 64
warm, cool, dark = '#c65932', '#187790', '#182f42'
print('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 546" width="960" height="546"
  font-family="sans-serif" font-size="15" fill="#182f42">
<title>格子路のコンパイル中の巨大ページ増分と時間差</title>
<desc>64 組を既定側の実行順に並べた。前半で巨大ページの増分が小さく、既定設定での遅れが集中した。</desc>
<rect width="960" height="546" fill="white"/>
<text x="32" y="34" font-size="19" font-weight="bold">既定設定での巨大ページの増分（MiB）</text>
<text x="932" y="34" text-anchor="end">格子路　旧版・新版 各 32 組</text>
<text x="32" y="194" font-size="19" font-weight="bold">コンパイル時間差（ms）</text>
<text x="932" y="194" text-anchor="end">既定 − 対象領域のみ THP 無効</text>
<text x="514" y="531" text-anchor="middle">既定側の実行順</text>''')
for x, color, label in [(325, warm, '既定が遅い'), (442, cool, '既定が速い'), (559, dark, 'システム CPU 差')]:
    print(f'<rect x="{x}" y="181" width="12" height="12" fill="{color}" rx="2"/>'
          f'<text x="{x+18}" y="193">{label}</text>')
for start, scale, ticks in [(146, 1, [0, 42, 84]), (413, .76, [-100, 0, 100, 200, 250])]:
    for t in ticks:
        y = start - scale * t
        color = '#96a8b6' if not t else '#dce4e9'
        print(f'<path stroke="{color}" d="M88 {y}H932"/>'
              f'<text x="77" y="{y+5}" text-anchor="end">{t}</text>')
for i, (a, b) in enumerate(pairs):
    x = 100 + 13 * i
    growth = (a['huge1_kib'] - a['huge0_kib']) / 1024
    wall = (a['compile_ns'] - b['compile_ns']) / 1e6
    sys_ms = (a['system_us'] - b['system_us']) / 1e3
    assert 0 <= growth <= 84 and -100 <= min(wall, sys_ms) <= max(wall, sys_ms) <= 250
    color = warm if wall > 0 else cool
    print(f'<path stroke="#91a7be" stroke-width="9" d="M{x} 146v{-growth:g}"/>'
          f'<path stroke="{color}" stroke-width="9" d="M{x} 413v{-wall*.76:.2f}"/>'
          f'<rect x="{x-3}" y="{410-sys_ms*.76:.2f}" width="6" height="6" stroke="white"/>')
    if not i or (i + 1) % 8 == 0:
        print(f'<text x="{x}" y="511" text-anchor="middle">{i+1}</text>')
print('</svg>')
