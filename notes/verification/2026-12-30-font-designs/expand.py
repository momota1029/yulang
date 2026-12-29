from pathlib import Path
p=Path("lib/std/yumark/typeset.yu")
s=p.read_text()
s=s.replace("struct metrics {slot:int,offset:int,body:int,roman:int,pt:int,design:int,", """struct tex_levels {script:int,nested:int,main_index:int,script_index:int,nested_index:int}
struct metrics {slot:int,offset:int,body:int,roman:int,pt:int,design:int,levels:tex_levels,""")
assert s.count("pt:pt,design:design,tex:tex")==2
s=s.replace("pt:pt,design:design,tex:tex", "pt:pt,design:design,levels:tex_levels_for(design),tex:tex")
s=s.replace("my glyph_index(f: metrics, slot: int) =", """// tex_points distinguishes only level zero, level one, and the
// remaining levels. Classify each once per face, before reading glyphs.
my tex_levels_for(pt: int) =
    my script = tex_points pt 1
    my nested = tex_points pt 2
    tex_levels {script:script,nested:nested,main_index:tex_design(pt),script_index:tex_design(script),nested_index:tex_design(nested)}
my level_points(f: metrics, level: int) =
    if level == 0: f.design else if level == 1: f.levels.script else: f.levels.nested
my level_index(f: metrics, level: int) =
    if level == 0: f.levels.main_index else if level == 1: f.levels.script_index else: f.levels.nested_index
my glyph_index(f: metrics, slot: int) =""")
s=s.replace("tex_design: tex_points f.design", "level_index f")
s=s.replace("tex_design (tex_points f.design (maximum 0 (level-1)))","level_index f (maximum 0 (level-1))")
s=s.replace("tex_points f.design ","level_points f ").replace("tex_points f.design:", "level_points f:")
p.write_text(s)
