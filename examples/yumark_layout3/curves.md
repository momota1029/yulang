# 両端を留めてリボンの曲がりを変える

[正面図と横図](views.md)で根元から先端まで同じ六点を指定する。二枚から一つの中心線を作り、
同じ根元、先端、断面数で、曲がり具合だけを変える。
[紙面](ribbon_paper.yu)と [OBJ](ribbon.yu) は、ともに [ribbon3.yu](ribbon3.yu) の中心線と断面を使う。

## 三通りを比べる

リポジトリ直下で実行する。PDF を組むときは[組版用の書体](../yumark_graphics/README.md#組版する)も使う。

```sh
cargo build --locked -p yu-core --features syntax,pdf --bin yuami
yuami="${CARGO_TARGET_DIR:-target}/debug/yuami"
src=examples/yumark_layout3
out=$(mktemp -d)
echo "$out"
"$yuami" test "$src/curve_tests.yu"
"$yuami" -o "$out/ribbon.pdf" "$src/ribbon_paper.yu"
"$yuami" "$src/ribbon.yu" -- loose > "$out/loose.obj"
"$yuami" "$src/ribbon.yu" > "$out/eased.obj"
"$yuami" "$src/ribbon.yu" -- taut > "$out/taut.obj"
```

紙面の上段は、二つの図に戻した中心線と六点。下段は、断面を細くしながら運んだ結果を斜めから見た図。
輪の中心と両端を通る直線の距離を、31 断面について測ると次のようになる。

| 指定 | 両端を結ぶ直線へ寄せる割合 | 最大距離 |
| --- | ---: | ---: |
| `loose` | 0 | 14.13 mm |
| 省略 | 0.8 | 2.83 mm |
| `taut` | 1 | 0.001 mm 未満 |

[読み戻し](verify_ribbon.py)には Blender 4.5.3 の OBJ 読み込みを使う。
三つとも 372 頂点、362 面で、根元は (0, 0, 0)、先端は (12, 16, −100) mm。
辺の両側に向きのそろった面があること、体積の符号、頂点の位置、両端を含む六つの断面の中心、曲がりの減少を調べる。

```sh
blender --factory-startup --disable-autoexec -b -t 1 --python-exit-code 1 \
  -P "$src/verify_ribbon.py" -- "$out/loose.obj" "$out/eased.obj" "$out/taut.obj"
```

## 絵で決めた六つの断面を残す

[軽量版](ribbon.yu)では、31 断面を一度作ってから、対応する 12 列の点を使って残す断面を選ぶ。
中心が直線上に並んでいても、幅が途中で変われば外周の点は直線から外れる。

```yu
my rows = full.sections.map: \s -> ring3 s 12
my ts = (0..<31).map: \i -> i*1.0
my keep = simplify_rows3 full.name ts rows [6,12,18,24] 0.25
my sections = keep.map: \i -> full.sections[i]
```

[`simplify_rows3 name ts rows pins tolerance`](../../lib/std/mark/layout3/mesh.yu) は、
最初と最後、`pins` にある行を必ず残し、残す行番号を 0 始まりの昇順で返す。指定の順や重複は問わない。
隣り合う指定行の間で、各列の両端を `ts` の比で直線補間し、元の点との距離を測る。
最も遠い点の距離が許容値を超えたら、その行を残して左右を別々に調べる。
同じ最大値なら先の行を選ぶ。残した断面の位置・向き・寸法は元の値を使う。

目盛り `ts` は有限かつ増加順で、行ごとに一つ指定する。作例では各区間を六等分した順を使う。
行が二つ未満、列が空、行の長さが不ぞろい、目盛りの数が合わない、全幅が有限でない、
許容値が負または有限でないときは `bad_size` になる。目盛りの値や順序、点の座標、
指定した行番号が不正なときは `bad_position` になる。名前が空白のみなら `bad_name` になる。

上の三本に、軽量版の OBJ を加えて読み戻す。

```sh
"$yuami" test "$src/row_tests.yu"
"$yuami" "$src/ribbon.yu" -- loose draft > "$out/loose-draft.obj"
"$yuami" "$src/ribbon.yu" -- draft > "$out/eased-draft.obj"
"$yuami" "$src/ribbon.yu" -- taut draft > "$out/taut-draft.obj"
blender --factory-startup --disable-autoexec -b -t 1 --python-exit-code 1 \
  -P "$src/verify_ribbon.py" -- "$out/loose.obj" "$out/eased.obj" "$out/taut.obj" \
  "$out/loose-draft.obj" "$out/eased-draft.obj" "$out/taut-draft.obj"
```

| 曲がりを取る割合 | 残る断面 | 頂点数 | 省いた点の最大距離 |
| ---: | ---: | ---: | ---: |
| 0 | 26 | 312 | 0.2434 mm |
| 0.8 | 14 | 168 | 0.2349 mm |
| 1 | 6 | 72 | 0.0855 mm |

[検査](row_tests.yu)では、複数の姿勢を同じ行の別々の列に入れ、片方の姿勢にだけある曲がりも判定に含める。
検査対象は指定した列と目盛りにおける点の距離である。残る行数の最小性、断面間の曲面、
陰影や別の姿勢での誤差は保証しない。

## 一つの原稿から使う

次の例は横に 10 mm 膨らむ線を半分だけ戻し、根元から 25 mm の位置を読む。
出力は `[5.0, 0.0, -25.0]` になる。

```yu
use std::mark::layout3::*

my bend() =
    my keys = [key3 0 (xyz 0 0 0),key3 25 (xyz 10 0 (-25)),key3 80 (xyz 0 0 (-80))]
    my line = straighten3 "edge" keys 0.5
    sample3 "edge" line [25]

case (layout_error::wrap: bend()):
    ok ps -> say [ps[0].x,ps[0].y,ps[0].z]
    err e -> say e.show
```

[曲線](../../lib/std/mark/layout3/curve.yu)の `key3 t p` は、目盛り `t` と立体の点 `p` を対応させる。
目盛りは増加順で、図の行番号や経過時間も使える。
`straighten3 name keys amount` は、最初と最後の目盛りの間で `t` の比を求め、
両端をその比で内分する点へ各点を寄せる。両端と目盛りは動かない。長さは変わる。

`sample3 name keys ts` は、指定した目盛りの順に点を返す。重複や逆順も許す。
各座標を別々に三次エルミート補間する。端では隣との割線、途中では前後の割線の傾きの
重み付き調和平均を使い、横ばいと折り返しでは傾きを 0 にする。
目盛りに対して一階微分をつなぎ、区間の両端の値の間を通す。座標ごとの計算なので、絵を描いた
座標系で補間してから立体を回す。二枚の間で見えない部分の形は一意には決まらない。

## 断面から面を作る

- [断面](../../lib/std/mark/layout3/sweep.yu)の `station3` は中心の位置、幅、厚みを持つ。幅と厚みは直径で、単位は mm。
  `refine3 name rows steps` は隣り合う中心を直線で結んだ累積距離を目盛りにする。各区間を `steps` 個に分け、位置と直径を補間する。元の断面の数が `m` なら結果は `(m−1) × steps + 1` 断面になる。
- `follow3 name hint rows steps` はその分割を行い、最初の区間の方向を局所 Z、これに垂直な平面へ投影した `hint` の向きを局所 Y（厚み）として、以降の断面へ枠を運ぶ。
  [前髪](hair.md)のように取り付け面で最初の枠が決まるときは、`loft3 name start rows` にその枠と必要な断面を渡す。
- [面](../../lib/std/mark/layout3/mesh.yu)は `sweep_mesh3 shape sides caps` または `shell_mesh3 cuts sides caps` で作る。
  前者は曲線に沿う断面、後者は上から下に並べた楕円を受け取る。`sides` は一周の頂点数でそれぞれ 3 以上、4 以上。隣接する四角形は頂点を共有し、`caps` が真なら両端に多角形を一つずつ加える。
  `mesh3.vertices` は mm 単位の点、`mesh3.faces` は 0 始まりの頂点番号の列を面ごとに持つ。[OBJ への変換](wavefront.yu)で m 単位、上方 Y、1 始まりに直す。

目盛りの重複、順序違い、範囲外の照会は `bad_position`、点数不足や不正な割合、直径、分割数は `bad_size` になる。
中心が連続して同じ位置にあると `bad_direction`、最初の方向に厚みの目安が平行なら `parallel`、
断面の向きが反転して運び方が決まらないと `reversal` を返す。
幅に比べて曲がりが急なときの面の自己交差や、ほかの部品との干渉は別に調べる必要がある。
