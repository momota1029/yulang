# 図鑑を足すと、リボンはどこへ動く？

下段に赤い図鑑を加えると、本棚が大きくなり、上に載せたロボットのリボンが右へ 33 mm、奥へ 19 mm、上へ 62 mm 動く。
図鑑を低くすると、左右と奥行きの位置は変わらず、高さだけが元に戻る。
次に、ロボットだけを取り出して首をかしげる。リボンの結び目は左右へ動くが、頭から測った位置は変わらない。
[立体組版の計画](../../notes/plan/2026-12-28-yumark-layout3.md)の第 1・第 2 段階を、`std::mark::layout3` の関数で試す。
第 3 段階の[頭の曲面に前髪を並べる例](hair.md)では、同じ局所座標系を使って曲線に沿って断面を運ぶ。頭の幅、束の数、毛先までの長さを原稿から変えられる。
[正面図と横図から提灯を組む例](views.md)では、絵から測った区間を立体の断面に戻す。横図だけを変えたときに、どの寸法が動くかを PDF と OBJ で比べられる。

[リボンの曲がりを変える例](curves.md)では、両端を留めたまま線を整え、断面を運んで面を張る。三通りの結果を PDF と Blender で比べる。
[断面を減らす例](curves.md#絵で決めた六つの断面を残す)では、絵の六つの印を保ち、外周のずれを 0.25 mm 以内に抑える。
[撮影台の例](camera.md)では、三本が画面内に収まる位置までカメラを引き、同じ目標へ二つの面光源を向ける。
[目の位置を決めてから髪を収める例](camera.md#目の位置を決めてから髪を収める)では、画面上の一点を動かさずに構図を調整する。

## 最初に試す

リポジトリ直下から実行する。部品表とテストには Yuami の `syntax` が必要で、PDF には `pdf` と[組版用の書体](../yumark_graphics/README.md#組版する)も使う。
標準の書体を別の場所に置いた場合は `YUMARK_FONTS` にそのディレクトリを指定する。

```sh
cargo build --locked -p yu-core --features syntax,pdf --bin yuami
yuami="${CARGO_TARGET_DIR:-target}/debug/yuami"
src=examples/yumark_layout3
out=$(mktemp -d)
echo "$out"
"$yuami" test "$src/tests.yu"
"$yuami" "$src/main.yu" > "$out/models.json"
"$yuami" -o "$out/layout3.pdf" "$src/paper.yu"
```

[三つの入力](scenes.yu)から [PDF](paper.yu) と [JSON](main.yu) を作る。PDF の外寸は本棚だけを測った値。JSON の `lo` と `hi` はロボットとリボンまで含む。

| 案 | 図鑑の高さ | 本棚の外寸 | 結び目の位置 |
| --- | ---: | --- | --- |
| A | 追加前 | 251 × 157 × 403 | (125.5, 54.5, 580) |
| B | 248 | 317 × 195 × 465 | (158.5, 73.5, 642) |
| C | 180 | 317 × 195 × 403 | (158.5, 73.5, 580) |

任意の 1 案を組むには、図鑑の高さとリボンの幅を整数の mm で渡す。下の例は高さ 220 mm、幅 120 mm で、結び目は高さ 614 mm になる。図鑑は背の飾りが収まる 52 mm 以上、リボンは結び目の幅 20 mm を超える寸法にする。

```sh
"$yuami" "$src/main.yu" -- 220 120 > "$out/custom.json"
```

## 立体を紙面に並べる

立体の寸法を変えるときは mm で計算する。紙面上で図の位置だけを変えるときは、投影した図を
[`scope`](../../lib/std/mark/drawing.yu) で囲み、`translate` で移す。移動量は紙面の単位（1 em の千分の一）で与える。
例えば [前髪の四つの図](hair_paper.yu) は、それぞれ頭の中心を原点に描き、`scope translate(x,y)` で頭とラベルを一緒に並べる。

`scope` は内側の描画命令をまとめてから外側に渡す。[リボン](ribbon_paper.yu) は１本ずつ、
[提灯](views_paper.yu) は上下の断面で挟んだ帯ごとにまとめた。帯の塗り重ねは下から上の順を保つ。
同じ断面を二つの帯で使うので、頂点を紙面に映した位置は最初に全段分を計算して共有する。

## 原稿を変える

[本棚](shelf.yu)では `volumes` の末尾に一冊加える。`row3` は各冊の左手前下をそろえ、幅に 2 mm ずつ間隔を加えて並べる。
`bookcase` は各段を棚板と本の組にし、`stack3` で 12 mm ずつ空けて積む。最も高い本が替われば上段も動く。

[ロボット](robot.yu)では、片方の取り付け点をもう片方に合わせる。次が本棚とロボットをつなぐ関数の全体である。

```yu
pub on_shelf shelf span =
    my child = named3 "toy": toy span
    attach3 shelf "roof" child "toy/body/feet"
```

`roof` は天板中央、`toy/body/feet` は両足の間の床面。`attach3` は親の座標系を保ち、子の取り付け点と向きを親に合わせる。
この例では向きが同じなので、二点の差だけ子を平行移動する。
リボンでも同じ計算を使う。`bow` の引数を変えると、結び目を保って左右の輪が広がる。

| [組版の関数](../../lib/std/mark/layout3.yu) | 戻り値と測り方 |
| --- | --- |
| `box3`、`group3` | 直方体を一つ作る。複数をまとめるときは全体を包む最小の軸平行な箱を測る。 |
| `shift3`、`named3` | 部品と点を一緒に動かすか、全体に名前を付ける。子の名前には `/` で区切った接頭辞が付く。 |
| `row3`、`depth3`、`stack3` | X、Y、Z 方向に並べる。空列と負の間隔を拒否する。先頭と末尾には間隔を足さない。 |
| `pin3`、`locate3` | 向きを変えずに点を付ける。名前から位置を得る。箱の外に置いた点は寸法に含めない。 |
| `socket3`、`frame_at3`、`attach3` | 位置と向きを持つ点を付ける。名前から両方を得る。親と子の点を向きまで合わせる。 |
| `move3`、`support3` | 全体を回転、移動する。指定した方向に最も遠い部品の端を、方向ベクトルとの内積で測る。 |
| `check_names3`、`clashes3` | 重複名や部品とグループの同名を検出する。干渉した部品の名前と外接箱の重なり量を返す。 |

単位は mm。左手前下を基準に右へ X、奥へ Y、上へ Z が増える。`assembly` の `lo` と `hi` は各軸の最小値と最大値で、負の位置も保つ。
直方体同士の面、辺、頂点の接触を許す。外接箱が重なった対は、両方の面の法線と辺同士の外積から最大 15 方向を調べる。
どれか一方向で二つの射影が離れるか、食い込みが 0.0000001 mm 以下なら干渉に数えない。`overlap` は X、Y、Z に沿った外接箱の重なり量を示す。部品を動かして干渉を解く距離とは異なる。

## 自分の部品をつなぐ

次を `stand.yu` として保存する。`std::mark::layout3` は Yuami に同梱されているので、この一ファイルだけで試せる。

```yu
use std::mark::layout3::*

my stand() =
    my pole = box3 "pole" (31,45,73) 12 12 80
    my top = facing3 "top" (xyz 6 6 80) (xyz 1 0 0) world3.up
    my base = socket3 "top" top pole
    my board = box3 "board" (242,67,101) 40 4 20
    my sign = pin3 "bottom" (xyz 20 2 0) board
    attach3 base "top" sign "bottom"

case (layout_error::wrap stand()):
    ok u ->
        my s = size3 u
        say [s.x,s.y,s.z]
    err e -> say e.show
```

`yuami stand.yu` を実行すると、支柱の上で看板が右を向き、全体の外寸は `[12.0, 40.0, 100.0]` になる。
`xyz 1 0 0` を `xyz 0 (-1) 0` に替えると正面を向き、`[40.0, 12.0, 100.0]` になる。

## 首をかしげる

```sh
"$yuami" "$src/main.yu" -- poses > "$out/poses.json"
"$yuami" -o "$out/poses.pdf" "$src/poses.yu"
"$yuami" "$src/main.yu" -- pose 30 10 > "$out/right.json"
"$yuami" "$src/main.yu" -- motion > "$out/motion.json"
"$yuami" "$src/main.yu" -- frame 19 > "$out/19.json"
```

`pose` の二つの整数は顔を振る角度と、そこからかしげる角度を度で表す。振りが正なら画面の右を向き、正面での傾きが正なら頭頂が右に寄る。
頭の上方向が水平か下向きになると支点の高さを求められないため、`bad_direction "neck-top"` を返す。
`poses` と[紙面](poses.yu)は、[同じ動き](scenes.yu)から次の 3 コマを抜き出す。座標の単位は mm。

| 図 | コマ | 振り・傾き | あごの高さ | リボンの結び目 |
| --- | ---: | --- | ---: | --- |
| L | 30 | −30°・−10° | 85.93 | (13.11, 25.81, 183.42) |
| F | 0 | 0°・0° | 84.00 | (40.00, 14.00, 183.00) |
| R | 90 | 30°・10° | 85.93 | (66.89, 25.81, 183.42) |

`motion` は静止時の部品表に、毎秒 30 コマ、4 秒分の姿勢を添える。`frames` の各項目にあごの位置と向き、結び目の位置、全体の外寸を測るための `lo` と `hi` がある。
`frame` は指定したコマだけを最初から組み直す。再生範囲は 0 から 119。終端を照合するため 120 も指定でき、0 と同じ姿勢になる。

### 向きと取り付け点

[座標変換](../../lib/std/mark/layout3/frame.yu)の `facing3` は、名前、位置、正面、上の目安を受け取る。正面を保ち、上の目安から正面に沿った成分を除いて向きを決める。
長さがゼロなら `bad_direction`、正面と上が平行か、なす角の正弦が 10⁻⁹ 以下なら `parallel` として点の名前を返す。
`basis` は局所座標の右、奥、上の 3 軸を列ごとに並べたもの。正面は奥の逆向きになる。回転した直方体では `size` に元の三辺の長さを残す。向きが全体と同じ場合は `basis` を省き、`hi − lo` が三辺の長さになる。

たとえば `u` が `scenes::actor` で作った立体なら、結び目をあごの座標で測る処理は次のように書ける。

```yu
my chin = frame_at3 u "toy/head/chin"
my tie = locate3 u "toy/head/bow/tie"
my local = apply3 (inverse3 chin) tie
```

この `local` は 3 コマとも (0, −24, 99) になる。`compose3 outer inner` は内側から順に適用し、`align3 target origin` は子の原点から親の取り付け先への変換を得る。
頭の底面は平らなので、中心だけで回すと肩や首に食い込む。動かす作例では首に 16 × 16 × 6 mm の台を足し、あごの底面の法線方向に胴体を測って、底面が触れる高さまで支点を上げる。
これはこのロボットの作り方であり、任意の形状を自動で接触させる機能は含まない。

[正面図](project.yu)はシルエットが重なる対だけを調べ、二つの箱を隔てる平面から奥行きの順を決めて面を塗る。
食い込みがある場合や、順序が循環して面を分割する必要がある場合は描画を中止する。

## Blender で開く

Blender 4.5.3 で確認した。前のコマンドに続けて、部品表から `layout3.blend` と `layout3.glb` を作る。再実行するときは手で編集したファイルと出力先を分ける。

```sh
blender -b --factory-startup --python-exit-code 1 -P "$src/to_blender.py" -- "$out/models.json" "$out"
blender -b --factory-startup --python-exit-code 1 -P "$src/verify_blender.py" -- "$out/models.json" "$out"
```

3 姿勢の比較には `--front` で正面カメラを使う。動画用のデータでは自動で正面になる。

```sh
blender -b --factory-startup --python-exit-code 1 -P "$src/to_blender.py" -- "$out/poses.json" "$out/poses" --front
blender -b --factory-startup --python-exit-code 1 -P "$src/verify_blender.py" -- "$out/poses.json" "$out/poses"
blender -b --factory-startup --python-exit-code 1 -P "$src/to_blender.py" -- "$out/motion.json" "$out/motion"
blender -b --factory-startup --python-exit-code 1 -P "$src/verify_blender.py" -- "$out/motion.json" "$out/motion"
```

[変換](to_blender.py)は mm を m に直し、各案を比較のために左右に並べる。`B/toy/head` を回すと、子の `B/toy/head/bow` も一緒に動く。
部品表の `links` に、接続先の `target` と子の取り付け点 `origin` を対で残す。次はリボンの例である。

```json
{"target":"toy/head/crown","origin":"toy/head/bow/tie"}
```

二つの名前が分かれた先で、子の最初のグループ `toy/head/bow` は `tie` を原点とする。固定された部分は親の座標系を継ぐ。
同じグループに複数の回転中心が指定される構成は変換時に拒否する。部品と点の区別、元の名前、接続先はそれぞれ `layout_kind`、`layout_path`、`layout_target` に残す。

動画では `P/toy/body/neck-top` と `P/toy/head` にだけ位置と回転のキーを打つ。結び目の位置は照合に使う。
GLB がちょうど 4 秒になるよう、120 コマ目に先頭の姿勢をもう一度置く。Blender での再生は 119 コマ目まで。

[読み戻し検査](verify_blender.py)は両形式を別々に開き、頂点を各部品の座標で測って面取り前の直方体を復元する。
部品名、親、回転中心、取り付け点を照合し、回転後の 8 頂点から外寸と干渉を調べる。許容差は位置と寸法が 0.001 mm、各軸の成分が 0.00001。
動画についても終端を含む各コマを調べる。コマの間の衝突、面取り後の曲面、Blender での編集内容を原稿へ戻す処理は検査の範囲外である。
