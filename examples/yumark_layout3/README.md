# 図鑑を足すと、リボンはどこへ動く？

下段に赤い図鑑を加えると、本棚が大きくなり、上に載せたロボットのリボンが右へ 33 mm、奥へ 19 mm、上へ 62 mm 動く。
図鑑を低くすると、左右と奥行きの位置は変わらず、高さだけが元に戻る。
[立体組版の計画](../../notes/plan/2026-12-28-yumark-layout3.md)の第 1 段階を、作例内の関数で試す。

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

## 原稿を変える

[本棚](shelf.yu)では `volumes` の末尾に一冊加える。`row3` は各冊の左手前下をそろえ、幅に 2 mm ずつ間隔を加えて並べる。
`bookcase` は各段を棚板と本の組にし、`stack3` で 12 mm ずつ空けて積む。最も高い本が替われば上段も動く。

[ロボット](robot.yu)では、片方の取り付け点をもう片方に合わせる。次が本棚とロボットをつなぐ関数の全体である。

```yu
pub on_shelf shelf span =
    my child = named3 "toy": toy span
    attach3 shelf "roof" child "toy/body/feet"
```

`roof` は天板中央、`toy/body/feet` は両足の間の床面。`attach3` は二点の差だけ子を平行移動し、親の座標系を保つ。
リボンでも同じ計算を使う。`bow` の引数を変えると、結び目を保って左右の輪が広がる。

| [組版の関数](layout3.yu) | 戻り値と測り方 |
| --- | --- |
| `box3`、`group3` | 直方体を一つ作る。複数をまとめるときは全体を包む最小の軸平行な箱を測る。 |
| `shift3`、`named3` | 部品と点を一緒に動かすか、全体に名前を付ける。子の名前には `/` で区切った接頭辞が付く。 |
| `row3`、`depth3`、`stack3` | X、Y、Z 方向に並べる。空列と負の間隔を拒否する。先頭と末尾には間隔を足さない。 |
| `pin3`、`locate3`、`attach3` | 点を付ける、名前で探す、二点を合わせる。箱の外に置いた点は寸法に含めない。 |
| `check_names3`、`clashes3` | 重複名や部品とグループの同名を検出する。重なった対は両方の名前と三方向の重なり量を返す。 |

単位は mm。左手前下を基準に右へ X、奥へ Y、上へ Z が増える。`assembly` の `lo` と `hi` は各軸の最小値と最大値で、負の位置も保つ。
直方体同士の面、辺、頂点の接触を許す。この作例の干渉検査は全対を調べ、三方向の重なりがすべて 0.0000001 mm を超えた場合だけ報告する。

## Blender で開く

Blender 4.5.3 で確認した。前のコマンドに続けて、部品表から `layout3.blend` と `layout3.glb` を作る。再実行するときは手で編集したファイルと出力先を分ける。

```sh
blender -b --factory-startup --python-exit-code 1 -P "$src/to_blender.py" -- "$out/models.json" "$out"
blender -b --factory-startup --python-exit-code 1 -P "$src/verify_blender.py" -- "$out/models.json" "$out"
```

[変換](to_blender.py)は mm を m に直し、各案を比較のために左右に並べる。`B/toy/head` を回すと、子の `B/toy/head/bow` も一緒に動く。
部品表の `links` に、接続先の `target` と子の取り付け点 `origin` を対で残す。次はリボンの例である。

```json
{"target":"toy/head/crown","origin":"toy/head/bow/tie"}
```

二つの名前が分かれた先で、子の最初のグループ `toy/head/bow` は `tie` を原点とする。固定された部分は親の座標系を継ぐ。
同じグループに複数の回転中心が指定される構成は変換時に拒否する。部品と点の区別、元の名前、接続先はそれぞれ `layout_kind`、`layout_path`、`layout_target` に残す。

[読み戻し検査](verify_blender.py)は両形式を別々に開き、各案の座標に戻して頂点から外寸を測る。数値の許容差は 0.001 mm。
部品表との位置や寸法の違い、名前や親の変化、取り付け点と回転中心のずれ、箱の食い込みを調べる。
PDF は直方体を正面から奥順に描く。立体には仕上げの面取りを加え、照明、床、カメラは Blender 側にだけ置く。
回転後の干渉、曲面、Blender での編集内容を原稿へ戻す処理はこの検査の範囲外である。
