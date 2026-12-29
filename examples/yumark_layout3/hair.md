# 頭の曲面に、前髪を並べる

`bangs 158 9 114` は、幅 158 mm の頭に 9 束を並べ、長さの基準を 114 mm にする。
毛先が一列にそろわないよう、中央からの順番に応じて長さを変える。一束だけなら指定した長さをそのまま使う。
[毛束の関数](fringe.yu)は、この例で使う普通の Yuami の関数である。

## 形を変える

[本棚の例](README.md#最初に試す)と同じ実行ファイルと書体を使う。リポジトリ直下から実行する。

```sh
yuami="${CARGO_TARGET_DIR:-target}/debug/yuami"
src=examples/yumark_layout3
out=$(mktemp -d)
echo "$out"
"$yuami" test "$src/hair_tests.yu"
"$yuami" "$src/hair.yu" -- 158 9 114 > "$out/hair.json"
"$yuami" "$src/hair.yu" -- 158 1 114 > "$out/single.json"
"$yuami" "$src/hair.yu" -- portrait > "$out/portrait.json"
"$yuami" -o "$out/hair.pdf" "$src/hair_paper.yu"
```

[紙面](hair_paper.yu)は上に四つの正面図、下に一束の横顔と断面を描く。赤が中央の束。
以下の幅は 29 個の断面のうち 15 番目で測った。頭の奥行きは 148 mm、高さは 152 mm、分け目は中心から左へ 12 mm。

| 入力 | 変えるもの | 中央の束の幅 |
| --- | --- | ---: |
| `158 9 114` | 基準 | 13.38 mm |
| `184 9 114` | 頭幅を広げる | 15.57 mm |
| `158 13 114` | 13 束に分ける | 9.26 mm |
| `158 9 98` | 16 mm 短くする | 12.31 mm |

長さを変えると、中心線の中点が頭の別の場所に移る。頭頂に近いほど同じ角度に入る幅が狭くなる。
奇数の束数だけを変えると、中央の束の中心線はそのままで、幅が束数に反比例する。
`fringe/1` からの番号は正面から見た左の根元からの順。中央は 9 束では `fringe/5`、13 束では `fringe/7` になる。

## 一束ずつ指定する

[入口](hair3.yu)と同じディレクトリに次の原稿を置く。末尾を `emit: bangs 158 9 114` に替えると、上の基準例になる。

```yu
use std::stats::numeric::root
use std::mark::drawing::{cos_deg,sin_deg}
use std::data::json::value::*
mod hair3;
use hair3::*

emit:
    my h = scalp 158 148 152 (-12)
    arrange3 h [
        cut3 {
            name:"fringe/centre", polar:12, azimuth:6, pitch:11.2,
            length:114, turn:-6, curl:1.2, lift:3.7, fullness:3.6, taper:0.53
        }
    ]
```

| 指定 | 意味 |
| --- | --- |
| `polar`、`azimuth` | 頭頂からの角度と、正面から右へ測る方位角。単位は度。極では根元を置かない。 |
| `pitch` | 一束が占める方位角の目安。曲面のその位置で幅に換算する。 |
| `length` | 29 個の中心を順に結んだ折れ線の長さ。単位は mm。 |
| `turn`、`curl` | 全体の横向きの変化と、毛先側の最後の 35% で加える角度。単位は度。 |
| `lift`、`fullness` | 面から中心までの最大の浮きと、断面の厚みの目安。単位は mm。 |
| `taper` | 細くし始める位置。根元を 0、毛先を 1 とする媒介変数の途中を指定する。 |

[三層の例](comb.yu)は主な 9 束の間に短い 8 束を置き、手前に細い 9 束を足す。
`portrait` で生成するのは頭の支持面と 26 束だけで、人物の顔、後ろ髪、リボンは含まない。
[コマンドの引数](hair.yu)は整数で、出力量を抑えるため束数は 1〜32 とした。原稿で `arrange3` に渡すリストにはこの制限はない。
`unreachable_length` は、下の極に達する前に指定長へ収束できなかったことを表す。任意の切り方の存在判定は行わない。

## Blender と GLB

Blender 4.5.3 のバックグラウンド実行を使う。出力先は新しいディレクトリ名にする。
`--angle 45` や `--angle 90` を変換時に加えると、保存するカメラの向きを変えられる。

```sh
blender -b --factory-startup --python-exit-code 1 -P "$src/to_hair.py" -- "$out/hair.json" "$out/base"
blender -b --factory-startup --python-exit-code 1 -P "$src/verify_hair.py" -- "$out/hair.json" "$out/base"
```

`base/hair.blend` と `base/hair.glb` を開くと、`Head` の下に `Surface` と各束がある。
各束の原点は根元である。Blender には `Root`、`Tip` の頂点グループと、毛の流れに沿う `Flow` の UV を残す。
首振りを試すには、[ロボットの例](scenes.yu)で作った 4 秒の姿勢列から向きだけを使う。

```sh
"$yuami" "$src/main.yu" -- motion > "$out/motion.json"
blender -b --factory-startup --python-exit-code 1 -P "$src/to_hair.py" -- "$out/portrait.json" "$out/layers" --motion "$out/motion.json"
blender -b --factory-startup --python-exit-code 1 -P "$src/verify_hair.py" -- "$out/portrait.json" "$out/layers" --motion "$out/motion.json"
```

## 座標と検査

- [頭の曲面](scalp.yu)は楕円体の上半分を `part × (z / rz)²` だけ X 方向へずらす。`level3` の 0 が表面で、負なら内側。値は距離を表さない。
- [断面](../../lib/std/mark/layout3/sweep.yu)の局所 X は幅、Y は厚み、Z は毛先に向かう接線。最初の Y は面の外向き法線に合わせる。次の接線への最短回転で枠を運ぶので、直線や変曲点も扱える。長さゼロの区間は `bad_direction`、折り返しは `reversal` になる。
- JSON の `head` に両極と緯線、`locks` に名前、指定値、実測長と断面列を出す。各 `sections` の要素に中心 `center`、三軸を列の順に並べた `basis`、全幅 `width`、厚み `thickness`、16 頂点の `rim` がある。[変換](sweep_mesh.py)は隣の断面の同じ番号を結び、mm を m に直す。
- [数値検査](measure_hair.py)は NumPy を使う。`python3 "$src/measure_hair.py" "$out/hair.json"` で束ごとの誤差と根元の間隔を得る。根元同士を結ぶ直線に投影した隙間は正、重なりは負。`normal_deg` は進行方向で隣り合う側面の法線の最大角度。両端のふたは含まない。
- [読み戻し](verify_hair.py)は両形式で頂点と接続を調べ、三角形の交差で根元の接触を確かめる。位置の許容差は 0.001 mm、軸のずれは 0.00001。根元側の最初の 4 分の 1 では支持面への食い込みを許す。それより先は、面の内部も含めて支持面の外側にあるかを調べる。
- 隣同士の束は意図して重ねる。髪同士の衝突回避、頭以外の障害物、揺れの計算、Blender での手直しの原稿への反映は扱わない。動画の検査は離散的なコマ単位で行う。
