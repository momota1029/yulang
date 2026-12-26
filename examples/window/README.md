# Yulang の絵を動かして音を鳴らす

## 最初のゲームを書く

[`std::game`](../../lib/std/game.yu) は窓を開き、フレームごとに入力を読んで一枚の絵を表示する。
次の例を `dot.yu` に保存し、[起動する](#起動する)の手順でビルドした CLI から
`target/debug/yulang dot.yu` を実行する。クリックした場所に丸が移り、短い音が鳴る。

```yulang
use std::game::*

my $dot = pt 320 180
game 640 360: \f ->
    case f.click:
        nil -> ()
        just p ->
            &dot = p
            tone(440,90)
    background f: ink 15 22 42
    fill ink(255,200,85): circle $dot 18
```

フレームをまたいで覚えておく値は `$dot` のように `game` の外に置く。
`\f ->` の本体では `fill` や `text_at` を直接呼べる。絵を描かずに次へ進むときは
`next`、ゲームを終えるときは `last` を使う。どちらもそのフレームの絵は表示しない。
それまでの変数の更新や音の要求は残る。Esc または閉じるボタンでも終了できる。

| `game_frame` の値 | 内容 |
| --- | --- |
| `f.width`, `f.height` | `game` に渡した絵の幅と高さ。 |
| `f.mouse` | 現在の位置 `just p`。絵の外や未観測のときは `nil`。 |
| `f.click` | 未読の左クリックを古い順に一件。なければ `nil`。押した後でマウスを動かしても押した位置を保つ。 |
| `f.keys` | 一度に読み取ったキーの集合。`held`、`pressed`、`released` で調べられる。 |
| `f.time_ms` | 窓を開いてからの経過ミリ秒。 |
| `f.dt` | 前のフレームからの秒数。最初は 0、最大 0.05。 |
| `f.steps` | 物理を進める回数。10 ミリ秒未満の端数を繰り越し、各フレームで 0～5 回進める。 |

### キーボード

`held f "left"` は左矢印を押している間、`pressed f "space"` は前回から今回の間に
スペースを押したとき、`released f "space"` は離したときに真になる。
短いタップでは押下と解放が同じフレームで真になることがある。
何度調べても同じフレームでは値が変わらない。独自のループでは `std::window::poll_keys()` で読み取る。
キー名は GPUI に従い、矢印は `left`、`right`、`up`、`down`、英字は小文字を使う。
Esc は終了用。ウィンドウが非アクティブになると押していたキーは解放される。

### 動く的に当てる

[![TAP で的を一度捉え、連続記録と最高記録がともに 1 になった画面](tap.png)](tap.yu)

[TAP](tap.yu) は壁で跳ね返る的をクリックするゲームである。的にマウスを重ねると色が変わり、
当てると反対側へ移る。外すと連続記録が 0 に戻る。
クリックを直前の絵の位置で判定してから、次の位置へ的を進める。
`advance_frame f room disks` で球を `f.steps` 回進め、結果の `bodies` を次のフレームに渡す。
`inside_disk p disk` は点が円の内側にあるかを調べる。円周は含めない。

独自のループでも、`use std::game::{frame_timing, step_seconds}` で時間の計算だけを使える。
`frame_timing elapsed_ms carry_ms` に前回からのミリ秒と前回の端数（初回は 0）を渡す。
結果の `steps` 回だけ `step_seconds` 秒ずつ更新し、`carry_ms` を次回に渡す。
[CHIMES](chimes.yu) はこの形で物理を進め、入力と表示を自分で組み立てている。

## 夜の空を飛ぶ

[![NIGHT POST で一つ目の目印をくぐり、二つ目の高さまで上昇した飛行機](night_post.png)](night_post.yu)

[NIGHT POST](night_post.yu) は夜の山あいを飛び、五つの目印をくぐるゲームである。
飛行機の中心が上下の明かりの間を通るように操縦する。失敗したら、手前まで巻き戻して別の飛び方を試せる。

| 操作 | キー |
| --- | --- |
| 出発する。結果画面からは最初から遊び直す | Space |
| 上昇する、下降する | ↑、↓ |
| 一時停止する、再開する | P |
| 押している間だけ速度を 1/4 にする | S |
| 押している間は巻き戻し、離した位置から操縦を再開する | ← |
| 記録の先頭から無音で再生する | R |

### 絵を動かす

`pixels` は同じ長さの文字列を行として読み、パレットにある一文字を一画素にする。
`.` は透明である。例えば、次の二枚を `game` の外で作っておく。

```yulang
my palette = [("x",ink 99 236 210)]
my wings = [pixels palette ["x.x",".x."], pixels palette [".x.","x.x"]]
```

描画中に `sprite_at(zoom=6,angle=15,pt 80 90,animation_frame f.time_ms 120 wings)`
を呼ぶと、120 ミリ秒ごとにコマが替わる。画像の中心が (80, 90) に来る。
倍率は正の数、角度は時計回りを正とする度数である。停止中や巻き戻し中に絵の動きも
合わせるには、窓の経過時間の代わりに飛行記録に含めた時刻を渡す。

`follow f target` は対象のワールド座標を画面中央に置くカメラを返す。
`follow(zoom=2,f,target)` で倍率を変え、`scroll cam 180 0` で中心を右に 180 動かせる。
`with_camera cam:` の下に地形や飛行機を描き、その外に得点や操作説明を描く。
`on_screen cam p` はワールドの点を画面の点に、`in_world cam p` はクリック位置などを
ワールドの点に変換する。線幅と文字の大きさは一定である。

### 場面と時間を切り替える

`scenes 720 420 title: \(f,scene) ->` の本体で一枚を描き、次に表示する場面を返す。
場面の型はゲームごとに決める。作例では列挙型 `page` の値を `case` で分け、
飛行中も結果の表示中も、同じ窓と飛行記録を使う。

`time_scale f.steps percent carry` は更新回数 `steps` と次回に渡す端数 `carry` を返す。
初回の端数は 0。速度は通常が 100、一時停止が 0、1/4 速が 25 である。

| 操作 | 戻り値 |
| --- | --- |
| `timeline limit initial` | 初期値を含めて最大 `limit` 件を保持する履歴 |
| `remember h state` | 新しい値を加えた履歴。巻き戻した後はその先の記録を置き換える |
| `rewind h` | 一つ前の値に戻った履歴。先頭で止まる |
| `replay_start h` | 保持している最初の値に戻った履歴 |
| `replay_step h` | 記録を一つ先に進めた履歴。末尾で止まる |
| `seek_snapshot h i` | 保持している最古の値を 0 として、`i` 番目に移った履歴。範囲外なら近い端で止まる |
| `branch_here h` | 現在の値とそれ以前の記録だけを残した履歴。現在の値は重複しない |

どの操作も新しい履歴を返す。`h.current` で今の値を読む。
作例では 10 ミリ秒ごとに位置、傾き、得点、終了判定を保存する。
リプレイは保存した値を描くので、過去の入力を処理したり得点の音を鳴らしたりしない。

履歴にはゲームで定義した構造体も保存できる。現在の処理系では、別の構造体のフィールドに
`log:history flight` と直接型を書くと `Unsupported(TypeExpression)` になる。
作例では履歴を単独の変数に置いている。ほかの値とまとめる場合は、
`struct route 'a {log:'a, carry:int, paused:bool, replay:bool}` のように履歴の型を引数に取り、
`timeline` の結果から推論させる。

## PNG を一度読み、何度も描く

[![STARFIELD で星を線で結び、次に置く星をカーソルで動かしているところ](starfield.png)](starfield.yu)

[STARFIELD](starfield.yu) はクリックした場所に星を置き、星座を描く作例である。
星は 64 個まで置ける。Z で最後の星を消し、Space で最初の五つに戻す。
置いた星とカーソルの星は、同じ
[21 × 21 画素の画像](star.png)を倍率と角度を変えて描いている。

```yulang
use std::game::*

my star = load_png "examples/window/star.png"
game 640 360: \f ->
    background f: ink 15 20 47
    sprite_at(zoom=3,angle=f.time_ms/20,pt 320 180,star)
```

リポジトリのルートから実行する。相対パスは実行時の作業ディレクトリを基準とする。
`load_png` は同じパスを一度だけ読み込む。`star.width` と `star.height` は元の画像の幅と高さである。
`pixels` の絵と同じように `with_camera` の中で描いたり、`animation_frame` のコマに混ぜたりできる。
従来の `sprite {layers:...}` を直接書いていた場合は、原寸の `width`、`height` と
`raster:nil` を加える。`pixels` から作る場合は変更不要である。

対象はネイティブの窓で使う静止 PNG のドット絵である。1 ファイル 8 MiB、縦横それぞれ 1024 画素、
完全に透明な画素を除いて 1024 色、横に同じ色が続く区間は 32768 本まで。
一回の実行で読み込める枚数と一枚の絵に描ける量の上限は[設計メモ](../../notes/design/2026-12-26-window.md#png-を一度読み何度も描く)を参照。

## 一枚の絵から島を作る

[![LANTERN ISLES で木の間から橋に続く道と二つの灯りが見える](lantern_isles.png)](lantern_isles.yu)

[LANTERN ISLES](lantern_isles.yu) は二つの島にある三つの灯りを集めるゲームである。
矢印キーで一マスずつ歩き、長押しで歩き続ける。木、岩、水は通れない。右の島へは橋を渡る。
R で[通り過ぎたマスまで巻き戻せる](#戦闘の前まで巻き戻す)。Space で初期位置に戻り、
集めた灯りも元に戻る。E で[地図を編集する](#島のマップエディタ)。

[スプライトシート](isles.png)は 64 × 48 画素で、一コマは 16 × 16 画素である。
`sprite_sheet 16 16` で分けると、左上から右へ、次に一段下の左端から右へと順に
12 枚の `sprite` が並ぶ。上二段の 0～7 が地形、下段の 8～10 が主人公、11 が灯りである。

次の例では同じシートを使って小さな島を描く。リポジトリのルートから実行する。

```yulang
use std::game::*

my art = sprite_sheet 16 16: load_png "examples/window/isles.png"
my land = tilemap [("草",art[0]),("木",art[2]),("水",art[3])] [
    "水水水水水",
    "水木草草水",
    "水水水水水"
]
my here = tile_center land 2 1

game 400 240: \f ->
    my cam = follow(zoom=5,f,here)
    draw_map f cam land
    with_camera cam: sprite_at(here,art[8])
```

`tilemap` は同じ寸法の絵を一文字ずつに割り当て、行ごとに並べる。
`pixels` で作った絵も使える。`.` は何も描かないマスである。行の長さはそろえ、
シートの幅と高さはそれぞれコマの幅と高さで割り切れるようにする。

| 操作 | 結果 |
| --- | --- |
| `tile_code land 2 1` | 左上を列 0、行 0 として、3 列目の上から 2 番目を読む。ここでは `just "草"`。 |
| `tile_center land 2 1` | マスの中心をワールド座標で返す。ここでは (40, 24)。 |
| `tile_cell land p` | ワールド座標の点を含むマスの列と行を `just (列,行)` で返す。地図の外なら `nil`。 |
| `tile_at land p` | ワールド座標の点を含むマスを読む。画面の点なら先に `in_world cam p` で戻す。 |
| `replace_tile land 1 1 "草"` | 木を草に塗り替えた地図を返す。元の `land` は残る。地図の外や未登録の文字はエラーになる。 |
| `tile_rows land` | 地図を改行を含まない文字列のリストに戻す。同じ割り当てで `tilemap` に渡せる。 |
| `tile_entries land` | 空きマスを除く `(列,行,文字)` のリストを返す。上の行から順に、各行を左から右へ読む。 |
| `draw_map f cam land` | 画面に一部でも入るマスを描く。カメラの変換もこの関数で行う。 |

マスの左辺と上辺はそのマスに含める。空きマスを読むと `just "."`、地図の外なら `nil` になる。
作例の `passable` は移動先の文字を読んで通れるかどうかを決める。
主人公や灯りは同じカメラの `with_camera` の中で重ね、得点はその外に描く。
地図が画面から外れる場面では、先に `background` で背景を描いておく。

### 島のマップエディタ

[![島の編集画面。右側で地形を、下側でスライムと宝箱を選ぶ](island_editor.png)](lantern_isles.yu)

リポジトリのルートから編集画面を開く。最初は **1** で草を選び、主人公のすぐ上の木を
クリックしてみよう。**E** でゲームに戻り、上矢印を押すと、木のあった場所へ歩いて行ける。
もう一度 **E** を押すと、塗った地図と編集履歴を保ったまま編集に戻る。

```sh
target/debug/yulang run examples/window/lantern_isles.yu -- edit
```

| 操作 | 編集画面での動き |
| --- | --- |
| 1～8 または右の絵をクリック | 草、花、木、水、橋、道、岩、睡蓮から選ぶ。 |
| 9 / 0 または下の絵をクリック | スライム / 宝箱を選ぶ。 |
| X | 地形を残してスライムや宝箱だけを消す道具に切り替える。 |
| 地図をクリック | 一マス塗る。ポインターの列と行は地図の下に表示する。 |
| Space を押したままマウスを動かす | フレームごとにポインターの下を塗る。 |
| Z / Y | 一つ取り消す / やり直す。現在の地図を含めて直近 100 枚を保持する。 |
| R | 作例の最初の地形に戻し、スライムと宝箱をすべて消す。これも Z で取り消せる。 |
| G | 格子を表示 / 非表示にする。 |
| E | 今の地図を初期位置から遊ぶ。保存は不要。 |
| S | 表示中の地図を保存する。 |
| Esc | 終了する。未保存の変更は失われる。 |

引数なしのゲームと `-- edit` は作業ディレクトリの `lantern_isles.map` を共有する。
ファイルがなければ作例の島から始め、最初に S を押した時点で作成する。
別の島を作るときは、保存先を指定して編集し、保存後に同じファイルを開く。

```sh
target/debug/yulang run examples/window/lantern_isles.yu -- edit my_island.map
target/debug/yulang run examples/window/lantern_isles.yu -- play my_island.map
```

地図の先頭 13 行は横 23 マスの地形で、1～8 を順に
`g` `,` `T` `~` `+` `=` `#` `o` で表す。改行は LF と CRLF を読み込み、LF で保存する。
スライムや宝箱を置くと、その下に `[objects]` の行と同じ寸法の配置図が加わる。
`E` はスライム、`C` は宝箱、`.` は空きマスである。すべて消すと地形だけの形式に戻る。

スライムと宝箱は草、花、橋、道に一マス一つずつ置ける。主人公の初期位置と三つの灯りは
固定で、その四マスには置けない。木や水に変えたいマスに宝箱があれば、先に X で消す。
すべての灯りに行けるかは試遊で確かめる。

`Unsaved` は未保存、`Saved` は保存済みを示す。保存時にファイルの内容が前回の読み込みや
保存から変わっていたら、`File changed` と表示して書き込みを中止する。
外部の変更を採用する場合は、未保存の編集を破棄してよいことを確かめてから開き直す。
比較と書き込みは別の操作なので、同じファイルを同時に編集するのは避ける。

### スライムと宝箱の振る舞いを書く

[![主人公の右手に宝箱と赤いスライムが並ぶ。上部に宝石の個数を表示する](slime_trail.png)](slime_trail.map)

[見本の島](slime_trail.map)を開き、右へ二歩進む。一歩目で宝箱が開いて宝石が一つ増える。
二歩目にスライムが向きを変えて主人公のマスに入ると、宝石を一つ使って倒せる。

```sh
target/debug/yulang run examples/window/lantern_isles.yu -- play examples/window/slime_trail.map
```

宝石なしで捕まったら R で[一歩戻る](#戦闘の前まで巻き戻す)か、Space でやり直す。宝箱が開くのは一度だけである。
Space での再開時と E での試遊開始時には、置いたときの配置から始まる。
見本を残して編集する場合は、ファイルを複製し、`-- edit` に複製先を指定する。

遊び方は [`rules.yu`](lantern_isles/rules.yu) の三つの関数で変更できる。

| 関数 | 呼び出す場面と戻り値 |
| --- | --- |
| `open_chest gems` | 未開封の宝箱を踏む。開封後の宝石の個数を返す。 |
| `meet_enemy gems` | スライムと同じマスに入る。`just 残りの個数` を返すと敵が消え、`nil` で捕まる。 |
| `patrol turn dx free` | 主人公が一歩進むたびに各スライムの移動を決める。左は −1、右は 1、待機は 0 を返す。 |

たとえば `open_chest` の定義を次の一行に置き換えて、同じコマンドでもう一度起動する。
今度はスライムを倒した後にも宝石が一つ残る。

```yulang
pub open_chest gems = gems+2
```

`turn` は主人公が実際に歩いた歩数、`dx` は今の進行方向で、`free dx` はその方向の
隣のマスが空いていて移動できるかを返す。見本では偶数歩に動き、前がふさがっていれば引き返す。
主人公が踏んだスライムはその場にとどまり、全員の移動後に接触を一度だけ判定する。
絵を変えるときは [`pieces.yu`](lantern_isles/pieces.yu) の `pixels` の行を書き換える。

### 遊びながらルールを書き換える

リポジトリのルートで、末尾に `--watch` を付けて見本の島を開く。

```sh
target/debug/yulang run examples/window/lantern_isles.yu -- play examples/window/slime_trail.map --watch
```

1. 上の欄に `Live 1` が出たら、右へ一歩進んで宝箱を開ける。
2. 窓を開いたまま [`rules.yu`](lantern_isles/rules.yu) の `meet_enemy` の中で
   `just(gems-1)` を `just gems` に変えて保存する。
3. `Live 2` に変わったら、もう一歩右へ進む。今度はスライムを倒しても宝石が減らない。
   元の式に戻して保存し、Space で同じ道を歩き直すと差が分かる。

[![Live 2 の画面。スライムを倒した後にも宝石が一つ残っている](live_rules.png)](lantern_isles/rules.yu)

保存しても主人公の位置、宝石、開けた宝箱、編集中の地図や取り消し履歴はそのまま残る。
変更が効くのは次にその関数を呼ぶときからである。`-- edit my_island.map --watch` で
始めてもよい。E で試遊に切り替えると、いつもどおり初期位置から歩ける。

`Checking` は検査中、`Error` は読み込みまたは実行の失敗を示す。数字は今使っている版で、
0 は起動時の定義を指す。たとえば `Error 2` なら第 2 版で遊び続けられる。
端末で原因を読み、直して保存すると検査が再開する。起動時には通常どおり
`rules.yu` がコンパイルできる必要がある。

監視するのは `rules.yu` と、ゲームからの問い合わせを受け取る
[`live.yu`](lantern_isles/live.yu) の二つである。絵やゲーム本体の変更は次の起動で反映する。

### スライムの次の一手を調べる

[![宝箱を開けて一時停止。右を向いているスライムの右隣には灯りがあり、次の移動先を示す矢印は左を向く](island_inspector.png)](lantern_isles/inspector.yu)

[見本の島](slime_trail.map)で右へ一歩進み、赤いスライムをクリックする。
歩いている途中でも、その場で画面が止まる。先に P で一時停止してから選んでもよい。

スライムは右向きだが、右隣の灯りには進めない。そこで二歩目の巡回では左へ引き返す。
金色の枠が現在地の `9, 6`、緑の矢印が移動先の `8, 6` を示す。`meet_enemy 1` の欄に
`0 gems` とあるので、宝石を一つ持ってぶつかると残りはゼロになる。

- 別のスライムや宝箱をクリックすると表示が切り替わる。何もないマスを押すとパネルが閉じる。
- 宝箱には開封状態と開封後の宝石数が出る。調べるだけなら宝箱は開かず、音も鳴らない。
- P または右下の **Resume** で続きを遊ぶ。停止中は矢印キーと Space を押しても進行やリセットは起きない。

[`--watch` で起動](#遊びながらルールを書き換える)していれば、停止したまま
`rules.yu` の `meet_enemy` を変更できる。`just(gems-1)` を `just gems` にすると、
同じスライムの欄が `1 gem` に変わる。P で再開し、もう一歩右へ進んで結果を確かめる。

自分のゲームでは、表示したい値を文字列にして `inspection` に並べる。
次の例は、選んだマスの座標と宝石数を左上に表示する。

```yulang
use std::game::*

my report x y gems = inspection {title:"Player",fields:[
    ("Tile","%{x}, %{y}"),
    ("Gems","%{gems}")
]}
game 320 180: \f ->
    background f: ink 61 81 121
    draw_inspector(pt 16 16,240,report 7 6 1)
```

`draw_inspector` の引数は左上の座標、幅、表示内容である。`inspector_height` に同じ
`inspection` を渡すと、項目数に応じた高さを取得できる。更新を止める条件と、
どの値をいつ読み取るかはゲーム側で決める。

### 値を変えて続きを遊ぶ

[![宝箱を開封済みにし、宝石を二つに変更した画面。右下の Revert edits で両方を元に戻せる](island_edits.png)](lantern_isles/inspector.yu)

試遊中にスライムか宝箱をクリックし、パネルの下のボタンを押す。変更はすぐに盤面と
予測に反映される。`--watch` を付けずに起動した場合も使える。

| 操作 | 変わる値 |
| --- | --- |
| **Face left** / **Face right** | 選んだスライムの向き。道がふさがっていれば、実際の移動方向は向きと異なることがある。 |
| **Open** / **Close** | 宝箱の開閉状態。開けるだけでは報酬も音も発生しない。閉じてから踏めば、また宝石を受け取れる。 |
| **−1 gem** / **+1 gem** | 主人公の所持数。ゼロのときは減らせない。 |
| Z または **Revert edits** | 今回の停止中に変えた値を、別のマスの分も含めてまとめて元に戻す。 |
| P または **Resume** / **Branch** | 現在の値で再開する。次に停止して Z を押しても、前の停止中の変更は残る。 |

[見本の島](slime_trail.map)を開き、主人公の右隣の宝箱を選ぶ。**Open** を押し、
**+1 gem** を二度押して再開する。右へ一歩進んでも開封済みなので宝石は二つのまま。
もう一歩進むと、標準のルールではスライムを倒して一つ残る。

変更は試遊中だけ有効で、Space でのやり直しや E でのモード切り替えで初期状態に戻る。
マップの保存内容と編集履歴には影響しない。停止中に `rules.yu` を保存した場合、
Z で元に戻るのは試遊中の値だけで、ルールは新しい版のまま使える。

自分のゲームでも `inspector_control` に左上の座標、幅、表示名、押したときの値を渡して
ボタンを作れる。高さは `inspector_button_height` で、最後の引数が `nil` なら無効になる。
次の例では値として増減量を渡す。[島の作例](lantern_isles/inspector.yu)では列挙型を使っている。

```yulang
use std::game::*

my $gems = 0
game 320 180: \f ->
    my change = if $gems > 0: just(-1) else: nil
    my buttons = [
        inspector_control(pt 30 105,120,"-1 gem",change),
        inspector_control(pt 170 105,120,"+1 gem",just 1)
    ]
    background f: ink 29 38 69
    for button in buttons:
        case f.click:
            just p ->
                case inspector_action_at button p:
                    just delta -> &gems += delta
                    nil -> ()
            nil -> ()
        draw_inspector_button button f.mouse
    text_at(size=20,ink=ink(255,242,208),pt 160 60,"GEMS   %{$gems}")
```

### 戦闘の前まで巻き戻す

[![戦闘の一歩前に戻り、ルールを変更した画面。上に −0.16 s、下に 2 / 3 と Branch が見える](island_rewind.png)](lantern_isles/trail.yu)

[見本の島](slime_trail.map)で、スライムを倒した後に戦い方を変えてみよう。

```sh
target/debug/yulang run examples/window/lantern_isles.yu -- play examples/window/slime_trail.map --watch
```

1. 右へ二歩進み、スライムを倒して宝石がゼロになったら R を押す。宝箱を開けた直後に戻り、
   宝石が一つ、右手にスライムが一匹残っている。
2. スライムをクリックする。[ルール](lantern_isles/rules.yu)の `meet_enemy` で
   `just(gems-1)` を `just gems` に変えて保存する。`Live 2` で戦闘後の予測が `1 gem` に変わる。
3. F を押すと、以前の戦闘結果をそのまま見られる。宝石はゼロのままで、音も鳴らない。
4. R で一歩戻り、P で再開してもう一度右へ進む。今度は新しいルールで戦い、宝石が一つ残る。

| 操作 | 動き |
| --- | --- |
| R または **Back** | 一つ前の記録へ移る。プレイ中に R を押すとその場で停止して戻る。 |
| F または **Next** | 停止中に一つ先の記録へ進む。 |
| 下の目盛りをクリック | 最も近い記録へ移る。左端が最古、右端が最新で、金色の丸が現在の位置。 |
| P または **Branch** | この地点から遊び直す。ここより先の記録はなくなる。最新の地点では **Resume** になる。 |

記録は現在を含めて最大 33 件。各マスに着いたとき、歩きかけで止めたとき、
インスペクタの変更を確定したときに残る。立ち止まっている間は増えない。
上の `-0.16 s` は最新の地点から歩行時間で一歩分戻ったことを示す。連続して歩けば
32 歩、歩行時間で 5.12 秒分をさかのぼれる。

巻き戻しは `--watch` なしでも使える。[値を編集](#値を変えて続きを遊ぶ)したときは
Z で取り消すと元の履歴を行き来できる。P で確定すれば、その後に R で変更前まで戻れる。
Space でのやり直しや E での切り替えで、試遊の履歴は新しくなる。保存した地図やマップエディタの
取り消し履歴、読み込み済みのルールは巻き戻さない。

自分のゲームでは、分岐前の履歴を変数に残しておくこともできる。次の例では古い道の
宝石数 `0` と、分岐して歩いた道の宝石数 `1` を順に出力する。

```yulang
use std::game::*

my start = timeline 33 0
my chest = remember start 1
my old = remember chest 0
my before = seek_snapshot old 1
my fork = branch_here before
my new_walk = remember fork 1
say: replay_step(before).current
say new_walk.current
```

## 軌道を比べる、点を結ぶ

[![CHIMES で左から落とす紫の実線と、右から落とす水色の破線を比較する](chimes.png)](chimes.yu)

[CHIMES](chimes.yu) では、なるべく少ない投数で五つのピンを光らせる。
最初の一球は自動で落ち、盤面をクリックするとその列の上から新しい球が落ちる。
マウスを動かすと、次の一球の軌道が水色の破線で 1.2 秒先まで伸びる。
白い小さな輪は、音が鳴る区間の終わりに球がいる位置を示す。

二つの列を比べるには、候補の一つを選んで、その列のまま金色の線より下の帯をクリックする。
その予測が紫の実線で残る。別の列にマウスを動かし、水色の破線と比べてから、
投げたい列の盤面をクリックする。帯をもう一度クリックすれば、投げずに固定を解除できる。
予測や固定だけでは投数も得点も変わらず、予測の音も鳴らない。落下中の球はその間も動く。

金色のピンに当たると音が鳴って緑に変わる。一球で複数のピンに当てるには、少し中心を外して狙う。
`THIS DROP` はその一球で初めて光らせた本数、`DROPS` は投数、`PINS` は光った本数の合計を示す。
五つすべてを光らせた後のクリックが次のゲームの一投目になる。
左のピンは左から、右のピンは右から聞こえる。勢いの弱い衝突ほど音も小さくなる。

[![PAPER BEAT で三つの点を押すと線が緑に変わり、四つ目が金色に光る](paperbeat.png)](paperbeat.yu)

[八つの点を結ぶゲーム](paperbeat.yu)では、金色の点を左から順にクリックする。
一つ目で計時が始まり、八つ目で止まる。途中で外すたびに 1 秒加算する。
ゴール後にもう一度クリックすると最初に戻る。Esc または窓の閉じるボタンで終了する。
[動画の PAPER BEAT](../yumark_movie/README.md) から着想を得た、音を使わない作例である。

## 起動する

リポジトリのルートで実行する。デスクトップ版の CLI は `window` 機能に GPUI と構文処理を含む。

```sh
cargo build --locked -p yu-core --features window --bin yulang
target/debug/yulang examples/window/tap.yu
target/debug/yulang examples/window/night_post.yu
target/debug/yulang examples/window/starfield.yu
target/debug/yulang examples/window/lantern_isles.yu
target/debug/yulang examples/window/chimes.yu
target/debug/yulang examples/window/paperbeat.yu
```

Linux では X11 または Wayland の画面、描画用ドライバーと開発用ライブラリが必要になる。
Ubuntu での依存には pkg-config、libfontconfig1-dev、libxcb1-dev、libxkbcommon-dev、
libxkbcommon-x11-dev、libasound2-dev がある。初回のビルドでは GPUI とその依存もコンパイルする。
音声出力を開けないときは警告を一度出し、無音で続ける。
`syntax` だけの CLI でも物理計算、型検査と後述の分岐例を実行できる。

## 球を一歩進める

```yulang
use std::physics::*
use std::mark::drawing::*

my room = arena(pt 0 0, pt 640 360, pt 0 1000, 0.8)
my disks = [ball(pt 120 345,10,pt 0 500), peg(pt 320 180,25)]
my step = advance room 0.01 disks
say step.bodies[0].velocity.y
for hit in step.impacts:
    say hit.speed
```

重力により下向きの速さが 500 から 510 に増し、床で反発する。出力は `-408.0` と `510.0` になる。
続きを計算するには `step.bodies` を次の `advance` に渡す。窓や時計、音声出力への依存はない。

- `arena` に左上と右下、加速度、反発係数（0～1）を渡す。距離は絵の座標、時間は秒で測る。
- `ball` は中心、半径、速度を受け取る。球はすべて同じ質量とする。`peg` は中心と半径を受け取り、動かない。
- 衝突には元のリストの添字 `a` と `b`、接点 `position`、接近速度の法線成分 `speed` がある。
  壁のとき `b` は `-1` になる。静止した接触や離れる途中の重なりは通知しない。
- `advance_steps room 0.01 3 disks` は 0.01 秒の更新を 3 回行い、最後の状態と
  途中で起きたすべての衝突を順に返す。回数が 0 なら状態はそのままで、衝突の列は空になる。
- 各ステップの終点で重なりを調べるため、速い球はすり抜けることがある。
  CHIMES は経過時間を 10 ミリ秒ずつに分け、端数を次のフレームに繰り越す。
  長時間の停止後には一度に最大 50 ミリ秒分を進める。

## 窓で音を鳴らす

```yulang
use std::window::*

window 320 200:
    tone(gain=25,pan=-60,440,180)
    click()
```

`tone(440,180)` は 440 Hz の減衰音を 180 ミリ秒鳴らす。周波数は 16～16000 Hz、
長さは 1～10000 ミリ秒。`gain` は 0～100、`pan` は左端 −100、中央 0、右端 100 とする。
再生の終了は待たない。最大 16 音が重なり、窓を閉じると途中の音も止まる。
上の例で `click()` があるのは音が鳴る間も窓を開いておくためである。

録音した効果音を使う場合は、例えば `base64 tap.wav > tap.wav.b64` でテキストに変換しておく。
16 ビット整数 PCM の WAV、モノラルまたはステレオ、8～96 kHz、最大 10 秒、
Base64 にした後で改行も含めて 3 MiB までを扱う。

```yulang
use std::window::*

my data = std::io::file::read_text:
    std::text::path::of_bytes: std::text::str::to_bytes "tap.wav.b64"
window 320 200:
    play_wav(gain=80,pan=30,data)
    click()
```

`tone` と `play_wav` はそれぞれ `speaker::strike` と `speaker::sample` を要求する。
通常の `catch` で音の要求を記録すれば、実機で鳴らさずに順序や値を調べられる。
物理計算と再生の関係は[設計メモ](../../notes/design/2026-12-26-window-physics.md)を参照。

## クリックを待つ

[follow.yu](follow.yu) を実行すると、最初に中央に丸が現れる。左ボタンを押すと丸がその場所に移る。

```yulang
use std::window::*
use std::mark::drawing::*

my sun = ink 255 207 67

my follow p =
    present: drawing 640 360:
        fill sun: circle p 12
    follow: click()

window 640 360:
    follow: pt 320 180
```

`window` の二つの整数は初期の幅と高さで、各 1～8192 を指定できる。
本文が終わると窓が閉じる。一枚の絵を表示し続けるには、描いた後で `click()` などの入力を待つ。
同時に開ける窓は一つである。

| 呼び出し | 動作 |
| --- | --- |
| `present pic` | `drawing` が返した絵を、次に表示する一枚として渡す。描画の完了は待たない。 |
| `present_overlay base overlay opacity` | 同じ寸法の絵を二枚重ねて一度に渡す。上の絵の線、塗り、文字、スプライトそれぞれの不透明度を 0（透明）から 1（不透明）で指定する。 |
| `click()` | 左ボタンの押下を一件取り出す。なければ待つ。 |
| `poll_click()` | 待たずに一件を `just p` で返す。なければ `nil` を返す。 |
| `hover()` | クリックを消費せず、現在のマウス位置を `just p` で返す。最初の移動や押下の前、余白や窓の外では `nil` を返す。 |
| `next_frame()` | 次のフレームを待ち、窓を開いてからの経過ミリ秒を整数で返す。 |

作図の原点は左上で、右と下が正方向である。大きさの比率を保って絵全体を中央に置く。
押した位置は絵の座標に戻して整数に切り下げる。余白を押しても入力にならない。
未読の押下は先着 256 件まで保持し、空きができるまで後続を受け付けない。
窓のサイズ変更や再描画で入力を消費することはない。

GPUI にはパスの線、塗り、破線、三次ベジェ曲線、一行の文字と PNG スプライトを渡せる。
文字は画面の書体で描く。PNG スプライトを含む絵は読み込んだ実行内の窓だけで使える。
紙面用の QR コード、段落の組版、動画の音声出力はこの窓では扱わない。

## 窓を開かず、左右両方を試す

[replay.yu](replay.yu) は `click()` が送る `pointer::read` の継続を、
左と右の二か所で再開する。表示は `[left, right]` となる。

```sh
target/debug/yulang examples/window/replay.yu
```

## 同じ盤面から投げ分ける

[futures.yu](futures.yu) では、球が天井に当たってから一度だけ `click()` を呼ぶ。
`try_shots` がその先を左、右、もう一度左の順に再開する。
窓や音声出力がなくても実行できる。

```sh
target/debug/yulang examples/window/futures.yu
```

```text
pin 1   x 35.0   Hz [200.0, 440.0]
pin 2   x 65.0   Hz [200.0, 660.0]
pin 1   x 35.0   Hz [200.0, 440.0]
```

どの投球にも天井の音が一つある。左のピンに当たると 440 Hz、右なら 660 Hz の音が続く。
三投目は一投目と同じ位置に戻り、二投目の音は残らない。

```yulang
my futures = try_shots: record_sounds: simulate room 0.125 start: shot()
```

- `simulate room dt start` の中では、`body_at i` で現在の球やピンを読み、`set_body i disk` で
  その一つを置き換える。`step_world n` は `advance_steps` と同じ計算で盤面を更新し、
  今回の `n` 歩で起きた衝突を順に返す。`simulate` の結果は本体の戻り値になる。
- `record_sounds` は本体の戻り値と音の要求列の組を返す。各要求に `gain` と `pan` があり、
  `is_wav` が真なら `data`、偽なら `hz` と `ms` を読む。WAV の復号や再生は行わない。
- これらを `try_shots` の内側に置くと、クリック時点の盤面と音の記録が一緒に継続に入る。
  すでに窓に送った絵や、スピーカーから出た音を巻き戻す機能はない。

[テスト](../../crates/yu-core/tests/script_window_host.rs) ではホストの応答を用意し、
同じゲームでの打ち損じ、完走、再開と、入力待ちのまま閉じる場合を検査する。
[設計メモ](../../notes/design/2026-12-26-window.md) に実行環境と核の分担を記す。
