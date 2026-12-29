# 三本のリボンが収まるまでカメラを引く

[リボンを作る原稿](ribbon3.yu)を[撮影用の原稿](studio.yu)から呼び、曲がりの異なる三本を 55 mm 間隔で並べる。
右前の少し高い位置から見下ろすと、手前の点ほど大きく写る。
そこで左右の幅と高さを各頂点の奥行きで割り、すべての頂点が画面の内側に来る位置までカメラを下げる。
レンズは 64 mm のまま、36 × 24 mm の撮像面の各辺に少なくとも 2 mm の余白を残す。

## Blender で照合する

[三通りの OBJ を作る](curves.md#三通りを比べる)コマンドに続けて実行する。
撮影台を組むだけなら PDF と書体は不要。Blender 4.5.3 で確認した。

```sh
"$yuami" test "$src/camera_tests.yu"
"$yuami" "$src/studio.yu" > "$out/studio.json"
blender --factory-startup --disable-autoexec -b -t 1 --python-exit-code 1 \
  -P "$src/studio.py" -- "$out/studio.json" "$out/loose.obj" "$out/eased.obj" \
  "$out/taut.obj" "$out/studio.blend"
blender --factory-startup --disable-autoexec -b "$out/studio.blend" -t 1 \
  -o "$out/shot-####" -F PNG -f 1
```

[読み込み側](studio.py)で三つの OBJ を配置し、各リボンの根元の面から中心を求める。
Blender のカメラで撮像面上の位置と奥行きを測り、原稿との差が 0.001 mm 以内に収まることを調べる。
次に全 1,116 頂点を投影し、四辺の余白のうち最小のものと指定の 2 mm を照合する。
同じ場所に `.blend` があれば保存を止める。再生成時は出力先を変える。

## 原稿の読み方

```yu
use std::mark::layout3::*

my shot() =
    my start = lens3 "shot" (xyz 0 (-100) 0) (xyz 0 0 0) world3.up 50
    my p = xyz 48 0 16
    my c = retreat3 "border" start 32 20 [p]
    my hit = project_lens3 "pin" c p
    [c.frame.position.y,hit.mark.u,hit.mark.v,hit.depth]

case (layout_error::wrap: shot()):
    ok row -> say row
    err e -> say e.show
```

結果は `[-150.0, 16.0, -5.333…, 150.0]`。横に 48 mm 離れた点を撮像面上の 16 mm に収めるため、
カメラの Y 座標を −100 mm から −150 mm に動かす。

- [カメラと照明の向き](../../lib/std/mark/layout3/camera.yu)は `aim3 name eye target up` で作る。
  位置は `eye`、局所 +Y は `target` に向かう光軸、+X は画面右、+Z は画面上。
  上の目安 `up` が光軸と平行だと `parallel` になる。Blender のカメラと面光源には、右、上、光軸の逆向きを列とする回転を渡す。
- `lens3 name eye target up focal` はこの枠と焦点距離を持つ `camera3` を作る。
  `project_lens3 name camera point` の結果は `image3`。撮像面の中央から右と下に測った `mark.u` と `mark.v` に加え、光軸方向の距離 `depth` を mm で返す。
  `lift_lens3 name camera image` はその奥行きを使って立体の点に戻す。
- `retreat3 name camera width height points` は幅と高さの範囲に、指定されたすべての点が収まる最小の後退量を求める。
  一点の局所座標を (x, y, z) とすると、必要な奥行きは `2 × focal × |x| / width` と
  `2 × focal × |z| / height` の大きい方。そこから y を引いた値と 0 の最大値を全点について求める。
  最初から収まっていれば動かない。空の点列は `empty_group`、焦点距離や撮像面の寸法が正でなければ `bad_size` になる。

カメラの位置を通る撮像面に平行な平面上の点と、それより後ろの点は `bad_position` になる。
[平行投影の下絵](views.md)と透視投影のカメラでは、遠くの点の扱いが違う。
ここでは歪みのない一点からの投影を使う。隠面、光源の強さ、反射や被写界深度は描画側で扱う。

## 目の位置を決めてから髪を収める

人物を右に寄せ、視線の先に余白を取る例。目の位置を決めた後で髪型が変わっても、同じ場所に目を置いたまま画角に毛先を収めたい。
撮像面の座標で右に 5 mm、上に 2 mm の点を指定し、そこを通る光線に沿ってカメラを引く。

```yu
use std::mark::layout3::*

my portrait() =
    my eye = xyz 10 0 4
    my tip = xyz 38 0 0
    my start = lens3 "face" (xyz 0 (-70) 0) (xyz 0 0 0) world3.up 50
    my at = image3 {mark:mark2 {u:5,v:(-2)},depth:100}
    my c = pin_lens3 "eye" start eye at
    my end = retreat_pinned3 "hair" c 24 16 eye [tip]
    my pin = project_lens3 "eye" end eye
    my edge = project_lens3 "tip" end tip
    [pin.mark.u,pin.mark.v,pin.depth,edge.mark.u]

case (layout_error::wrap: portrait()):
    ok row -> say row
    err e -> say e.show
```

小数第１位に丸めると `[5.0, -2.0, 200.0, 12.0]`。目の奥行きは 100 mm から 200 mm に変わり、目の撮像面上の位置は (5, −2) のまま。毛先は右端の 12 mm に来る。

- `pin_lens3 name camera point image` はレンズと向きを保ったままカメラを平行移動し、立体の点を指定の撮像面座標と奥行きに合わせる。奥行きは正の値を指定する。
- `retreat_pinned3 name camera width height subject points` は `subject` を留め、`points` の全点が入る最小の距離だけカメラを引く。引く前の `subject` の投影が枠の辺上か外側にあると `bad_position` になる。光軸上の点を留めると `retreat3` と同じ移動になる。

ある点の奥行きを y、投影の横座標を a、留める横座標を u とする。奥行きが d だけ増えると、横座標は
`(a × y + u × d) / (y + d)` になる。右端が h なら、右にはみ出した点が入るために必要な d は
`(a − h) × y / (h − u)`。同様に左、上、下の制約を求めて最大値を取る。
この式では、留めた点に近い側の余白が狭いほど後退量が大きくなる。ピントの距離には最後に得た `pin.depth` を使える。
