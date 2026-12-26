# Yulang の絵をクリックする

[![PAPER BEAT で三つの点を押すと線が緑に変わり、四つ目が金色に光る](paperbeat.png)](paperbeat.yu)

[八つの点を結ぶゲーム](paperbeat.yu)では、金色の点を左から順にクリックする。
一つ目で計時が始まり、八つ目で止まる。途中で外すたびに 1 秒加算する。
ゴール後にもう一度クリックすると最初に戻る。Esc または窓の閉じるボタンで終了する。
[動画の PAPER BEAT](../yumark_movie/README.md) から着想を得た、音を使わない作例である。

## 起動する

リポジトリのルートで実行する。デスクトップ版の CLI は `window` 機能に GPUI と構文処理を含む。

```sh
cargo build --locked -p yu-core --features window --bin yulang
target/debug/yulang examples/window/paperbeat.yu
```

Linux では X11 または Wayland の画面、描画用ドライバーと開発用ライブラリが必要になる。
Ubuntu での依存には pkg-config、libfontconfig1-dev、libxcb1-dev、libxkbcommon-dev、
libxkbcommon-x11-dev がある。初回のビルドでは GPUI とその依存もコンパイルする。
`syntax` だけの CLI でも型検査と後述の分岐例を実行できる。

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
| `click()` | 左ボタンの押下を一件取り出す。なければ待つ。 |
| `poll_click()` | 待たずに一件を `just p` で返す。なければ `nil` を返す。 |
| `next_frame()` | 次のフレームを待ち、窓を開いてからの経過ミリ秒を整数で返す。 |

作図の原点は左上で、右と下が正方向である。大きさの比率を保って絵全体を中央に置く。
押した位置は絵の座標に戻して整数に切り下げる。余白を押しても入力にならない。
未読の押下は先着 256 件まで保持し、空きができるまで後続を受け付けない。
窓のサイズ変更や再描画で入力を消費することはない。

GPUI にはパスの線、塗り、破線、三次ベジェ曲線と一行の文字を渡せる。文字は画面の書体で描く。
紙面用の QR コード、段落の組版、動画の音声出力はこの窓では扱わない。

## 窓を開かず、左右両方を試す

[replay.yu](replay.yu) は `click()` が送る `pointer::read` の継続を、
左と右の二か所で再開する。表示は `[left, right]` となる。

```sh
target/debug/yulang examples/window/replay.yu
```

[テスト](../../crates/yu-core/tests/script_window_host.rs) ではホストの応答を用意し、
同じゲームでの打ち損じ、完走、再開と、入力待ちのまま閉じる場合を検査する。
[設計メモ](../../notes/design/2026-12-26-window.md) に実行環境と核の分担を記す。
