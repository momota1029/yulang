# VM のジャンプとスカラー値の読み取り

## 変更の範囲

[ハンドラと継続](../../../spec/05-effects.md)の意味を保ちながら、実行中に毎回
調べていた情報の一部を、検査済み命令列の準備時に決める。実行イメージの保存形式、
公開の値、コンパイル時の型の選択や演算の意味は変更しない。
計測対象は [前の比較](../2026-12-28-effect-paths/README.md)と同じ格子路、花とグラフの 2 原稿。
操作の内訳、試作ごとの実行命令数と割り当て、経過時間を別々に調べる。
この段階では新たに 100 起動、計時合計 25 分を上限とした。

## 核での主張

- [FrameTop.lean](FrameTop.lean) は [EffectStackDeck](../../../lean/Fresh/EffectStackDeck.lean)
  の新しいフレームと復元済みの窓を扱う。復元済みの各窓が空でないという条件の下で、
  新しいフレームの末尾、なければ直近の窓の末尾を見るだけで、論理スタックの先頭が得られる。
  `current_view` は `propext` と `Quot.sound` に依存する。
- [BinaryRead.lean](BinaryRead.lean) は二つの読み取りに続けて決まった演算をする命令を扱う。
  レジスタ番号は書き込み先より前で、命令列の準備から実行まで読み取り元の種類と
  レジスタ番号は不変と仮定する。リテラルの値は変わってよい。
  `binary_exact` は、現在の値で元の二つの読み取りを行う場合と、記録した位置を使う場合の
  結果の一致を示す。演算が返す値は中断も含めて抽象化し、読み取りや演算を扱えないときは
  どちらも同じ元の評価に戻る。使用する公理は `propext`。
- [LiveTag.lean](LiveTag.lean) は [UnionReturnRun](../../../lean/Fresh/UnionReturnRun.lean)
  の値に対し、タグのない場合は 0、ある場合はバリアント番号に 1 を加えた数を記録する。
  所有者の番号には予約値を設けない。`Matches` を満たし、各宣言のバリアント数が機械語の
  上限以下なら、記録する数も上限以下になる。元の値に戻す `roundtrip` は公理なし、
  この上限の `bounded` と分岐の `dispatch_exact` は `propext` に依存する。

```bash
m=$(realpath notes/verification/2026-12-28-vm-operands)
(
    set -eu
    cd lean
    lake build --wfail Fresh.EffectStackDeck Fresh.UnionReturnRun
    for f in FrameTop BinaryRead LiveTag; do
        lake env lean --trust=0 -DwarningAsError=true "$m/$f.lean"
    done
)
```

各補題は記載した条件での主張である。窓の不変条件を維持する Rust のすべての更新、
命令の認識、値の変換とメモリ配置、実行経路全体と核の対応はテストと出力比較で調べる。
