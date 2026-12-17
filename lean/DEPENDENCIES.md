# 再帰グループと一般化の判定

例として `f → g → h` という呼び出しがあり、`g` の中に未解決の `x.next` があるとする。
`g` と `f` はこの選択を待つ。`h` の側から未解決箇所へ戻る道がなければ、`h` は先に一般化できる。
`next` の呼び先が `f` と判明しても、`h` の依存先は変わらない。

## 基準の判定

`Yulang.UnifiedInference.SccProjection` の [Path](Yulang/SccProjection.lean) は
長さ 0 の道を含む。`g` の各行は呼び出し元から呼び先への列である。
`p` は未解決箇所の呼び出し元の列で、同じ関数が何度現れてもよい。

```lean
def Ready (g : Graph) (pending : List Nat) (i : Nat) :=
  ∀ j ∈ pending, ¬ Path g i j
```

[Partition.guarantee](Yulang/RustPartition.lean) は、全ての辺の行き先と
未解決箇所の所有者が存在するとき、実行結果について次の三つを同時に与える。
[terminates](Yulang/RustPartition.lean) と `unique` により実行が存在し、結果と手数が一意になる。

- 二つの頂点の番号が同じことと、互いに到達できることは同値である。
- 呼び先の番号は呼び出し元の番号以下である。異なるグループなら呼び先が先に処理される。
- 頂点の属するグループのビットが真であることと、`Ready` が同値である。
  これは依存関係に関する許可であり、型制約の充足やメソッド候補の一意性は別に検査する。

## 速い計算とその証明

比較の基準は [Kosaraju.schedule](Yulang/SccKosaraju.lean)。
実装は次の四段階を順に行う。右端は [RunRustGraph.lean](RunRustGraph.lean) が出力する
[Rust 本体](../crates/yu-core/src/recursive/graph.rs) の関数である。

| 段階 | 同値性を示す不変条件 | Rust |
|---|---|---|
| [逆向きの辺](Yulang/RustTranspose.lean) | [書き込み位置](Yulang/ReverseFill.lean) は各頂点の専用区間を未書込みと書込み済みに分ける。[読み戻し](Yulang/ReverseTable.lean) は重複も含めて各行のリストと一致する | [transpose](../crates/yu-core/src/recursive/graph/transpose.rs) |
| [終了順](Yulang/RustFinish.lean) | [頂点と次の辺の位置](Yulang/FinishCursor.lean) が未探索の隣接先と復帰印を表す。[訪問ビット](Yulang/FinishStep.lean) は基準の集合と一致し、[全実行](Yulang/FinishRun.lean) が同じ順に終わる | [finish](../crates/yu-core/src/recursive/graph/finish.rs) |
| [成分の収集](Yulang/RustCollect.lean) | 積む時点で番号を割り当て、取り出す時点で列挙する。番号の表とメンバーの列は双方向に一致する。全頂点の番号が未訪問の印と異なる | [collect](../crates/yu-core/src/recursive/graph/collect.rs) |
| [保留の伝播](Yulang/RustPublication.lean) | [現在の成分](Yulang/PublicationSweep.lean) 内への辺は未解決箇所の印を読む。外への辺は既に確定した結果を読む。[この順番](Yulang/PublicationIndex.lean) は収集結果から導く | [publish](../crates/yu-core/src/recursive/graph/publish.rs) |

頂点数を V、辺の数を E、未解決箇所の数を P とする。
`Partition.work` はループ内で行・頂点・辺・保留箇所を訪ねる回数を数える。
短絡で省いた訪問も上限に数える。逆グラフは 3V + 2E、終了順は最大 2V + E、
成分収集は 3V + E、保留の伝播は最大 P + 2V + E であり、合計は **10V + 5E + P 以下**。
配列の確保と初期化、メソッドの候補探索、型制約の求解はこの回数の外にある。
訪問回数は経過時間とも異なる。

## 選択後に再利用できるもの

[MethodWave.changes](Yulang/MethodWaves.lean) は、同じグラフを見て選んだ呼び先を
未解決箇所の出現順に加える。選べなかった箇所だけが次の回に残る。
[stable_iff](Yulang/MethodStability.lean) は、到達先の呼び出し列が以後どの更新でも
変わらないための必要十分条件が `Ready` であることを示す。既に公開できる側へ辺が
追加されても、その側からたどる道と再帰の仲間は変わらない。**番号そのものは保存しない**。
`least_iff` は、到達する入力の事実が同じなら、経路を通じた最小解も同じと示す。
外部の弱い型変数の共有、辞書の選択、制約の生成自体をこの条件から導くことはできない。

[MethodWave.terminates](Yulang/MethodTermination.lean) の選択器は、各箇所で存在する
頂点を返すか保留する。選択に成功すると P が減り、[E + P は一定](Yulang/MethodBudget.lean)。
何も選べない場合は保留を残して終了する。分割回数は初期の P + 1 以下である。
全分割を通じた上限は (P + 1)(10V + 5(E + P))。一回の線形性と、
全メソッドが一度の走査で解決できることは別の主張である。

## コンパイラとの照合

`lean/` で `./check-graph.sh` を実行する。生成した Rust との文字列一致を検査し、
[実測](../crates/yu-core/src/recursive/graph/replay.rs) を
[Partition.Replay.check_iff](Yulang/PartitionReplay.lean) と
[MethodWave.Replay.preserved](Yulang/MethodReplay.lean) で検査する。
空グラフ、重複した辺、自己ループ、孤立点に加え、二回目の選択で再帰が生じる定義を含む。
依存先の誤り、古い保留リスト、各配列の改変は拒否する。

Lean 上で意味を定めたループと命令を Rust に書き出す部分、Rust コンパイラ、
入力がアドレス空間に収まること、メモリ確保、配列・反復子の実装を信頼する。
手書きの呼び出し側が実際に正しい辺を作るかは、観測した例と区別して扱う。
