# 型推論と実行の保証

[設計 §6](../notes/design/2026-12-15-unified-inference.md#6-健全性の目標と照合) を
[Certified.verified](Yulang/Certified.lean) の一つの `Contract` にまとめた。
対象は**名前と変数位置を解決した核**。最初にこのファイルの `Contract` を読み、
安全性だけを追う場合は [Certified.sound](Yulang/Assured.lean) へ進む。
各定理が対象とするデータと、Rust までつながる範囲を以下に記す。

## 1　任意の実行に何が言えるか

次が `sound` の主張である。宣言 `Δ`、外部の型環境 `Γ`、プログラム `e`、推論結果 `I`、
代入 `σ`、結果の型と符号付き行の対 `c`、実行時環境 `env`、観測の深さ `n` はすべて任意。
共有する推論の前後の仕事 `left`、`right` と分割点 `cut` にも制限を置かない。

```lean
ValidDecls Δ.dictionaries →
infer Δ Γ e left right cut = some I →
Instance Δ σ I.scheme c →
EnvRel Δ Γ σ env →
SafePrefix I.code.runtime (Δ.protocol.eval σ.outer) n (run Δ I.code σ env) c.1 c.2
```

* [宣言と環境](Yulang/AssuredContext.lean) で辞書、操作の入出力、局所関数表、署名を区別する。
  `EnvRel` が要求するのは呼び出し元から受け取るものに限る。関数表の本体を検査する条件は
  スキームに入り、`lift_inputs` が具体化の証拠から局所関数の関係を導く。外部入力のない場合は `closed` を使う。
* [推論](Yulang/AssuredInference.lean) の成功で得るのは制約を含むスキームと実行コード。
  充足する具体化が存在することは別の問題である。`typing` は静的な入力の対応のもとで、
  各具体化が許されることと、関数本体を含む型判断が成立することの両方向を示す。
* [SafePrefix](Yulang/AssuredPrefix.lean) は深さ 0 でも起動できることを要求する。
  任意の長さだけ内部で進み、計算が続けばその先も検査する。異常な機械状態は不可。
  正常値は結果型を持つ。`abort` は文字列があり再開できない。
  外への要求は重みごと行に属し、引数と再開用の継続は宣言通りの型を持つ。

例えば同じ要求に二つの適合する答えを与えると、両方の続きに保証が及ぶ
（`resume_twice`）。答えを一つに決めたり、再帰の深さに定数を置いたりする必要はない。
すべての有限の観測が安全であっても、計算は停止しないことがある。

## 2　基準の計算から高速な計算へ

| 順 | 証明 | 等しいと示す対象 |
|---|---|---|
| 1 | [reference_iff](Yulang/AssuredInference.lean) と [reference_sound](Yulang/Assured.lean) | 基準推論で許す具体化と型判断。基準実行について安全性を導く |
| 2 | [equivalent と exact](Yulang/AssuredInference.lean) | 推論の失敗と全具体化の集合。前後に別の仕事を加えた共有実行でも一致する |
| 3 | [start_eq と observations](Yulang/AssuredCode.lean) | 起動失敗と、有限列の応答を与えた後に観測する結果。型が付く場合への限定もない |
| 4 | [implement と sound](Yulang/Assured.lean) | 基準の安全性を生成したコードへ移す |
| 5 | [interchangeable](Yulang/Certified.lean) | 上の契約を満たす任意の二実装で、失敗・具体化・応答の列が一致する |

速さは定理ごとに数える対象が異なる。以下の各章に操作回数の上界と検査方法を記した。
型推論器全体の漸近計算量や実時間の上限までは主張しない。

## 3　実装へたどる

| 読みたい箇所 | 出発点 | 確かめられる境界 |
|---|---|---|
| 入力からの制約と公開型 | [構造からの推論](STRUCTURAL_SOURCE.md) | 枝、スカラー値、仮引数、操作要求の断片。Rust の観測と再構成した型を比較 |
| 宣言の依存と一般化 | [強連結成分と選択](DEPENDENCIES.md) | 到達可能性の仕様、線形の走査、生成した Rust の通過記録 |
| 値の上界と一般化できない表示の制約 | [上界の判断](UPPER.md) | 合流前の入力を選ぶ条件、符号付き探索と配列への切り替え、二方向の伝播 |
| 辞書と関連型、数値の表現 | [選択と値の変換](DISPATCH.md) | 既定値や直積を通る弱い入力、連続した式の辞書と行、数値の丸め |
| 再帰する実行と浅い handler | [実行](EXECUTION.md) と [高階の操作](ARROWS.md) | 継続、符号の付いた境界、複数回の再開、番地による実行 |
| 命令の配置と実行の記録 | [命令配列の照合](INSTRUCTIONS.md) | 解決済みの式からの命令生成、通常の VM の全実行接頭辞、捕捉に要る履歴 |
| 積を渡す操作 | [積の変換](PRODUCTS.md) | 平坦な操作への変換、展開と共有、基準の意味 |

[Correspondence](Yulang/Correspondence.lean) は各証明の import をこの単位でまとめる。
[Rust との照合の CI](../.github/workflows/visibility.yml) は、
生成した関数とリポジトリの一致や、通常のコンパイラでの観測を検査する。
入力を改変した試験は、検査器が見逃し得る誤りを探すために行う。

**残る境界**は、全構文からこの核への変換、一般の辞書・関連型・行制約の解の構築、
任意の具体化を表現する Rust の全スキーム、ネイティブな値と全命令の意味、入出力を含む実際の VM の対応。
Lean の命令を Rust に出力した部分でも、出力器・Rust コンパイラ・外部ライブラリの正しさは依存先として残る。
特定の入力での一致と全入力の定理は検証記録でも分けた。

## 検査

`lean/` で `lake build --wfail` と `lake env lean --trust=0 Audit.lean` を実行する。
[Audit.lean](Audit.lean) では入口の定理の公理を表示し、依存する宣言を検査する。
個別の Rust の照合手順は各章と [辞書の検証記録](../notes/verification/2026-12-18-outputs/README.md)、
[上界と命令の検証記録](../notes/verification/2026-12-18-instructions/README.md)、
[共有した探索と通常の VM の検証記録](../notes/verification/2026-12-18-interface/README.md)、
[入力位置と命令生成の検証記録](../notes/verification/2026-12-18-positions/README.md) にある。
