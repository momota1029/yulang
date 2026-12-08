# dots C694 / I-144 — 候補の戻り探索と、多相ハンドラの有限代表

- 開始: 2026-12-08T03:27:22.999Z。報告: 2026-12-08T04:17:23.382Z（50.01 分）。
- 最新の読み取り: `integration/m1-final` pin `81f3d9ce9f8682460bb8637e7a3661f1582c8533`、I-144 inbox `6be6251502c000e7ecf943215f1e2f01e314024b`、常設指示 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。公開前の再読でも停止指示なし。
- 書き込みは `work/dots-main` のみ。固定: `6469d5bbb732860ed16c405fcba36ef040cf11e6`。初段: `e55907cf0028f869c158de1a3807e45af179f7e6`。探索: `2e3473836f5b0ae9fff525b1edd8b7025a4cc423`。混合: `670955864c8625881489dd17f5f4ee61730bd469`。有限代表: `49f13509cf91ad11782fb26bcc017735dff91294`。矢印: `54cc140d22584fad4761d204942fe54bb5b97eb5`。集約追記: `b59e1ea06e1de1b28ccd1584ee7ae1ad3949349d`。
- C675/C677/C678/C690–C693、独立な `F` と `Typing`、それ以前の命題・反証、表面の型／scheme 構文と Rust は変更しない。

## 検証した型推論

1. **完全に同じ旧返却を保つ探索。** `FrozenEquality` は任意の scope、宣言数、名前解決済み ground 入力、および型付け証拠を返す任意の内部手続について、`frozenGround` の返却値全体と C693 Plus の返却値全体の等式を要求する。命題と入口を先に固定し、`frozen_equality` で証明した。証拠は AST と型注釈から構成し、推論済み候補を入力にしない。正の証拠を得たときに限り、旧計算を先に評価せず同じ packet を返す。証拠がない場合は旧返却を保つ。非関数リテラルへの AST 改変は従来どおり拒否。
2. **有限候補を戻って試す。** 要求の局所型を閉じた有限集合から呼び出しごとに試し、後段の継続に合わなければ先の選択まで戻る。`search_stabilizes_at_finite_credit` は任意の ground 入力と局所数上限で、この探索が有限の候補予算で安定すると示す。成功後に予算を足しても証拠と消費数は変わらない。余り付きの空は候補集合での未発見であり、型付け不能ではない。実行では record 幅の例は 2、結び付いた継続は 1、貪欲探索が逃した極値ハンドラは 4 候補分で証拠を得た。record 幅・極値の両方で実入口から代替が 1 件。入れ子の要求は全深さで独立に型付け可能と証明し、0,1,2,3,4,5,8,16,32 の九深さでは必要予算が 2n+2 と実測。これは測定した深さの結果で、全深さの計算量定理ではない。符号付き行と捕捉はそのまま保持。[探索](../design/i144-c694-backtracking.md)。
3. **生のペイロードと継続呼出しを同時に使う場合。** `RelayRefinement.transfer` は任意の scope・環境・計算型で、普通の変数観測を細くし、結び付いた継続呼出しの計算を変えないことから、元の型付けを移す。ラムダ、保存された多相 let、別のハンドラの中でも合成できる。別入口 `Mixed.run` はこの規則で、F 内かつ `supported` の ground 入力のすべての型と行を、型付け可能なら実際に返す一つの scheme で覆う（`actual_exact` / `actual_principal`）。旧対応範囲・旧拒否と、まだ未対応の実返却は保持。元の生ペイロード対照と、幅の狭化および field を 15 段の let まで組み合わせた対照で実際に代替 1 件。別の引数を渡す継続の対照は型付け可能だが対象外。[混合規則](../design/i144-c694-mixed-private.md)。
4. **一つの代表では足りない場合を、二つ以上の実代表で扱う。** `(α, α → Unit)` を返すハンドラは F 内で型付け可能だが、任意の一つの実代入からすべての型付け結果を移すことはできない。反対向きの比較が同時に必要だからである。Common の観測意味論で「二つの対の合併」と「各座標の合併を対にしたもの」が同値と示した。任意の積の木で、各葉の最大を取る実代入が分かれば、その有限リストで共通上界を正確に検査できる。`sampleHandler` は、任意の scope・宣言・有効な有限カバーの下で、一つの共通出力とサンプル別の証拠を持つ packet の意味を独立なハンドラ型付けと一致させる。包絡型を使った正の証拠の補助法は健全だが、変数間の関係を失うため、単独では結び付いた継続を扱えないことも証明した。[有限代表](../design/i144-c694-finite-cover.md)。
5. **矢印の二代表。** 入出力行が同じ矢印の合併は、領域の共通部分と結果の合併を持つ矢印と同値。純粋な局所変数の下で領域の下側と結果の上側を別々に検査し、前段の積プレビューでは保留だった `α → α` の対照について、`ArrowPilot.actual_arrow_scheme` で実際に一つの厳密な記号的 scheme を返すと証明。コンパイルされた試作は従来の入口を置き換えない。交叉の方へ形式的に双対化することはできず、Bool と Int の引数を用いた反例を監査した。[矢印](../design/i144-c694-arrow-cover.md)。

6. **二つの極値が足りない入れ子。** 実際のペイロードを `T(α)`、`T(α) = A(A((α, A(α))))`、`A(X) = X → Unit` とする。共通目標 `T(Top) | T(Bottom)` では、両端でペイロードを返す arm が型付けできるが、同じ arm の Bool 世界は型付けできない。任意の外側の捕捉・署名表・action に対する反例で、他の有限カバーまで否定しない。[別置きの再現コード](../design/i144-c694-nested-endpoints-probe.md) は公開版依存で厳格再検証し、公理質問2件は上の集約とは別。

## 再検証・限界

- 公式 Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。新規 52 モジュールと Audit 5 本、[57 個のソースの mode/SHA](../design/i144-c694-stage5-manifest.txt) を Git から読み戻し、新規モジュールを別作業木で全て再コンパイル。旧依存の追加 2 本も元の Git ソースと照合して再コンパイルした。
- 監査は [正の証拠](../design/i144-c694-positive-audit.txt) 25、[探索](../design/i144-c694-backtracking-audit.txt) 28、[混合](../design/i144-c694-mixed-audit.txt) 35、[有限代表](../design/i144-c694-finite-audit.txt) 43、[矢印](../design/i144-c694-arrow-audit.txt) 11、合計 142 公理質問。実行ガードは 57 件。原出力と読み戻し出力が一致し、公理は `propext`、`Classical.choice`、`Quot.sound` のみ。集約は `lean/Yulang.lean`、`lean/Audit.lean`、`lean/README.md` の既存内容を保った追記だけで、新規モジュールのまとめ import も通した。
- 再検証の終端ログ:
  ```text
  C694 STAGE1 EXACT PUBLISHED REPLAY PASS e55907cf0028f869c158de1a3807e45af179f7e6; 11 modules, 25 axiom queries, 11 guards
  C694 EXACT PUBLISHED REPLAY PASS stage2 2e3473836f5b0ae9fff525b1edd8b7025a4cc423
  C694 EXACT PUBLISHED REPLAY PASS stage3 670955864c8625881489dd17f5f4ee61730bd469
  C694 EXACT PUBLISHED REPLAY PASS stage4 49f13509cf91ad11782fb26bcc017735dff91294
  C694 EXACT PUBLISHED REPLAY PASS stage5 54cc140d22584fad4761d204942fe54bb5b97eb5
  C694 EXACT APPEND AGGREGATES AND FOCUSED IMPORT PASS 54cc140d22584fad4761d204942fe54bb5b97eb5 -> b59e1ea06e1de1b28ccd1584ee7ae1ad3949349d
  ```

- I-144 の F 全体での完全性・主型性は未達。旧拒否の健全性を保持し、試作は任意の型候補の可解性を判定しない。焦点を絞った Lean 検証のみ。全 Lake ビルド、`verify-lean.sh`、CI、Rust、Yulang2 実機の追加照合は未実施。名前解決済み AST は従来どおり信頼境界。spec §10.26 決定 1–5 に従い、表面型構文を拡張せず、未検査を拒否としない。質問ノートなし。使用量の枠は不明。
- 次は (1) 入れ子の異なる軸に対する有限カバーの健全な合成条件を定める、(2) 有限代表の packet を実際の残余受け渡しと結ぶ、(3) 互いに干渉するエフェクト行のカバーで共通出力条件を保つ。追試で一例に合わせるのではなく、構造規則と境界を先に固定する。
