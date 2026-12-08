# dots C697：既存の型・行への自動読戻しと、作用域の反例

開始: 2026-12-08T06:29:43Z。終了: 2026-12-08T07:19:43.829Z（50.01 分）。
公開先は `work/dots-main` のみ。読み取りは開始時と途中・終了の `integration/m1-final`
`83c02d802f818053d738329b3ae1ceca16c44d93`、inbox
`3018b88b599f084a21715d688b7d593bbf2446eb`（I-145）、常設指示
`0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。前周の完了心拍と報告を確認。
凍結済み定義、宣言的 `Typing`、過去の反証、spec、main、統合枝は変更していない。

## 実際の保留と既存書式

- `Emitter.Controls.{send,record,escaping}_exact_actual`：同じ構文走査が
  `send`、捕捉した record を作るラムダ、組から多相 `id` を持ち出す三つの実 AST に、
  既存の型と行からなる番号付きコードを一つずつ生成する。元の保留、C695 が実際に再開した
  packet、生成したコードの具体化と弱化を、**任意の family 中心の割当てと任意の結果**で
  両方向に照合。検査前の実行に fixture の想定型を渡さない。局所行は出現ごとに新しく、
  family 中心と既存の捕捉は共有する。持ち出しの恒等関数は一つの値型に固定しない。
- `Batch.exact_public_code`：任意の**非空の有限利用列**と任意の結果で、捕捉された
  `run` の宣言的結果は普通の一つの型・行コードの上方閉包に一致。
  `both` では `compares_actual_principal_both` が、同じモデル集合を元の実際に返った
  主代替一件と照合する。捕捉した関数とその即時行は共有し、同じ関数への各適用の型要求は
  intersection で共有、利用の結果とローカルな行・引数はその場のもの。宣言的 let の
  値・計算の両経路を扱った。これは一般の自動走査から `both` が返ったという主張ではない。
- `GroundChecks.echo_actual_single` は `echo` の旧実返却と公開コード `[31] bool`
  の同値（31 は既存の解決済み操作名）。`strip_public` と `strip2_public` は行が空の
  `int | bool` の同じモデル集合。定数ラムダ `one`、closed field、組の射影分岐、
  `id` の int・bool の二つの利用は同じ走査と残余の構造的検査を経たコードと宣言的全結果を照合。
  field 名の改変は読戻し保留で型なしを別証明。callee をリテラルに変えた改変の旧実拒否は実行ガードと独立した型なしの Lean 証明で確認。
- `OperationControl.no_shared_center_capture` は同じ family 中心を持つ二宣言について、
  request の実 AST 参照だけを変更。ハンドラ自身の操作だけが消え、もう一方の名前の行は残る。
  両方で既存コードを生成し、任意の中心と結果で照合した。型値の一致を宣言同一性に使っていない。

## 今の読戻しで表せないものと、狭める修復

- `Tail.Actual.actual_resumed_row_slice`：操作 71 を捕捉するハンドラが外の thunk を呼ぶ
  許容 AST は、C696 の `CandidateF` 内にあり、実際の最初の保留と再開がある。
  中心が Unit のとき、任意の入力行 `r`、出力行 `s` に対し、thunk を渡す関数の指定型が付く
  ことは `residual([71], r) ≤ s` と同値。現在の Common carrier は固定の作用域数に限らず
  任意の長さの符号ベクトルの集合を含む。
- `no_exact_family_of_numbered_receipts`：**現在の CompTerm／番号付き Receipt の表現**では、
  自由な値・行変数と固定作用域の操作名を持つどのコードの集合でも、その許容 AST の全結果は表現不能。
  作用域1のすべての公開名を固定し、作用域2・重みゼロの「操作71」「操作72」だけを交換する。
  交換は一般の正負の観測、全深さ、外部参照を持つ regular block と legacy 値、値の交差も保つ。
  それでも出力行を空にすると片方だけが型付け可能。単に試した型一つが不十分、という反例ではない。
  逆に、別の意味論や未検査の行制約構文一般に対する不可能性とは主張しない。
- `ActionScope.Proposed` はこの衝突を除く**独立な構文候補**。ハンドラの作用の即時行が
  作用域由来であることを調べ、腕やハンドラ外の通常の適用はいじらない。
  `keeps_required` が必須13対照を保持、`marks_actual_obstruction` が反例を除外する。
  `tighten` は任意の該当 AST、環境、宣言的型付けから、値型を変えずに同じ作用域数の部分行で
  型付けし直せることを証明。入れ子の handler も、腕それぞれの局所変数全割当てで縮めた行の和を
  取って扱う。`actual_handler_equiv_guarded` はこの作用の下で引き算が既存名を足す行の包含に
  等しいことを示す。Typing の全面変更、任意の公開結果の作用域制限、新しい型言語は導入しない。

## 次の一つの入口に使う合成部品

- 名前と元の環境を保存する let 読戻しで、利用ごとの任意の値・行と残余条件を共有の捕捉から分離。
  ラムダは、元の境界の上限と純粋性のチェックを一つの型・行に正確に写す。
  適用では正負を矢印で反転し、既に分かる frame なら実引数への具体化と元の全モデルが一致。
  未知 callee は引数型を最初から矢印の引数にしたまま、結果の値と行を新鮮にする
  `ExactCall.materialize` が元の packet の適用量化に等しい。新しい AST 形別段ではない。
- 一つの区間の下限・上限は型コードへ移せるが、下限≤上限の条件は残す。片側だけの出現なら、
  全結果を変えず真の端点を使える。正の行フローは実際の有限 ledger から抽出し、既存の操作名と
  変数だけで解く。**残るすべての制約にも返却型と同じ代入**を行う。右側の和など未対応の義務は
  保留。`FiniteAdapter.complete_checked_ledger` は実際に走査で出来た ledger の閉包を公開コードと
  照合し、範囲外スロットが非表示の固定値として残らないことを証明した。
- **未固定・未完**：これらを一般の合成走査に接続して、任意の狭い候補内で元の実 packet と
  実際に生成した全 ledger が一致し、検査済み公開返却を必ず一つ得ること。C697 は
  一般の (a)–(c) を固定していないため **3周の期限は未開始**。拒否健全性の旧結果はそのまま。
  型・行の見せ方は既存の構造コードと番号付けまでで、§7.4b 全体の文字列標準形は未証明。
  次の具体的な接続は [引継ぎ](../design/2026-12-08-c697-i145-continuation.md)。
  新しい owner 判断が必要な項目はなし。

## 検証

公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) の
`lean -j 1 --trust=0 -DwarningAsError=true` で対象を順に構築し、
GitHub に反映したソースを**別パスへ固定 SHA から読み直し**、元のバイト・Git blob、
差分リスト、モードを照合して再構築。新規モジュール49、独立監査10、
公理照会103、実行ガード28。許容公理だけ。全 Lake build、
`verify-lean.sh` 全体、Rust、CI、Yulang2 の新規実機動作は未検証。仕様と旧監査は読み直した。
使用量の上限は不明。

```text
A 76e036dc7d0bb66a6b26dc9cd9a8a0e758301730 module=12 audit=1 readback=16 PASS
B 9103eae5e92cd2a38e1bee0f654df9df55b0ac28 module=6 audit=1 readback=10 PASS
C 5623592bad8e939f01a6929ec5aaf78577380c2d module=6 audit=1 readback=10 PASS
D 70056270038be099d529f6449147eae3dcd7e14a module=3 audit=1 readback=7 PASS
E 5a2e66285724d7d5ef7e34b271098426a10751ce module=5 audit=1 readback=9 PASS
F 54303011b3319480b4ab8708a23afd7f9d54dbb7 module=4 audit=1 readback=8 PASS
G 1d7627556953e3943c4fd5d25130b0134c2a5b87 module=6 audit=1 readback=10 PASS
H cd78ac77fe4d789f14c632755d6556276de779e9 module=4 audit=1 readback=8 PASS
I 93bfc2f46a3b87ff45071628c9014a5eac3b0016 module=2 audit=1 readback=6 PASS
J 4b40dbad0c76f8396ca17869067581913eb6a4bf module=1 audit=1 readback=4 PASS
FOCUSED 49 IMPORTS + 10 AUDITS PASS; axiom queries=103; root=f90bd2395b65bd49a7131ee8ac9b67caa57c0ec3
79 unique output paths byte/SHA/mode verified in 4b40dbad0c76f8396ca17869067581913eb6a4bf
```
