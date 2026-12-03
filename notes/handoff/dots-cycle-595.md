# C595 | 案2 S1：関連型構文の親と実バイト

## 成果

I-116 の最終目標 `SurfaceNoFalseRejectionA594I116` と案1は変えていません。この周は正準ファイルの S1 だけです。Role の `type out`、impl の出力宣言と RHS、where 句、丸括弧の呼出し尾部、名前付き引数と RHS を七つの部位として区別しました。

- `factor_original_row` と `source_origin_reads_original_bytes`：任意の `SyntaxScope f` と、その元の行・部位を指す証拠に対し、元ファイルの UTF-8 の実バイトを読むと、証拠の綴りに一致します。証拠の候補表や resolver の答えは仮定しません。
- `where_rhs_has_exact_same_owner_chain`：正準の任意の where RHS 証拠には、名前付き引数、呼出し尾部、where 句の三つの証拠が同じ元 impl にあり、格納した囲み範囲とそれぞれの実範囲が一致します。別の元文に属する証拠はバイト範囲も離れます。
- `check_cst_pair_iff_authored_and_raw`：正準ファイルで個別照合が通ることは、元部位・元バイトと、許された生範囲・そのバイトが正しいことと同値です。名前付き where RHS だけ、実パーサーの生 `TypeExpression` に入る直前の ASCII 空白一個を著者の RHS 範囲と区別しました。
- `s1_original_file_gate_iff`：任意のファイル値と受領した構文証拠列について、S1 の入口が真であることは、ファイルが `SyntaxScope` を満たし、正準の全記録が生範囲まで正しい順にそろうことと同値です。順序は元の文と部位から求め、各行を単に通すだけにはしません。推論の生 Packet や選出済み辞書は取らず、任意の文字列を解釈する S1 デコーダーでもありません。

- `decode_original_rhs_iff`：任意の正準ファイルの認証済み RHS に対し、元の UTF-8 バイトを読み直して、閉じた名前とアポストロフィ付きの捕捉名を復元する部分だけを証明しました。実 Rust の Seed の二つの `'r` は捕捉名、同じ head の不一致例の期待 `azure` と親 RHS `rose` は別の閉じた名前です。対応する部位でない名前付き引数全体は RHS として通しません。これでは impl の選出や項全体を復元しません。

## 実入力と対照

C594 の10ファイルに、同じ where 本文を持つ二つの impl、前の文字列に `雪🙂` を置く二例を加えました。実 `yu-syntax::parse_file` で**12ファイル、6,790 UTF-8 バイト、回復・欠落・診断ゼロ**。CST 側が独立に数えた実宣言の番号、所有者の全範囲、ノードと直接親、字句的な囲み、著者の範囲と綴りの **151件**が、Lean 側の順序つき記録と一致しました。同じ Rust から読んだ生範囲151件も Lean に戻し、正準範囲への一致を1ファイルずつ証明しました。非 ASCII の例で著者の RHS は 315..317 から 318..320 に移り、生範囲は 317..320 です。

同じ `'r` を別 owner に貼る、直接親だけを変える、正しい個別行を交換する、生範囲を著者の範囲にすり替える、の4件を Rust 証拠から独立に書き換え、厳格 Lean がすべて拒否しました。Lean の全ファイル入口でも欠落・重複を拒否し、追跡部位が変わらなくても元ファイルの最終呼出しを同じ長さで書き換えると旧証拠を通しません。

## 検証・反映

公式 Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。復元した依存入力 4,377 blob を照合し、既検証キャッシュ 4,371、C594 までの依存6と今回の10ファイルを対象検査。専用の 59 + 13 + 12 公理照会は標準公理のみ、または依存なし。公開済みのソースを別の olean ルートで同じ厳格条件で再計算し、監査ログは同一バイトでした。全 Lake と `verify-lean` は実行していません。

Rust/Cargo 1.100.1、187個の実 parser 入力を固定、`cargo build --locked -p yu-syntax --example c595_origin_probe`。公開した fixture・抽出器を別 checkout の `--offline --locked` で再読し、Lean が再生成した fixture、CST 表、生範囲ログ、Rust 由来の Lean 定義と負対照を一致させました。[再現資料](verification/c595/README.md)。
- 対象 integration: `c86329001bf87fb3d9283efadb07f925c7b97124`。開始時 work: `d85d363481241909e056810c74d80bfc35eb737a`。
- 構文証明の途中版: `4f2d8ed8ea28a63c4bf7385bc0607aa2a1609219`。全テープと parser 資料: `a9eebe596793301c303f3abfec5800a522d9891f`。RHS 読取り: `83cd7b624a5263a1c194c5ae03fa34a24a313d24`。書いたのは `work/dots-main` のみ。
- 見えていないもの: 任意の Rust CST に対する完全性、AST 再構成、案2の S2 の出力スロット、S3 の宣言チェッカー、resolver と最終定理、K2 の変更。質問ノートなし、使用量不明。

## 次に残る S1

`decodeOriginalAssociatedFile` と `authoredAssociatedDecoderSound` を次の候補とします。既知の元ファイルと証拠を照合する入口から、RHS 一部位の読取りを元宣言・呼出し並びに組み上げ、実 source tape から独立に取り戻す境界を立てます。S2 の生スロット・post-write の適合とは混ぜません。

開始 `2026-12-02T23:34:07.417Z`、封緘時点の経過約 50.49 分。
