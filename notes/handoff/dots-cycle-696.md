# dots C696：I-145 の構文境界、内部推論、公開読戻しの切り分け

開始 2026-12-08T05:34:16.396Z、報告 2026-12-08T06:24:16.939Z（50.01 分）。公開先は `work/dots-main` のみ。開始時は `integration/m1-final` の `81f3d9ce9f8682460bb8637e7a3661f1582c8533` と I-144。+20 再取得で `83c02d802f818053d738329b3ae1ceca16c44d93` の I-145（inbox blob `3018b88b599f084a21715d688b7d593bbf2446eb`、常設指示 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`）に切り替えた。統合差分は inbox だけ。切替前の形別修復は新入口として採用・公開していない。既存の F、宣言的 Typing、凍結ファイル、過去の反証は不変。今回の import 集約は末尾追記だけ。

## I-145：候補断片と実際の内部推論

- **独立した構文境界 `Structural.CandidateF`**。既存の F に加え、各 handler の操作局所について、書かれた署名・binder の実際の構文上の利用だけを調べる。積・record・variant・戻りは向きを保ち、矢印の引数で反転する。未観測の束縛、通常のペイロード利用、継続利用、同じ二束縛からなる直接 relay を区別する。λ、let 本体、通常 arm、操作 arm で追跡位置を 1、1、1、2 ずつずらす。直接 relay の候補規則は両端の書かれた注釈が同じ場合に限定（局所なしは不要）。記号的な family 中心は操作局所とは別。どの規則も推論結果・残余・成功済み候補を読まない。
- **必須 AST の照合**。`echo: k x`、`strip/strip2`、`both`、`one`、通常 field、組の射影分岐、同じ `id` の int/bool 使用、記号 `send`、C692 の多相関数持ち出し、C693 の捕捉 record ラムダ、型が付かない callee 改変が候補内。C694 の不変の積、C695 の入れ子は旧 F 内・候補外。C685 の内部 union/継続持ち出しは旧構文規則から外れる。C686 の直接の二行制約と C683/C686 の required/default の内部注釈を入力には持ち込まない。入力の record 分岐で推論される union や暗黙の相関まで排除した、とはしていない。
- **一つの内部合成規則**。`Operation.certified_transfer` は任意の署名表、環境、action、操作局所割当て、計算結果を量化し、候補規則を満たす arm に対し、同一の実際の極値割当てでの型付けから全割当てでの型付けを回収する。未観測の束縛はマスク、通常利用は環境の refinement、直接 relay は同じ action の意味を保つ。符号付き行と let の捕捉を消さない。`compiled_ground_internal_exact` は任意の scope・宣言表・候補内 ground 入力で、コンパイラが実際に一つの packet を組み立て、その検査と具体化の上方閉包が全独立型付けに一致することを証明。`any_deferred_model_exact` は渡された元の残余を同じ packet に接続する。`outside_residual_exact` は候補外の元モデルを保全。これらは**内部ガードの証明**で、ガードの決定や公開返却そのものではない。

## 一般の読戻しに残る箇所

- `echo_existing_principal`：変更していない C678 の実返却済み Alternative の一件が、独立な型付けの全結果を覆う。callee を Unit に替えた式は候補内だが型は付かず、既存入口の実拒否も実行で再確認した。候補外の入れ子は独立に型が付き、元の実残余に残る。
- **従来の family 葉だけでは不足**。`captured_record_not_legacy_signature` と `escaping_not_legacy_signature` は、任意の C689 `Signature` を中心 Bool で具体化しても、C693 捕捉 record または C692 持ち出しの型にならないことを証明。両者の外側ラムダの戻りには積が必要だが、旧葉は中心一つを結果にする。これは既存の表面型言語に対する反証ではない。
- **既存書式で二例を回収**。`captured_record_actual_packet_comparison`：任意の中心と結果について、実内部 packet のモデルは、捕捉 record を含む既存 CompTerm の一つの型の具体化と弱化に一致する。`escaped_identity_actual_packet_comparison`：持ち出した恒等関数の値型と行を新鮮な一組として量化した一つの既存コードが同様に全モデルを覆う。同じ family 中心と捕捉は共有し、fresh slot は利用ごとに識別する。具体的に、捕捉 record の戻り値は `(({17:int}, {17:bool}), α)`、持ち出しの戻り値は `((β [ρ] → [ρ] β), α)` の形で、外側は `α` を受け、宣言された操作行を持つ。これは型の説明であって表示器の出力ではない。両方とも C695 の実保留・実内部 packet と照合したが、新しい一般入口から自動で公開返却したわけではない。持ち出しの fresh slot を一つの型に固定した版は、任意の固定した family 中心で int と bool の両方を覆えないことも Lean で確認した。`CapturedCode.existing_code_for_every_capture` は任意の行と任意の有限利用列について、共有捕捉行とその利用場所の行を合流する既存コードが型付けできることを示す。
- **表示の一部**。`orderedCode_eval` は既存のコードで変数を走査順に番号づけ、空行・重複する行原子を整理しても任意の割当てで意味が変わらないことを証明。共有した slot は同番号、異なる使用 slot は別番号。これは §7.4b の文字列レンダラ全体や任意の同値な型の標準形の証明ではない。

**I-145 の (a)・(b)・(c) の外側の固定はまだしていない。** 候補断片は必須例と除外例を両立しているので、新しい owner 判断は不要。先に残る義務は `Packet → checked public code`：任意の候補内で、合成コンパイラの検査済み内部 packet から、既存の型・行の書式を自動で生成し、元の全モデルと公開具体化を照合する。二つの readback witness を solver に入力して済ませない。旧入口の拒否健全性と family の証明はそのまま。詳しい次手は `notes/design/2026-12-08-c696-i145-next.md`。最終入口を一度固定してからの3周カウントは開始していない。

## 検証と公開版の読み戻し

```text
C696 EXACT PUBLISHED REPLAY PASS i145-stage1 e2419b71669c42ba4c647668415495eefb882aec modules=7 audits=1
C696 EXACT PUBLISHED REPLAY PASS i145-stage2 61985e06cd8456cb30e97288df9cf61dd24f4e89 modules=13 audits=1
C696 EXACT PUBLISHED REPLAY PASS i145-stage3 ac0bfbfc303ba07d35111b1fc6aea558f202bf91 modules=2 audits=1
C696 EXACT PUBLISHED REPLAY PASS i145-stage4 ffa55ceef2f1d42373b8f3228a997acd5c0ac81e modules=1 audits=1
C696 FOCUSED PUBLISHED 23 MODULE AND 4 AUDIT IMPORTS PASS df8128f0b7a69f514b631686e3b3f413654b89b4
```

公式 Lean 4.35.0 の focused source verification（`-j 1 --trust=0 -DwarningAsError=true`）。4 固定版の変更ソース、設計ノート、監査テキストを GitHub から読み直し、ファイルの完全一致・各 Git blob を照合して別パスで再検証。**23 の新規 Lean モジュールと監査4本、77 公理照会、11 実行ガード**。許容公理だけ。末尾 import の対象も厳格確認。全 Lake build、`verify-lean.sh` 全体、Rust、CI は実行していない。仕様・旧監査表を読み直したが、Yulang2 の追加実機照合なし。内部の型・行コード一致を旧実機での表示一致とはみなさない。+30 心拍の GitHub 一時エラーは既存ファイルの SHA を確認して再送した。使用量の上限は不明。質問ノートなし。
