# dots C693 / I-144 — 保存した捕捉を伴う family と private handler の条件付き主型

- 開始: 2026-12-08T02:28:42.360Z。報告時刻: 2026-12-08T03:18:42.886Z（50.01 分）。
- 読み取り: `integration/m1-final` pin `81f3d9ce9f8682460bb8637e7a3661f1582c8533`、inbox `6be6251502c000e7ecf943215f1e2f01e314024b`、常設指示 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。I-144 案 A。報告前にも inbox の同一性と停止指示がないことを確認した。
- 公開先は `work/dots-main` のみ。固定: `247cfbd5f0db8bfe2e816c72f940fd2aaef6105d`。反証と対照: `c2a0fe5529bec520df9776c90dd6af4941ece545`。初段: `86984b7218dd2be1b094fcb536b4945fc1a1d42c`。追加実装: `2384ba2473fbad9356dbdf4a90ea867723a87318`。集約追記: `8df63ed03210dbe4c430a0946445bab9c02f5e2c`。別名の設計プローブ: `878d18cd4b093b29750bad40d33f17ab35fd63d9`。
- 既存の C675/C677/C678/C690–C692、独立な `Typing`、`F`、および C693 の固定定義・命題・反証を変更しない。表面の型／scheme 構文、仕様ファイル、Rust を変更しない。

## I-144 の成否と対照

1. **固定入口の (a), (b) は反証。** `Structural.FixedExact` は任意の scope・宣言数・許容入力・F への所属をもとに、任意の意味論的モデルと値型・行の `Typed` を、実際に返す代替の具体化と subsumption と比較する。`FixedPrincipal` は型付け可能な入力ごとにそれを一つの実返却で要求する。開いた variant は実入口から一つの indexed scheme を返すが、そのラムダの構造を開いた record にした独立な F 内対照は、どの型中心でも型付けできるのに元の実残余のままで代替がない。`StructuralRecordGap.refute_exact` と `refute_principal` はその同じ入口を反証する。[固定時の定義と対照](../design/i144-c693-fixed.md)。
2. **固定入口の (c) は証明。** `Structural.safe`: 任意の scope・宣言数・許容入力で、実入口が拒否を返せば、任意のモデルと値型・行で型付けできない。F 仮定はない。関数位置を非関数リテラルに替えた AST 対照は実際に拒否。別の型付け可能な断片外対照は、モデルを変えず元の残余を保持する。
3. **別入口の family 全体で条件付き主型。** `GenericFamily.covers` は F の構造的条件から名前解決済み AST 全体を合成する。保存された値の捕捉を共有し、使う箇所ごとに局所の型付けを具体化する。計算付き let の束縛は純粋値として再利用し、RHS の効果は全体の行に残す。`actual_all_family_principal` と `actual_all_family_exact` は任意の F 内 family 入力で、実入口が返す一つの guarded scheme の意味が任意の型中心割当て・値型・行に対する独立な `Typing` と一致することを示す。旧入口の開いたレコードもこの別入口で扱う。有限の実入力では Bool 中心の選択から閉じた代替を一つ確認し、同じ選択でペイロードを int に替えると空。任意の制約判定や全割当ての列挙ではない。[family と初段 ground](../design/i144-c693-family-guarded.md)。
4. **ground は明示条件下で拡張。** `GroundSchema.Plus.actual_exact` / `actual_principal` は任意の scope の F 内 ground 入力のうち `supported i = true` のもの。多相 request は呼び出し別の型割当てを許す。private な handler については、未使用の局所スロット、変位が整合する極値割当て、同じ private 割当てのもとで引数を継続へ渡す場合を一般の合成規則で検査する。最後のケースではチェックされた構造的部分型が使え、より多くのフィールドを持つ record の対照も通る。入れ子の let を経る複数の呼び出しでも、元の注釈と符号付き効果行を保持。raw payload の改変と変位が衝突する例は条件外。条件外では `inherited_unsupported` により実際の旧返却をそのまま保つ。`gaps_exact` は未対応の構造と検査結果を同値にし、入れ子で保留となる位置を示す。型付け不能とは言わない。[条件と限界](../design/i144-c693-private-handler.md)。

## 検証・照合

- Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。新規 35 モジュールと Audit 3 本。公開した 38 個の Lean ソースの mode・SHA と内容を [固定 manifest](../design/i144-c693-source-manifest.txt) で照合し、別の作業木で 17+18 モジュールを再コンパイルした。集約差分は `lean/Yulang.lean`、`lean/Audit.lean`、`lean/README.md` の既存内容を保った追記だけ。新規 import をまとめて厳格検証。前周末から集約追記までは新規 46、変更 4 パス。設計プローブ・今回の報告を含め 52 パス。
- 公開版の Audit を順に実行し、[固定](../design/i144-c693-fixed-audit.txt)・[family/ground](../design/i144-c693-family-audit.txt)・[private handler](../design/i144-c693-private-audit.txt) の監査出力とバイト一致。公理質問 104 件、実行ガード 16 件。公理は `propext`・`Classical.choice`・`Quot.sound` のみ。追加公理や証明省略なし。別の局所検査 4 件では、公開版依存を使い、`Plus.generate` が record width・入れ子 relay・極値の各例でパケットを生成し、raw payload 改変は生成しないことを確認した。局所検査は実返却の検査ではなく、公開監査の 16 件に含めない。
```text
C693 STAGE1 PUBLISHED REPLAY PASS; 86984b7218dd2be1b094fcb536b4945fc1a1d42c; 17 modules, 63 axiom queries, 9 guards.
strict PASS combined focused public imports
STANDARD AXIOMS ONLY: Classical.choice Quot.sound propext
AXIOM QUERIES: 104
C693 EXACT PUBLISHED SOURCE REPLAY PASS 8df63ed03210dbe4c430a0946445bab9c02f5e2c
```

- [証拠つきの短絡試作](../design/i144-c693-certified-shortcut-probe.md): 任意の scope・入力と任意の正の証拠を返す関数に対し、証拠があるときだけ旧入口を評価せず進めても、フォールバックを含む返却値全体が現行入口と等しい。二つの局所定理を公開版依存から厳格に再確認（公理質問2件、104件には含めない）。構文からパケットが生成できただけでは不十分で、非関数リテラルの AST 対照はパケットがあっても実際に拒否され、検査済みの具体化は存在しない。試作は未接続で、一般の証拠探索器は未実装。
- 全体の Lake、`tools/verify-lean.sh`、CI、Rust の実行は未実施。Yulang2 実機による新規照合も未実施。設計の照合は、名前解決済み AST を信頼境界とする既定の判断と spec §10.26 の決定 1–5。旧反証は保持し、未検査の条件をユーザー向け型エラーに変えない。
- 検証外にした遅い実行対照: record-width handler の実代替数を評価すると、旧入口を先に評価する経路の `CommonEffectClauseSplit.prepare` で Lean インタプリタの深い再帰エラーになった。これは型付けにも実行時の代替数にも反証ではない。構造的 support の実行ガードと、実返却の主型性の Lean 定理は別々に通した。
- 全 F の (a),(b) は未達。次は (i) `supportedHandlers` が fallback を保つ一方で落とす独立なモデルの範囲を定量化、(ii) 極値と relay の両方で扱えない共有 private 変数について、単一代表では十分でない条件を明示、(iii) 条件付き scheme の有限解選択と、選択をしない未解決残余との合成を一般化。F や固定命題を弱めない。質問ノートなし。使用量の枠は不明。
