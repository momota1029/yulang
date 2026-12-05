# C650 | I-133 / I-135: 読込済み impl の静的 method 検査

- 仕様の参照: integration/m1-final `3eafe19bbbd50fc612215c9a15df8be02a679d47` の I-133 / I-135 と spec §2.3 / §6.2。
- 旧検証: C649 公開済み `d5056f6d10c46ebff57485a22861d21cd85b391d`（証明/対照 `43363cfd86c9269377b8caabf5232080866c00e5`）。旧命題 `2cf4216d67ec1390cdc06cd261fb48d4b47bfdd3` のまま。
- 固定: `ScopedLoadedMethodStaticI133650`。 [guards と量化範囲](../design/i133-c650/guard-inventory.md)。

## 内容

1. 静的 roster は実際に読込んだ entry と直下の子の原本から作る。候補用の可視 roster と分け、見えない `my impl`（unused を含む）も読む。unary と binary で、役割の唯一の宣言名と arity に結び、`our` の名前が不足・余分なら診断する。宣言された default は不足を満たし、同名の `my` helper は満たさない。
2. 診断は impl の role token、元の role 宣言、期待する signature、余分な token をファイル・block ordinal・元 UTF-8 バイト範囲で照合する。診断が一件でもあれば role/field/companion を走らせない。空のときは従来の解決結果と配線をそのまま使う。
3. `StaticWritten` の下で「従来の clean domain または静的 method fault がある」ことと、著者側の結果に合う受理済み出力の存在が同値。任意の受理された出力から同じ原本の静的 roster、全診断または以前の独立な解決結果・配線を得る。読み込み・候補、エラー、選出、K2、配線は呼び出し側が与える前提ではない。
4. `replace_unloaded_static_equal650` は、path roster を変えず、実読込経路にも記録 token にもないパスの payload を置換したとき、静的診断が順序込みで完全に等しいと示す。 `replace_unloaded_full_pilot_equal650` は受理・診断・実配線・元位置を含む全出力まで同じことを示す。未読込の同一 `my/pub` の実ファイルでは旧選出・出典・配線との完全な同一性も再生する。

## 旧欠陥と範囲

原本は監督役の audit bundle を再生した。原本の宣言5例と監査のバイト窓をカーネルで照合した。完備な原本束に定理を適用する型も Lean で検証し、その唯一の字句読込条件は同じ外部ファイルの実行再生で確認した。旧検査は private unary `Cool acorn` にある `warm` を見逃して `left.yu` の `Inspect` を選ぶ。これは旧仕様適合の強い含意を否定するが、凍結した C648 の命題自体への反例ではない。旧 `WrittenDecls635` は `Row2.legacy (.impl …)` の method 名を条件に含めていないからである。新検査は `release.yu` の元の `warm` を指す。読込外のバイトは診断も選出も変えない。

継承した fallback・I-128・binary の呼び出し名・静的宣言/UTF-8/layout/use/helper の境界は guard 表に明記した。一般の全 role 文法、すべての静的診断、Rust、全 Lake、Yulang2 実機、I-134 はこの周の結果に含まない。Yulang2 は当該ロール可視性の既存監査を文書で照合したが、今回の仕様は I-135 の回答に従った。

## 検証と公開

- Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)。C649 の固定依存 object 根を使い、[focused replay](../design/i133-c650/replay.sh) が別の object 根に現行5モジュールを `-j 1 --trust=0 -DwarningAsError=true` で再構築。既存 object の再利用を含む focused 依存閉包は4,759モジュールに解決。主要24宣言と原本・適用9宣言は標準公理 `propext`・`Classical.choice`・`Quot.sound` のみ。[出力](../design/i133-c650/evidence/focused-replay.txt)・[原本の公理監査](../design/i133-c650/evidence/literal.txt)。
- 87件の実行対照、19件の旧入口との完全一致対照、arity/既定本体/可視性/名前順序を組み合わせた84原本束をすべて通過。UTF-8 を含む監査束の構成6件を独立にバイト一致確認。出典のパス、ordinal、byte 窓、名前、種類の差し替え、及び同じバイトを持つ未読込ファイルへのすり替えを拒否した。
- 監督役の C649 `probes/replay.sh` を改変せず exit 0。旧 C642/643/645/646/648/649、補助 C635/640 の保持出力、独立61対照と方向・位置 probe を再生。[照合出力](../design/i133-c650/evidence/c649-audit-replay.txt)（実行環境の絶対パスのみ相対ラベルへ置換）。旧凍結47パスを14版と比較し、以前の17,358パスも一致。旧負例・旧制限は残す。
- 旧根からの差分のみの `tools/verify-lean.sh --no-build` は証明コミットの清潔な作業木で PASS。[出力](../design/i133-c650/evidence/diff-gate.txt)。これは全体ビルドではない。初回の原本束一括カーネル評価は signal 9 で終了したため、原本の小さなカーネル事実＋型検査済みの適用＋実バイト読込の再生に分解した。一括評価を成功とは数えない。
- 公開先は `work/dots-main` のみ。29ファイルの固定 `0ed6a3d1097a3c72bc882aa1e5fd3959edd36933`、14ファイルの証明 `3147c041afe4d1e14185cd216c995f2c3d99dd4a` を既に読み戻した。この報告と残りの監査資料は次のコミットに置く。main / 統合枝 / spec / inbox 未変更。使用量の枠は不明。

次は I-133 の独立監査を待つ。I-134 の固定・作業周の計数は始めていない。
