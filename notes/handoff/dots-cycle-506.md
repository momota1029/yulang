# dots-cycle-506

## 起点・対象

I-102 を権威 `22980fdb529acc39fcfbe5b64f887630b4f171e0`、進行指示 blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox blob `eb7e62b191e331414689fa9daa0502ef8e2e33a7` から再読。C505 完了 `060f2d35645716bfc1c56a0c763d1b3db5a43b3a` と権威の祖先関係を確認。I-102 の `have admit` 修正は以前に反映済み。全面 STOP なし。モデル名と利用予算は不明。委譲なし。

固定 `SourceSupply` は C503 の実反例で偽。G06Goal は C500 の条件付き結果を維持したまま、今回は既存の**正の head 読み**を完全に探索した。G07・既定 dispatch・raw K2・確定／保留／曖昧／拒否の判定・旧 Fits／FitsFull は変更しない。削除なし。

## 検証した定理と範囲

1. **元の ordinary 判定が読む座標（補助）**。任意の元の状態・翻訳型・引数・固定 wire と二つの capture について、`original_ordinary_head_bool_is_fixed_by_its_projected_lookups506`。同じ実 lookup の値なら同じ旧 Bool。particular は元の論理式の構文そのもの、structural は実 wire と型が一致する分岐、frozen は元の read 集合と三射影。実際に読み分ける lower／actual／upper を保ち、nominal の内部だけ actual に切り替える。
2. **供給済みの任意の旧燃料で native を分解（補助・完全性）**。`replay_native_fuel_has_same_exact_ordered_leaf_evaluation506` は任意の元の状態・capture・pattern・両端点・fuel で、dependent replay を順序つき Binding リストへ射影すると、同じ fuel で抽出した構造に旧 atom を検査した結果と完全に一致する。短い燃料の失敗も保持する。`old_mixed_bool_equals_ordinary_and_exact_fuel_native_leaves506` は任意の固定混合リストについて、元の Bool と、各元の認可窓・fuel から抽出した ordered native leaves と元の ordinary 部分の組合せが一致することを示す。
3. **ordinary と native が binder 名を共有しても分解（完全性）**。任意の旧 Binding リストと任意の指定済み上下端点について、`factored_pinned_table_search_is_exact_for_all_original_ordered_leaves506`。指定した端点のみ旧 atom を検査し、残りは元の有限の名前から端点別に探す。center は native が読まず ordinary 側を保持できる。候補の capture 全体の直積・同じ binder の上下の組の直積は作らない。与えた署名との両立だけを問う中間結果 `exact_fuel_projected_mixed_selection_iff_original_compatible_capture506` と区別する。
4. **固定 mixed wire の存在判定は fallback 不要（健全性・完全性）**。`fixed_mixed_search_has_exact_original_feasibility_without_any_fallback506` は全ての元の状態、任意の引数・pattern・整列した旧 wire について、元の判定を通る一つの capture の存在と探索成功の同値。ordinary の particular は物理行の RHS、structural は実行済み経路から文字通りのキーを抽出する。凍結で center に等式がなければ元の lower を center に使える（元の両方向の Bound を結合し、反射性を使う）。別の等式が center を指定すればそちらを保持。全ての返却は元の混合判定の再実行を通るため、不一致のキー、破損した逆経路、誤った出所は成功しない。
5. **ordinary 構造経路も探索（補助・完全性）**。`read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506` は任意の元の普通状態と名前対について、既存の閉包 Bool と同じ真偽で、返す interval/constraint/composition は物理的な旧 wire として検証可能。表の外の名前でも a=a は旧反射経路を返す。`original_structural_wire_catalogue_covers_each_accepted_read506` は任意の元の状態、capture、mode、翻訳された式と元の成功 wire に対し、同じ capture で検証できる代替を元の式と物理行から有限に作る。元の順序、primitive/nominal の判定、record/variant/join を保持。
6. **実 roster の正の判断を自動で探索（健全性・完全性）**。`streamed_original_roster_is_exact_for_the_same_existing_deep_head506`。任意の旧 FullProblem、tape index、候補 ordinal、宣言について、stream はその二つの元の slot と元の宣言を検査し、すべての元の引数を順に同じ capture で満たす旧 DeepHead が存在するとき、かつそのときだけ成功する。入力 capture・wire・fuel を必要としない。一つの原始的な正の head の証拠であり、body/where の判定ではない。完全な組合せリストを構築しない stream と素朴な有限リストの存在判定の一致を証明したが、wire の最悪探索量は依然として大きくなり得る。実測高速化は主張しない。
7. **G05／固定 G06 frame の接続（健全性・完全性、ただし旧契約内）**。`complete_mixed_stream_is_exact_for_the_old_positive_source_verdict506` は旧 .rigidMatch の肯定的意味そのもの。`streamed_choice_supplies_the_original_g05_positive_at_one_slot506` は元の同一 cell の正の証拠と、任意の旧 fitting model における正の証拠を得る。`check_original_mixed_frame_is_exact_for_the_given_source_capture506` は G06 にもとの frame が渡した capture を**変えず**に全旧 wire を探索する。C505 の守り付き衝突と同じ cell で両立しないことも得るが、C503 の異なる由来の型が旧 Fits で同じ担体を指すかは未解決。

## 具体的な独立監査

- C500 の実 roster をそのまま使用。実際の native fuel 8 は一般十分 bound 12 より小さいが成功し、0 は失敗する。実 slot 0/ordinal 0 と、誤った index/ordinal、異なる発行元・壊れた比較を対照にした。
- C500 の native atom を一つ消すと元の指定 capture は失敗するが、同じ実 roster に別の旧 capture が存在して成功する。固定 G06 と存在 G05 を取り違えると違う結果になる回帰例。
- 同じ binder の共有 center を元の ordinary 行から回収する変種、二つの異なる literal キーを同一 capture に要求すると拒む例、逆経路改変の失敗、凍結の free center と強制 center、有限表の外の反射経路。C500 の保持された native 側に実普通経路を追加した変種では、全 whole-row メニューでは失敗し、元の physical key 41 と lexical key 43 の両方向経路を使える structural 探索だけが成功する。この変種は旧 roster 自体を変更したという主張ではない。

## Yulang2・統合限界

固定 spec 6.3/6.5、`work/dots-audit` `55574b6052ef1534fd0fc36d6d3617ebede59a0e` の X oracle の該当項目を確認した。旧 CLI の X13–X16 は主に型検査の観測、X19 の挙動の相違も記録されている。今回の owner slot を含む C500 の Lean source 証拠はそれらと同じ外側実機試験ではない。旧 Yulang2 を新たに走らせてはいない。新しい言語規則は導入しない。

未解決: (i) C503 の同一元の site について、native source と backed ordinary row を旧 Fits 全体で結ぶ独立の担体同定、(ii) G06 の未証明の衝突前提を導く契約。head が見つからない場合に definitive mismatch と unresolved を区別することも今回の判定からは従わない。仮定を追加して SourceSupply を成立したことにはしない。質問ノートは C504 の既存のまま。次は全候補 tape との正の証拠の接続、または同一 site の独立した担体情報を個別に監査するのが妥当。

## 全候補の正の head 表示

元の visible tape の全位置を同順・同じ長さで列挙する `originalPositiveHeadView506` を追加した。任意の元の FullProblem と実表示位置 i について、true は、その位置の実 ordinal と宣言で旧 .rigidMatch の証拠が存在することと同値。false はその正の証拠が存在しないことだけを表し、G05 の最終選択や G06 の衝突ではない。C500 の正の例、発行元を壊した例、元の capture だけを壊した例をいずれも一つの元の位置を保って独立監査した。

C503 実反例との境界を別途ローカルに strict Lean で再照合した。同じ元の候補を新しい正の stream が拾うこと、守りなしの旧 `KnownClash502` がなお存在すること、および固定 `SourceSupply` の否定を同時にチェックし、既存三公理だけだった。追加成果の主張はこの古い衝突を正当化・解消することではない。

## 検証と公開

- 公式 Lean 4.35.0。全 30 新規 production module と 8 独立 Audit を `lean --trust=0 -DwarningAsError=true` でチェック。Audit 118 宣言の公理は既存の propext / Classical.choice / Quot.sound の部分集合。新しく Audit 同士の import なし。
- 今回のモジュールだけの集約 check と `lake build --wfail` の独立 Audit 9 jobs は exit 0。dot では全体 Lake・旧 Rust Yulang2・CI・`tools/verify-lean.sh` を実行していない。
- GitHub の固定 commit から全成果のファイル内容を読み戻して一致確認。別の作業ディレクトリでの同一 blob の再コンパイル exit: initial=0, exact=0, menus=0, structural=0。記号 ? は完了確認なし。
- `work/dots-main` のみ、先端照合付き非 force 更新。追加 45 項目、umbrella への import 追記・心拍・本報告を含む総差分 48 ファイル。開始から約 50 分。20分台の初回公開は、先端が10分心拍で進んだことを確認して正しい現行先端から実行した。
