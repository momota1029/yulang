# dots-cycle-505

道具: モデル名不明; 委譲: なし  
利用予算: 不明。Lean は公式 4.35.0。

## 起点・対象

I-102 を権威 `22980fdb529acc39fcfbe5b64f887630b4f171e0`、進行指示 blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox blob `eb7e62b191e331414689fa9daa0502ef8e2e33a7` から再読した。前回の完了 `3f87cc7472a9aba7d6959555b857ef9b612e8a69` を確認し、並行書込みせず開始。権威は祖先。全面 STOP なし。`G06DeclaredComparison499` の旧名修正はすでに反映されており、新規の編集なし。

固定された `SourceSupply` の普遍命題は C503 の実反例により偽。G06Goal は C500 の条件付き合成を保持する。これらを再定義・仮定・公理化せず、元の native 読みの存在判定を改善する。既定の dispatch、raw K2、G05 の全候補分岐、言語側の確定・保留・拒否は変更しない。G07 に進まない。

## 検証済み成果

- **A: 形から元の順序つき束縛義務を一度だけ抽出。** 任意の元の State、文脈、記述パターン・両端点について、`every_original_native_read_collects_exact_leaves505` は、旧 DeepRead があればパターン質量による十分な燃料で同じ順序の Binding リストが得られることを示す。`original_native_head_is_exactly_one_realizable_collected_receipt505` は、そのリストを元の capture で満たせることと実 DeepRead の存在を同値にする。モード配置、未使用パターンの coverage、反変・不変の順序、値と行の区別はそのまま。

- **B: binder と上下端点で分解。** 任意の元の State と順序つき Binding リストについて、`check_binder_local_capture_is_exact_on_every_ordered_leaf_list505` と `binder_endpoint_search_is_exact_for_every_ordered_leaf_list505` は、元の束縛を全体で満たす capture が存在することを判定する。同一 binder の全出現には一つの下端・一つの上端を共有させ、両端を元の有限の変数名の中から独立に調べる。C504 の全 binder の直積も、各 binder の上下端の組の直積も作らない。実 atom による行・値の共有失敗、別 binder なら成功、上下を入れ替えると失敗する例を独立監査した。これは抽出後の明示的な義務リストに関する改善で、記述パターン長の計算量定理や実測値ではない。

- **C: 元の認可窓と局所インターフェース上で同値。** 任意の元の state、パターンと窓の両インデックスについて、`the_compiled_binder_scan_preserves_all_original_windows_exactly505` は C504 との判定一致を与える。`the_binder_scan_retains_both_original_model_interfaces505` は、元の選択セル・token・出所と旧 Fits／FitsFull を変えず、G06 の肯定入力と G05 の局所不一致の意味を保つ。同じ認可済み C503 native の実例は検出され、普通側との偽の衝突証明書にはならない。

- **D: 一つの実際の証明書も再生。** 任意の固定 head について、`replay_one_binder_endpoint_has_exact_original_decision505` は、個別に選んだ元の上下端から一つの表を作り、元の依存型チェッカーを一回だけ再生する実装が、存在判定と同じ成功条件を持つことを示す。見つかった証明書は同じ一つの head 引数についてのもの。候補全体の capture 供給や body の判定を兼ねない。最初に見つかる根拠の順は証明書の検索手順であり、言語の候補優先順位ではない。

- **E: 固定された複数の読みで一つの capture を共有する。** `fixed_authored_windows_share_one_capture_exactly_when_the_bundle_accepts505` は、任意の元の State と既に選んだ有限個の認可済み ModeWindow について、新しい束の判定が成功することと、全ての元の DeepRead を一つの capture で同時に読めることが同値だと示す。二つの読みをそれぞれ満たしても、同一 binder を共有すると失敗する実 atom の退行例を確認した。その例自体に認可窓があるとは主張しない。窓の選択・候補全体・mixed のモデルの同定には踏み込まない。

- **F: 固定された全 declared の候補に、旧 G05 の正の証拠を得る。** `a_verified_fixed_declared_roster_has_the_actual_g05_local_source_verdict505` とモデル版は、宣言 roster の元のセル・ordinal、元の要求引数順と記述 head 順で実際の認可窓を全部揃え、束の判定が成功した場合に、同じセルの rigidMatch と旧 Fits における G05 の ModelHead を与える。FitsFull 版は旧 Fits を射影するだけ。C503 の実候補で両方を確認した。十分条件に限り、普通・混合 head、token、where 本体、失敗時の意味や一般 SourceSupply は扱わない。

- **G: 固定 declared の正の証拠を厳密な G05 パケットに接続。** 任意の固定候補・呼出側が与えた token に対し、`fixed_declared_positive_decoder_implements_the_scoped_original_g05_protocol505` は、元の認可窓を同じ capture で読むという独立の意味に限って健全・完全。元の cell、ordinal、宣言、token を厳密に照合し、正のソース・モデル証拠を返す。同じ元のセルに対する今回の安全な G06 衝突と、実際の FitsFull のもとで両立しないことも証明。新しい既定 token・dispatch でも、失敗から全候補を分類するものでもない。

- **H: 元の cell の全 declared に限って、窓の組合せ自体も有限探索。** `original_all_declared_candidate_search_is_exact_for_its_fixed_source_scope505` は任意の元の候補について、元の認可窓を引数順に選べて一つの capture を共有することと、有限探索の成功が同値だと示す。各窓は元の origin index と既存の比較器から取得する。元の候補の成功と別 ordinal の拒否を独立監査した。窓の代替案は探索するままで、捕捉全体の直積だけを省く。混合・普通の head や言語の最終拒否をこの探索の失敗から結論しない。

- **I: 固定された混合の旧 wire でも、検査済みの一つの capture を返す。** 与えられた元の順序つき wire から認可済み native の義務を集めて一つに解き、未選択名だけを呼出側の候補で埋め、同じ capture を旧 mixed チェッカー全体で再検査する。成功は任意の元の cell に旧 G05 の正のソース・モデル証拠を与える。C500 の実 record/native の成功、経路・比較・燃料を壊したときの失敗を確認した。固定された提案に対する健全な十分条件で、別の捕捉の不存在や一般の mixed 不一致は主張しない。

- **J: native 部分の成立と、混合全体の旧再検査を分離。** 任意の成立する固定 native 義務束について、選択した一つの表が、その義務で使う全 binder をちょうど含み、未選択の名前にどの fallback を与えても同じ native 読みを実現する。`failure_of_fixed_mixed_recheck_after_successful_native_phase_is_precisely_the_old_check505` は、native 側の準備が成功した後の判定が旧 mixed 再検査そのものと示す。C500 では native が成立していても誤った ordinary fallback で全体の再検査は失敗し、元の fallback では成功する実例を監査した。

- **K: 正の G05 証拠と今回の限定した G06 衝突は同じ元のセルで両立しない。** 任意の実 FitsFull と同じ index・ordinal について、普通・declared・mixed のどの元の読みから来た正の ModelHead でも、認可済み native の実読みを排除した今回の衝突証明には反する。I の固定混合 wire から得た正の証拠にも適用できる。別のセルや C503 の無条件の旧衝突に関する定理ではない。

## 旧実装と仕様の照合

権威の `spec/06-roles.md` blob `2732b1d76476e382489803943a9f44fa18aef544` と、Y2 `work/dots-audit` `55574b6052ef1534fd0fc36d6d3617ebede59a0e` の `x-oracle` および `record-role-cycle-3` を照合。X3/4 の旧レコード構文上の制約、X8–10 の実 μ 不在、Parent producer の旧実例を区別した。後者は今回の mixed の実測ではない。Y2 を新しく実行したとはしない。どの有効な端点も単に center が保留という理由で落とさない。

## 一文で残る条件

元の native 読みと元の ordinary backed 行が、同一の意味位置で同一の旧 Fits の carrier 値を表すことを与える、外から独立に確認できる元の根拠は、今回も得られていない。C504 の [判断ノート](../questions/2026-11-29-c504-native-ordinary-attestation.md) を維持し、実際に競合しうる mixed ケースの証明書だけを留保する。プログラムの選択・拒否・保留を変える提案ではない。

公開済みの E–J は固定作業先を読み戻してバイト一致を取り、対象モジュールとそれぞれの監査を同じ厳格条件で独立に再検査した。

次に固定混合 wire を広げるなら、ordinary 側が実際に参照する capture 座標を有限の明示的な集合に落とす補題を切り出す。型の意味上の congruence だけで旧 wire の真偽が不変とは言わない。

K の固定版も同じ厳格条件で新規ソースと専用監査をそれぞれ再検査した。

## 公開と検証

- 新規 production 11 本、独立 Audit 11 本、75 宣言で標準三公理の部分集合のみ。公式 Lean 4.35.0 `--trust=0 -DwarningAsError=true` の対象別検査が成功。全公開ファイルを固定 SHA で読み戻し、検査済みローカル内容との一致・umbrella 追記を照合。
- 中間 commit: A f27e85e691bfa18693252f182b22b831bf7b5639（監査 SHA-256 `b64cacb380e1d88793befcf531a1d4bb4d00a9da7afa090b04cc488b9d83eac3`）、B 0d398a91590ec4cfb44e11da9181ad36564d80fc（監査 SHA-256 `b7145984602c5da95af62e6f378b31066e58eb9603e001491d91c9155ba81588`）、C 6588a513e688de865595dfb3b19af2998c27e3ac（監査 SHA-256 `67c4ca5a8973180f0d7ff25388452cc6e4af027561db922e53fd1c45107fa8f2`）、D d623c4d33408ed597d02f1e834d1b8534f4b3c0f（監査 SHA-256 `fbc468f7a7afedb259698436a282301b7109f9616fddbfd5550c9a2ce4ddaa01`）、E 0ff510f0c26640c5c6720d19c97724ea597a6eae（監査 SHA-256 `9ffa63c55b424c41fae82e2495bf9f397c0db7b899cfec57e7208eb7b1ccbf64`）、F 1a7e67eec56997ebca818dafadf8d23c4cb41511（監査 SHA-256 `730159febc08fef1d9fb5dac9cc01e1ae1974a54e1d7e727c96c0587701a8ce3`）、G cac2636a3dea6d9c2f9f0dd7b9a50ebddefc830f（監査 SHA-256 `b07c96d0359212e5d410d60bca2b1df6fa5ca495c1d0abe0de28c4eec2a6b664`）、H cc67a3f508f88fd51a99270c9a1a2c1a7139dcf8（監査 SHA-256 `112f7f4316f409415931da640c130bdceb2a2c0300010df6e69773a4f34c3e9e`）、I 3d2b1975969dfc9db3a5ddf5f1f3593f9578352b（監査 SHA-256 `d10d19f827d9eb53857310b1f9f012efea4cae115738ebfbb37447b4713493a3`）、J 260fa148742a40c7d5e7fa33e6f6a3dbb6cd4efb（監査 SHA-256 `7fc3d1d26c27945c68d28aafe58bebc12a3cced83e5d5fb5bec0037e6312ba9c`）、K 3280227d7191331628cfddf92ff9555618005ed5（監査 SHA-256 `beb4882ab63f56a741ec26a2e2418adb30d1128e870fc52a2dcaf05766df5cf5`）。
- 段階 A B C D E F G H I J K の新規集約の直接検査は成功。 同段階の小型 focused Lake は成功。 A/B の公開版も別に厳格再検査して成功。 C/D の公開版も同じ厳格条件で再検査に成功。 全体の Lake・監督用 verifier・旧実行系は対象外。 初回の一部の重い読み込みは時間切れになり、条件を減らすのではなく同じ厳格条件でモジュールを統合して再検証した。
- 差分は 36 パス。公開先は `work/dots-main` のみ。既存のソースは削除せず、固定ゴールも変えていない。
