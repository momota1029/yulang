# Yulang dots C665 — 連続 Error のまとめ方と元の行の対応

開始 2026-12-06T04:31:13.979Z、終了 2026-12-06T05:21:34.301Z（50.34 分）。統合 `5000431825d0f1bb0aac32d4f765054f8a57eaa2`、standing `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e71ce35adfc49da94e4ee878afe78d43a328586c`。全面 STOP なし。前周 `d8f524ff0dcba1a80dba928a13ce7401150fa8ce` から、この周の新規成果 37 パス（周報を含む）、既存変更は心拍だけ。利用量枠は不明。

## I-137：同じフレームの RawError をどう数え、どう照合するか

- `grouped_same_frame_interferes_iff` は、幅が正の対象窓、同じフレーム owner、幅が正で正確に隣り合う任意の個数の断片について、まとめたエラーが干渉することと、少なくとも一断片が干渉することを同値にする。空の対象が接合点にある場合、または途中に実際の隙間がある場合は同値でないことを形式化した。零幅 Missing は正幅 Error の断片でなく、元の一件として残る。
- `collect_raw_exact` と `scan_batches_are_runs` で、既に観測された一フレームを読み、出力を展開するとすべての Error の元 raw child index と範囲が順序どおり復元されること、全組が実際に正幅の隣接範囲と連続した child index からなることを証明した。通常の子（零幅 Missing を含む）、隙間、EOF で flush。トークン中の座標条件だけで別フレームから借りない。
- `compare_fuse_run` と `frame_scan_observation` は、同じ owner の正幅 Error 列をまとめても C662 の元の read-only observer の判定を変えない。未知の recovery projection は空リストとして通さない。`budgeted_grouping` はさらに、まとめない場合に record count 上限に収まるなら、まとめた場合も収まり同じ結果を得ることを示す。逆は一般に偽で、最大カウンターの一つ手前で一件は予約可能、二件は不可という人工例がある。後続の **global diagnostic ordinal** の一致は主張しない。
- Rust の実装を固定 blob `a125d90461f9b9e2f5b8227787bc75d234fc7649` の structural walk の L255–275、L352–373、L393–440 で照合。従うのは、その一フレームの条件と range/owner の分担まで。実際の CST 生成、全エラーの最大サイズ、checked child-index 変換、同一 parse の真正な証拠は別。既存の実パーサー観測依頼の返答は確認できず、新しい Rust 実行はしていない。

- 追加の字句範囲：同統合版では `//` と `--` が同じ物理 reader を使うが、ダッシュは Item の文脈 predicate が許した場合だけ。既に正しい分岐が選ばれた場合に限り、両 marker の消費 UTF-8 幅と残りは同じで、原本の marker 綴りは異なることを証明。選んだ分岐での CR/LF への読み継ぎも確認した。一般の `--` の扱いを広げず、文書コメントとの競合を判断しない。

## I-134：閉じた綴りから既存の行核までの準備

- `validate_iff` は、有限のコード列の比較が通ることと、両列が完全に復号され、元の下側ラベル集合が上側に含まれることを同値にする。使わない上側のラベルでも無効な UTF-8 は落とす。C663 の挿入前後二原本から同じ `E::o()` の family 綴りを読んだ。上側との比較は合成対照で、原本の elaboration を意味しない。
- 既存 `Yulang.Effects` の厳格再コンパイル（元 blob `4267387626b11cbfc096a72ba476c4a819cfb670`）の上で、既に与えられた宣言パス・名前・順序つき引数・作用発生ごとの barrier を保つ receipt を追加。`row_subset_preserved` は元の `RowSubset` と同値。capture/residual/protect/release が対応する。操作名と family は別。同じ family の別 operation や保護された同じ呼び出しは、扱った一操作とは一緒に消えない。
- `eval_receipt`、`receipt_subst` と `substituted_symbolic_covariance_exact` は、任意の共有変数環境・同時置換で既存 `RowExpr` の評価と包含が可逆に対応することを示す。行変数の値を求めたり未拘束行を空へ閉じたりしない。実装の名解決・operation coverage・言語方針は選んでいない。I-134 最終命題と作業周は未開始。

## 厳格再走と公開照合

Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`-j 1 --trust=0 -DwarningAsError=true`、標準公理のみ。新しい公理照会 80 件と実行対照 42 件（入れ子の再走を二重計上しない）。

- [元の group / row](dots-cycle-665-group-row-replay.txt): `i137-c665/replay.sh`、21 宣言・14 対照。
- [フレームとカウンター](dots-cycle-665-frame-replay.txt): `i137-c665/replay-frame.sh`、追加 23 宣言・6 対照。
- [全フレームと型付き receipt](dots-cycle-665-composition-replay.txt): `i137-c665/replay-compose.sh`、追加 19 宣言・8 対照。
- [記号行と operation](dots-cycle-665-symbolic-replay.txt): `i134-c665/replay-symbolic.sh`、追加 11 宣言・8 対照。

- [選択済みダッシュコメント](dots-cycle-665-dash-replay.txt): `i137-c665/replay-dash.sh`、追加 6 宣言・6 対照。

結果ログと Git blob を公開版から取得して比較した。C662 observer 名の厳格再走は、元ファイルのハッシュを照合し定義本文をそのまま保ち、先頭 import だけを Std に替えた抽出。既存の Effects kernel はファイル全体そのままを使った。新しい core Lean・Rust・spec の変更なし。全 Lake、最上位 Audit は常設指示に従い未実行。Cargo/Rustc の新規検査なし。C651 独立監査の実 Rust 8 対照は先行証拠で、今周の 42 件に含めない。

併せて既存の hosted Core CI を読み取りで確認した。[統合固定版の job](https://github.com/momota1029/yulang/actions/runs/47583327097/job/145872554436) は `cargo fmt --check` で失敗し、workspace 型検査は skipped。[作業枝の検証済み packet の job](https://github.com/momota1029/yulang/actions/runs/47609829981/job/145956718440) は通常の `cargo check --workspace` まで通るが、統合版と作業枝の `crates/` tree は異なり、どちらの通常 workflow にも専用比較器の実行はない。この二つを同一パーサー観測の代用にしない。CI、Rust ソースへの書き込みはしなかった。

## 次に残すもの

[既存の同一 parse 照合依頼](../questions/2026-12-06-i137-c662-parser-observation.md)を利用する。Rust の同じ immutable parse で元ファイル、直接 root owner、末尾の三窓と回復を照合し、今回の grouping の適用条件を明示してから、同じ原本から両方向へ行ける関係を検討する。安定した範囲と同一参照は別、カウンター・record list・範囲は別。まだ I-137 最終命題を固定せず、I-134 の待機条件も維持。質問ノートの重複追加なし。
