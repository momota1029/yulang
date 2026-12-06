# Yulang Dots C666: source ranges and model evidence

## I-137: 物理 Item のどこまでが原本に一致するか

- 物理要素を順に消費すると未読区間の左端だけが進み、元の右端は変わらない。元ファイルの前後のバイト列と組み合わせれば未読片と payload を原本に照合できる。同じ長さでも空白をタブに置き換えた片は拒否。
- 既存 reserved-argument 入力ではモデル上の leading の前後が 1191 → 1192、payload は [1192,1196)。従来位置、発行済み終端、保留境界は別。payload だけに絞ると leading 側の印を見失う制御例も検証。
- 局所バイト証明書だけでは、全体の UTF-8 妥当性や正しい lexer owner は出ない。同一バイト列を異なる Item 分割で表した両方が局所条件を満たし得る。ここを実パーサーの観測が埋める。

## I-137: 行文書コメントの UTF-8 範囲

- 宣言同一行の Led 判定と文書コメントの許可を、供給された位置・先取り prefix のもとで分けた。厳格三連記号には ASCII 横空白の後の LF/CRLF が必要で、失敗した三連は二連にフォールバックしない。
- 全 Lean String について、ネイティブ UTF-8 上の ASCII マーカー・厳格接尾部の判定と文字上の判定が一致する。Unicode のダッシュ・全角空白は ASCII の記号・空白とみなさない。文書本文の最初の LF/CRLF と UTF-8 バイト長を照合し、孤立 CR は本文に残す。
- 二連を選んだ場合に原本先頭の 2 バイトが実際にハイフンであることを証明し、供給された切り出しを使わずマーカーから本文終端まで計算する byte-only モデルを合成。Rust の既存テストから同一入力6件を取り出し、モデル上の範囲を照合した（Rust のテストそのものは未実行）。

- ブロック閉じ側は開き側と違って、横空白の後の EOF も許す。アクティブ・物理行頭・同じ桁のときだけ閉じ記号3バイトを所有する。空の EOF で出る零幅 Missing はコミット済み閉じではない。既存テスト原本からの1例でも残る空白と CRLF を確認。

## I-137: CST 座標の比較条件

- `checked_path_determines_parent_and_child` は、両方の祖先添字が全て u32 範囲内なら、同じ成功座標から祖先列と最終添字が一意と示す。最終添字の検査と消費される record ordinal は別条件であり、上限での対照は算術模型のみ。
- `inverse_rank`、`raw_tag_and_prefix_count`：単一の供給されたルート直下要素列について、ノードだけを数えた序数は、対象より前にあるノードの数。トークンを含む元順序へこの序数から一意に戻せる。上限を満たす列では両型の座標を範囲内で保存する。
- `selection_exact_unique_mark`：単一の供給されたルートの任意の列に対し、選択が (raw, rank) を返すのは、その raw に印付きノードが一つだけ存在し、rank が前のノード数に等しい場合に限る。入力の印は観測済み CST の条件であり、実パーサーから付ける部分は別。
- `inspect_shape_exact`：任意の供給された CST ノード・原本窓・3範囲。受け手、field、引数が同じ唯一の直下 body と chain にあり、内外の引数範囲と7個の端点条件が合うとき、かつそのときだけ 3範囲を得る。別の sibling から部分を借りない。
- `HeldRoot.checked_exact`：供給された単一ルートの観測について、唯一の印付き位置・ノードだけの序数・直下形状・干渉回復なしの四条件を合成。回復の射影が不明なら空の既知リスト扱いをせず、範囲の右端を触る零幅 Missing と同一序数の範囲外回復を落とさない。
- `direct_root_branches_have_different_emitted_owners`：固定実装の局所分岐を抽象化。直下 Missing 等は親側のラベルで報告するが、NestingTooDeep は割り当てた子の序数で報告する。未ラベルの回復でも物理範囲の接触を保つ。
- `split_written_fixture` は任意のバイト列に対し、末尾 LF を持つ原本の取り方と、先行部分・LF を含まない非空の終端行・末尾 LF の一意な分解を同値にする。固定原本3件の窓は [1145,1197)、[1148,1205)、[1145,1203)。観測器の窓は末尾 CRLF の CR を保持し、文書コメント本文の終端判断とは別。
- `inspect_original_exact` は任意の提出された観測について、元パスと元バイト列の一致、元バイトから算出した終端窓、その窓での構文木検査を合成。片側だけ変えた同長の原本や別パスは拒否する。一方、両方のコピーを同じ窓の別原本に置き換え、観測をそのまま載せると結果も同じという限界を証明し、原本同士の一致をパーサー由来の証拠と混同しない。

## I-134: 行制約の有限核のみ

- 供給済み occurrence key と barrier を保存する有限 RowFlow の符号化について、任意の元 valuation のモデル輸送を確認。全 slot を検証してから行制約を照合する証明書は、チェックされる元 valuation が存在することと同値。使われない slot でも不正 UTF-8 を拒否する。ソルバー対象外の形で供給済み解を照合可能なことは、解の生成を意味しない。
- `certificate_under_equal_members`：任意の有限問題と二つの全 slot 割当てで、完全な符号化 occurrence の所属が各 slot で両向きに一致するなら、証明書受理は同じ。並べ替えや完全重複の除去はできるが、同名の別由来、barrier の有無・内部順序は同一視しない。exact receipt は順序や個数も保存。
- ソースから key を作る本番 lowering、型としての仕様選択、実装統合はいずれも未確定。

## 再現と限界

- Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) と trust=0 / warningAsError の focused replay。標準公理以外なし。新規の宣言チェック 160 件、実行対照 149 件（内包される再実行は二重計上しない）。公開コミットから取得し直した全パケットを再実行し、公開ログとバイト一致。
- コマンドは各パケットの `bash replay-*.sh`（下表）および個別 Lean の `-j 1 --trust=0 -DwarningAsError=true`。全 `lake build`、最上位 Audit、`tools/verify-lean.sh` は常設指示どおり未実行。全体検証の PASS は主張しない。使用量枠は不明。
- 既存 Rust 比較器の source/runner と manifest の入力全21本（計23 Git blob）、統合版の crates tree と Cargo.lock を照合し、runner は bash -n 合格。不足していた Rust source blob 46 件を固定版から取得し、別のローカル checkout の対象範囲を原本と一致させた。既存比較器の runner は HEAD・crates tree・Cargo.lock・clean 状態と両 fixture manifest の検査を通過し、実行は `Cargo is not installed` で exit 127。実 Rust の同一 parse での owner/range 観測は未取得。既存依頼を再投稿していない。固定 integration の [CI](https://github.com/momota1029/yulang/actions/runs/47583327097/job/145872554436) では cargo fmt --check で停止し、後続の workspace 型検査は未実行、artifact もない。この Lean 結果を Rust / 全体ビルド / I-137・I-134 凍結とはみなさない。
- 実装・仕様・CI は変更していない。差分は再現パケット・検証ログ・報告と heartbeat のみ。終了時の対象ブランチと手順は固定参照で再照合した。

### 公開コミットと再現ログ（SHA-256）

- P1: [replay-extents.sh](https://github.com/momota1029/yulang/blob/421615e36d12b86b4cdfea7d77e706d45669c199/notes/design/i137-c666/replay-extents.sh) · [出力](https://github.com/momota1029/yulang/blob/421615e36d12b86b4cdfea7d77e706d45669c199/notes/handoff/dots-cycle-666-extent-replay.txt) · e20cb821a0e45cf644bed2c17500eb2025712c2e3e7083effdf43083201fe8b4
- P2: [replay-observation.sh](https://github.com/momota1029/yulang/blob/448a19e51a1625b5b5c0267e903475484aa0164b/notes/design/i137-c666/replay-observation.sh) · [出力](https://github.com/momota1029/yulang/blob/448a19e51a1625b5b5c0267e903475484aa0164b/notes/handoff/dots-cycle-666-observation-replay.txt) · 8e1048542af3e200d46291b8ed74308eec4f36f6d50609d3bd366111527d3687
- P3: [replay-flow.sh](https://github.com/momota1029/yulang/blob/65beb439b0bdd6896b75277e5538f29af37711d8/notes/design/i134-c666/replay-flow.sh) · [出力](https://github.com/momota1029/yulang/blob/65beb439b0bdd6896b75277e5538f29af37711d8/notes/handoff/dots-cycle-666-flow-replay.txt) · 7359f877787d5114d80b2c27c04bdba35cc36ef2d207ab7e844c0c86daa552b1
- P4: [replay-certificates.sh](https://github.com/momota1029/yulang/blob/bdbb28544c029475d8b228833eb53fd7cd8c51e2/notes/design/i137-c666/replay-certificates.sh) · [出力](https://github.com/momota1029/yulang/blob/bdbb28544c029475d8b228833eb53fd7cd8c51e2/notes/handoff/dots-cycle-666-cert-replay.txt) · d8fef69acb867b27e48002272e4285cb784a714c7c249fb8462170d001c763c1
- P5: [replay-doc-owner.sh](https://github.com/momota1029/yulang/blob/99c0caf8d1820287b5da30c95c07e1ffce3c3483/notes/design/i137-c666/replay-doc-owner.sh) · [出力](https://github.com/momota1029/yulang/blob/99c0caf8d1820287b5da30c95c07e1ffce3c3483/notes/handoff/dots-cycle-666-doc-replay.txt) · 958bb489c0c1d282395ffe8669323c2e9f98599588023958445e3ee1bc259a8d
- P6: [replay-doc-offset.sh](https://github.com/momota1029/yulang/blob/2775d3dc5b06c147756de228994034236a892390/notes/design/i137-c666/replay-doc-offset.sh) · [出力](https://github.com/momota1029/yulang/blob/2775d3dc5b06c147756de228994034236a892390/notes/handoff/dots-cycle-666-offset-replay.txt) · 6e6ceecef0067e7c99de386ed928b0b77f4d26ed5bfb66c9f5ef34220b8d4a47
- P7: [replay-native-doc.sh](https://github.com/momota1029/yulang/blob/7f9885e92d6bab9be258ffa6e65bd9f4b9adb787/notes/design/i137-c666/replay-native-doc.sh) · [出力](https://github.com/momota1029/yulang/blob/7f9885e92d6bab9be258ffa6e65bd9f4b9adb787/notes/handoff/dots-cycle-666-native-replay.txt) · e38096a71b3792132a64d41028546015d4c1a2658973db87b41ffe1789762a57
- P8: [replay-native-line.sh](https://github.com/momota1029/yulang/blob/673adaeadd36eae282b5d8d4beb41e0d327d4afd/notes/design/i137-c666/replay-native-line.sh) · [出力](https://github.com/momota1029/yulang/blob/673adaeadd36eae282b5d8d4beb41e0d327d4afd/notes/handoff/dots-cycle-666-native-line-replay.txt) · 817c7cda2dca6c578afa8305d1dfa1a56cb2bb2d74abbee782b910b449f1aebd
- P9: [replay-block-close.sh](https://github.com/momota1029/yulang/blob/1b82e28e5eabdee6eda22e5c7a6b90f7ff452144/notes/design/i137-c666/replay-block-close.sh) · [出力](https://github.com/momota1029/yulang/blob/1b82e28e5eabdee6eda22e5c7a6b90f7ff452144/notes/handoff/dots-cycle-666-block-close-replay.txt) · 33206e18e7689e186e5edf7a09601243000dfcb152b4f906394517c3112b4c47
- P10: [replay-certificate-sets.sh](https://github.com/momota1029/yulang/blob/96146ad86e2ff37e2787f709d2b7ceb43b2d08b6/notes/design/i134-c666/replay-certificate-sets.sh) · [出力](https://github.com/momota1029/yulang/blob/96146ad86e2ff37e2787f709d2b7ceb43b2d08b6/notes/handoff/dots-cycle-666-certificate-set-replay.txt) · 995f5527d02fcc135e6b6db8e5c5a46ff5a74f49fb9958c8827599e8bfbb32f4
- P11: [replay-occurrence-coordinates.sh](https://github.com/momota1029/yulang/blob/b2b33b772b4aa879f97cc7250656f1ffded7ecc5/notes/design/i137-c666/replay-occurrence-coordinates.sh) · [出力](https://github.com/momota1029/yulang/blob/b2b33b772b4aa879f97cc7250656f1ffded7ecc5/notes/handoff/dots-cycle-666-occurrence-coordinates-replay.txt) · d5bc0506efbadc47a405e15c317e04d870d497bab172b05c3b9a380cf8e1198b
- P12: [replay-root-ordinals.sh](https://github.com/momota1029/yulang/blob/49174744cf5042ab3ea029ab6fd603213eaebf25/notes/design/i137-c666/replay-root-ordinals.sh) · [出力](https://github.com/momota1029/yulang/blob/49174744cf5042ab3ea029ab6fd603213eaebf25/notes/handoff/dots-cycle-666-root-ordinals-replay.txt) · 3b7b0da516b1deb20732862a4abb6334e57d7e12c62f84107c5d067ca53806e8
- P13: [replay-root-selection.sh](https://github.com/momota1029/yulang/blob/686579e2ec2913d05423387f8b9709ba705d8bb7/notes/design/i137-c666/replay-root-selection.sh) · [出力](https://github.com/momota1029/yulang/blob/686579e2ec2913d05423387f8b9709ba705d8bb7/notes/handoff/dots-cycle-666-root-selection-replay.txt) · 0a3c1d36f524c5b949755e146b1c850db33472fac7dede45c6945df343ca7da5
- P14: [replay-owner-shape.sh](https://github.com/momota1029/yulang/blob/047003746de6538a75fe0e71dd1ec97418a1dac6/notes/design/i137-c666/replay-owner-shape.sh) · [出力](https://github.com/momota1029/yulang/blob/047003746de6538a75fe0e71dd1ec97418a1dac6/notes/handoff/dots-cycle-666-owner-shape-replay.txt) · f2a99374fce7c871246955e44df17405feb0700c9b60829ea3a7b097cf497236
- P15: [replay-held-root.sh](https://github.com/momota1029/yulang/blob/ad594e78245b705fd0128346e97c86e55a6095c0/notes/design/i137-c666/replay-held-root.sh) · [出力](https://github.com/momota1029/yulang/blob/ad594e78245b705fd0128346e97c86e55a6095c0/notes/handoff/dots-cycle-666-held-root-replay.txt) · e6f4ecf40c2778103ae81bad0bb6491896c254e4638c7e79aec5c04e87cdcb45
- P16: [replay-recovery-owner.sh](https://github.com/momota1029/yulang/blob/5d05078ada2b6a68e284660984512ce1cac26a52/notes/design/i137-c666/replay-recovery-owner.sh) · [出力](https://github.com/momota1029/yulang/blob/5d05078ada2b6a68e284660984512ce1cac26a52/notes/handoff/dots-cycle-666-recovery-owner-replay.txt) · d6177244f5ba950959a2b66a0bc2c4597342abb53f2a2d1d19169882ce2966eb
- P17: [replay-terminal-window.sh](https://github.com/momota1029/yulang/blob/6f5ecebcb689c1221df02784009596d55096aed9/notes/design/i137-c666/replay-terminal-window.sh) · [出力](https://github.com/momota1029/yulang/blob/6f5ecebcb689c1221df02784009596d55096aed9/notes/handoff/dots-cycle-666-terminal-window-replay.txt) · f3e097fc43c999efb581aeda435792e36cd83680ed14274062ca25cf820c9a5e
- P18: [replay-original-window-guard.sh](https://github.com/momota1029/yulang/blob/2c672aad73c8d59de5b4e472b13c2407bb33ebb3/notes/design/i137-c666/replay-original-window-guard.sh) · [出力](https://github.com/momota1029/yulang/blob/2c672aad73c8d59de5b4e472b13c2407bb33ebb3/notes/handoff/dots-cycle-666-original-window-guard-replay.txt) · 88e4a24be00b8a2e8a9ad7632d1e6bc1f01d542d1a4cd5508dd03b3ae984e381

## 到達点と残り

- 同じ immutable parse の `Owner662` 結果、原本（open-block-comment・reserved-argument・extra-space 等）の本番比較、原本だけを入力とする両方向の最終命題はいずれも未達。I-137/I-134 は未固定、期限の作業周は計数しない。
- 既存の [同一 parse 照合依頼](../questions/2026-12-06-i137-c662-parser-observation.md) を再利用。新しい質問ノートなし。旧C651の読み方と固定リンクは既存 README に反映済み。
- 次は実 Rust 同一 parse の owner / raw ordinals / recovery を回収し、出現の guard の表を閉じる。I-134 の当面の候補はソース由来の row key 作成と有限核の間の橋。

基準: work/dots-main 46efcb4b62478b2e253fdbb31a85edb2458ec918. 参照: integration/m1-final 5000431825d0f1bb0aac32d4f765054f8a57eaa2; standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4; inbox e71ce35adfc49da94e4ee878afe78d43a328586c.
再現パケット計 103 パス（報告と heartbeat を除く）。手順の開始 2026-12-06T05:30:19.490Z、報告固定 2026-12-06T06:20:42.518Z、経過 50.38 分。
