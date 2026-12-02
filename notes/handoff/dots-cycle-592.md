# C592 | 同じ元 Tape で選出と名前束縛を照合する

統合の I-114 は ACTIVE。I-111 案1の既存 Scope に限る。C591 の実バイト照合に、
呼出し・選出実装・書かれた where が参照する元の文番号とリンク種別を重ねた。
文番号・実装表の序数・型の物理スロットを取り違えない。既存の構文、凍結目標、
選出器、正則求解、C561・G20/G21・signed・Rust は変更しない。

## 元のリンク一覧と、実行結果で確認できないこと

- `every_fiber_has_exact_written_targets` と `lexical_targets_are_strictly_ordered`。
  任意の既存 ExactTape と元の owner・site に対し、そこから取った target の
  メンバーは独立な元 File の `OriginalLink` と同値で、番号は厳密増加する。
  method/receiver、impl の role/enum head、where の role/binder、再帰の
  self callee/argument の全部で、元の宣言から両向きに確認した。
- `real_prefix_has_its_ordered_frontier_and_receiver_link`。Scope と元 Call から、
  S1/S2 は同じ実 Tape を用い、Tape の method 一覧は typed prefix の元文番号
  の全順序と一致し、item の求めた元宣言に実リンクがある。実 Seed / Keep を適用。
  method 名を共有する既存対照では `[5,9]` の両方を保つが、rootRole は none。
  完全な候補一覧と一つの選出を分けた。
- `link_field_check_is_exact`。元 File と任意の Tape について、新しい監査用 Bool
  は**リンク欄だけ**が元の全リンクを順序通り持つとき、かつそのときだけ真。
  この Bool は旧 checker・lowerer に組み込んでいない。
  実 Seed の where binder を消す、または target を 6（自身）から 5（正しい
  method role だが違う site）へ付け替えると監査は false。S2/S3 はどちらも
  成功し同じ値を返す。実行結果が同じであることを由来の証明に使えない。

## 正の選出の実依存と、触らない where

- `original_positive_file_gate_supplies_the_joint_lexical_replay`。任意の元 File
  と呼出し番号・source report/wire で既存の正の File 入口が真なら、同じ実
  emitted Tape が S2 と S3 を動かし、checked link field、実字句と選出の
  全依存を持つ。where があるとき、その同じ親の実装序数・文番号・span を持つ
  stage seed、親の self binder、書かれた役割、および選出した子の実装が指す
  同じ role と読み取った enum を結ぶ。呼出し手から候補表やモデルは受け取らない。
- 実 Seed の呼出し 10 は method 宣言 5、enum 0。選出親の文 6（実装表では 2）
  は where role 2 と binder 6、選出子の文 3（表では 0）は role 2 と nominal head 0。
  実 Keep は以前の binder 9（self links も 9）、選出根の文 8 には where なし。
  実 Seed / Keep を上の全命題に適用した。
- `selected_link_receipt_only_reads_the_listed_fibers`。正の報告とその item に
  対応する指定の address 一覧で二つの Tape が一致すれば、当該選出のリンク証拠は
  同値。実 Keep で別実装の where 6→2 だけを抜いても Keep の証拠と S2/S3 の
  成功値は不変。完全な ExactTape と新しい全リンク監査は失敗する。

## I-114 の実 ShowPack と境界

- `actually_reached_root_routing_probe_in_joint_replay_has_same_original_links`。
  既存の正則求解・実ルーターの同じ replay が返した任意の reachedK2 probe を、
  実 stage の where seed とその元 role/binder/receiver に結び、物理的な始点と
  終点の相違を保つ。どのリンクを追加で見るかを設計し直したわけではない。
  元の recursive ShowPack の実ルーターは実装表序数 2 の一件を返すことを個別に
  証明し、この証拠を適用。物理 item は 43、戻り先は 36 のまま。
- `same_actual_k2_sites_survive_the_link_field_erasure_but_authentication_does_not`。
  既存の求解・scan・ルーターは記録済みリンク欄自体を読まない。実 ShowPack で
  binder の記録を消しても同じ到達先を含む成功したルーター出力、全リンク監査は
  false。前提として他の Tape フィールドを固定した比較で、外部から差し替えた
  Tape を既存 File 入口が受理するとは述べていない。その入口は元 File から再生成する。

## 未確認と次の候補

一般 Rust CST、回復構文、G20/G21 や C561 全域、関連型出力、一般 K2、監督統合は
未確認。次は同じ scoped fragment で、外部 CST と比べる場合の role/binder の
独立な source event 列を先に固定するか、完全リンク監査を含む証拠パッケージの
合成を小さく切る。現行ソース入口・設計のどちらにも勝手に差分を入れない。

統合の §§6.1–6.3（role・impl・where）と §10.21（正則求解）を確認した。
旧 Y2 の X1 は where 宣言の受理を示したが、標準 list 実行との同一性は未確認。
X8/X9 は旧 dump に正則 μ が出ておらず、旧 Y2 と K2 の同値の証拠にはしていない。
本周は照合した文書以外の Y2 挙動を再測定していない。

## 検証・公開

- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`lean -j 1 --trust=0 -DwarningAsError=true`。C591 の work 基点 `c20cf5bf4d53ce5b82cf9fde8001bc8f4de53f1c`、Lean tree `12f208088fb73d3c03619b7172679bc26847105a` を GitHub と照合。必要な 4,834 source blobs の選択閉包を hash で確認。4,692 cache 参照、142 strict rebuild は exit 0（当初の 141 に実 ShowPack の静的旗 1 を追加）。閉包 SHA-256 `ac293af02cf1233d4437bee56c1d52efb0bce6e8aaa74d0b5f0bd4b23e3eed29`。
- 19 モジュールと専用監査 2 本、48 + 20 公理照会。標準の propext / Classical.choice / Quot.sound のみ。公開 stage の各 Lean を再取得して別 module root で厳格再コンパイルし、両監査の出力はバイト一致。選択した上流 16 も GitHub の原文を再取得して別 root でコンパイル。当初同時実行の二つがメモリ停止 137、直列にして回復。4 fixture の別簡易テキスト読取による 25 lexical fibers も一致（Lean 証明・Rust parser の代用ではない）。
- 中間公開 `24bfca90d57a75b6da0b8647153f5762072ba3fd` [監査全文 1](verification/dots-cycle-592-part1.txt) `fae9ecad08d489ada2f849c88d31a6119eb9128c45745ca55f97b174d3c4008b`、`2de8c0cb823a8009e10f5d737b7d8e2bd4a5dabd` [監査全文 2](verification/dots-cycle-592-part2.txt) `0471ee1f88163da93a8c8b4120926170c30604ccbab2f1f42c99bda343dc461e`。既存 Lean への差分は集約 import の追記だけ。公開先は `work/dots-main` のみ、差分 28 paths（心拍 2 本を含む）。封印 50.01 分。使用量枠は不明。全 Lake、verify-lean.sh、Rust、Y2 は実行していない。新しい K2 規則や supervisor integration は主張しない。
