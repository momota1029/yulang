# C627 / I-121 第1周: 一件の実 release から単一再帰の後続需要へ

**結果：固定命題の両方向を Lean で証明した。** K2 拒否も照合対象の正確な報告であり、role の選出成功とは数えない。I-116・C610・I-118・I-119・I-120 の固定命題・定理は変更していない。

## 固定と元の例

- [固定前の全欄・guard 照合表](../design/i121-c627-premise-inventory.md)。I-120 の独立監査は integration ab01fbb101f84d16b5359b6eef85d2bbb0da26c5 の監督メモで確認済み。I-121 自体の監督監査は未了。
- 固定は 307712bded8e6d117a16ad268b68583ffd56b491。新命題 `ScopedCanonicalRecursiveReleaseI121` の Git blob は `39a756f1763e9d737be2c925676b9cf48e7b4aba`。原本バイトと呼出し位置だけから lowering し、報告・配線は最後に比較する。候補・model・成功印・K2 証明書を前提にしない。
- C594 の `[loop 0].label ()` / `[loop 0].keep ()` は、単に C626 の後に置くと数字リテラルが独立しており release を使わない。今回は同じ直接再帰を `my loop(n: rose) = {next: loop n}` として、実際に書き出した `prepared` を `[loop prepared]` から読む。[label の原本](verification/c627/label-after-release.yu) 1138 バイトと [keep の原本](verification/c627/keep-after-release.yu) 1137 バイトは同じ宣言・producer を共有する。

## 証明したこと

- `scoped_recursive_release_forward`（完全性）：正準な任意の原本と独立な元規則の証拠から、正確で受理される報告・配線を作る。後続が `label` 型の where に降りる場合は K2 拒否、`keep` 型で単に捕捉する場合は唯一の選出を照合する。
- `scoped_recursive_release_reverse`（健全性）：受理から原本の字句、選出前の全候補、実二子リテラルと親本体、書き込み、再帰の型注釈と実引数、実 where と outcome を復元する。独立な元規則を戻した後に、決定性で wire 全体を照合。集約は `scoped_canonical_recursive_release_holds627`。
- 実 write 101 / 130 / 100 を適用し、現 issuer 18/10・grant phase 1・実引数の UTF-8 [1119,1127) を生産した後に、普通の等式で空の番地へ読み直す。新しい正則主要解は既存の §10.21 の solver に実際に渡す。元の生の辺は RHS ≤ return の (69,68) と、本物の適用に由来する item = return の (68,79)、(79,68)。RHS の逆辺を作らず、片向きだけから alias しない。
- 新しく解いた二つの層から、同じと証明した正則観測を spec §6 末の決定どおり最小の reachable graph にまとめる。外側の list 根 78 へ戻る辺はなく、実 item 79 が読む正準の根 68 には、元の `next` 一辺 68→68 がある。where owner 14・ordinal 0・[858,887) にだけこの根が現れる。`keep` は同じ再帰型を捕まえるが item を調べない。K2 は候補の選択や曖昧性より前。
- `k2_readings_agree_on_the_fresh_principal_fragment` と `accepted_original_does_not_choose_between_k2_readings`：例二つに限らず、この断片の任意の正準原本・位置について、fresh に求解した正則**主要**グラフの実端点と辺が固定される。従ってモデルごとの戻りと共通の一本の結果が一致する。生の制約を満たすだけの `any` モデルや別断片には広げず、K2 の全体的な読みを選んでいない。

## 実ファイルと対照

`fixed_target_applies_to_both_byte_examples` で両原本の全前提を示して固定命題そのものを適用。実ファイルをバイトで読み込む [検証](verification/c627/Replay627.lean) でも、`label` は現 graph の K2 拒否、`keep` は選出。そのほか、別名の実再帰 field、二候補でも K2 優先、型注釈違いと別引数を試した。偽辺、空経路、実辺でも別位置、別 ordinal、旧 graph、別 owner、別 issuer、番地、片向き制約、旧 grant、偽完了印、graph 消去、偽選出、`keep` への経路挿入をすべて拒否。計28実行検査。報告の一点を変えた検査も、正しい全報告以外は通らないという Lean の決定性補題で支えている。

## 検証・範囲

- コード固定先端 `a7e696bc5b28255f3f32ca1fcff6ca7764ba70cf`、集約追記 `5db0289ac8e8e02550605e3e3a135a21037596ac`。公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`-j 1 --trust=0 -DwarningAsError=true`。焦点15モジュール、24公理確認、実ファイル28検査。公理は `propext`、`Classical.choice`、`Quot.sound` の範囲。新しい公理、`sorry`、`native_decide` は使用していない。
- 固定公開先からコード・監査・実ファイル19件をバイト比較し、別の出力場所で焦点モジュールを再構築。前段 C583 等の今回取得した25ソースは integration と作業枝で blob 一致、既存依存の検証済み出力は読み取り専用で使用。[公開後の厳格検証ログ](verification/c627/readback-replay.txt)。
- root の import と監査登録は追記のみ。全体の `lake build` と `verify-lean.sh`、Rust parser、Yulang2 実機は実行していない。一般の str 本体・複数 release・安定化・projection/default・入力一般化・実行時停止・独立査読は扱っていない。使用量枠は不明。

両方向は期限前に閉じたので、I-121 §10 どおり次の指示を待つ。

開始 2026-12-04T07:35:07.453244+00:00、完了心拍 2026-12-04T07:56:59.680Z（21.87 分）。
