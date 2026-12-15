# cycle 559: C485 の G04Entry を変更せず目標に固定

I-109 の順に有限 GD₁ の次へ進み、[既存の `Producer479.G04Entry : Prop`](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G04Entry485.lean) をそのまま固定した。blob `4d64aef638d0c54b039f27f90a5bc193a667fe3a`。新しい定義や定理は追加せず、**G04Entry は未証明（固定周、1 / 3）**。任意の元 FullProblem・既存 CheckedTable に対する同一チェックの五条件を [固定ノート](../design/dots-cycle-559-g04-entry-target.md) に照合した。

- 旧同士は全入力で `check_full_flat` と同値、混在タグは両向きとも false。signed は同じ元位置での独立 `TypedInput`・外から与えた exact な prior・忠実な wire・全実引数根の条件・同一 report を反映する。逆向きの有限 wire の存在と、受理時の終端 bit・実経路・同じ全 `FitsFull` における元の Walk も目標に含む。
- C480 の有資格 event からの有限 wire 単体の存在と、C482 の全根 checkpoint の再現は既存結果。全入口や実行版の完成とは数えない。残る中心は signed 受付から、元の source／completed release を保持した独立 event と同一 report を得る方向。release の元 phase と実 grant、source の元 Read、実引数リスト全部は別々に確認する。既存の C484 の同一 report・異なる出所の対照を維持する。
- 次周は最新 inbox を読み直し、指示が同じなら C560（2 / 3）。固定条件を変えず、`G04Entry` の signed 反映と有限 wire 側を扱う。C561 報告が通常の期限。I-108 の新端点グラフや SourceLedger 生成、G07 以降、G20/G21 は今回開始しない。

## 照合

- 実開始 `2026-12-01T11:31:51.858Z`。integration `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714` の常設 blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4` と inbox `36b2494192f2ea370f261d712f02599f9d6f04dd` を取得。I-109、全面 STOP なし、C558 の完了を確認。開始心拍 `5f2e8e97ea9c5d084c29582d9d2f3a67de808b98`。
- GitHub の固定参照・tree・file を照合。C485 凍結点、現 integration、現 work の目標ソースの blob と本文が一致。集約 import が既にあり、既存の定義 Audit は本体を証明するものではないことを確認。直接依存、C480／C482／C484／C507 の関連宣言を原文で確認した。Lean 追加・変更・削除は 0、設計 1・報告 1・心拍だけ。設計の最初の公開 `8da653e3ebfb1deb4e4555ff7b7fcd054ac283ca`。
- 検証はソースと Git の照合。新しい証明、コマンドでの Lean 再コンパイル、全体 Lake、全体ゲート、実機は未実行。今回は固定と既存範囲の照合に限定され、証明や次段へ進まないため `3` 分台で終了。使用量は不明。
