# I-111 S1 第二周：変えない契約へ元番地から tape を構築

固定 [C573 S1](dots-cycle-573-s1-original-tape.md) をそのまま使う。対象は Lean の C570 located File から、文・子・元候補・全字句参照・LF gap を作る一般の計算。parser や型付け、選出を先に要求しない。

1. **文・子**: f.statements の map と zipIdx を元番地とする。top は shell と元 slice。子はその owner の文法で書かれた部位だけを span と payload から取り出す。独立の OriginalPieceAt の同値を各文の形と SpanScope から証明する。子の全順序（owner と site rank）は被覆とは別。
2. **registry・decoder**: 候補リストは元 registryOrigins を絞らず元 statement 番号に投影。C573 補助証明にならい、元番地での top lookup と子の被覆から全 located 構文を復元する。registry ordinal と文番号を同一視しない。
3. **参照**: owner、列挙順の種別、target を元 statement の有界位置から列挙し、同じ元文法の決定可能判定で濾過。各構文ケースごとの独立 OriginalLink と同値、範囲、順序の保存を分ける。同名 method は二つの元 role を残し、型で選ばない。
4. **byte gap**: f の文の begin/end と全 byte 数から全 gap を復元。空の prefix と suffix も一行ずつ。SpanScope と TextScope の隣接条件を独立に使い、連結した extract が前の byte 並びに戻ることを示す。
5. **合成**: 一つの汎用関数を frozen SurfaceS1Goal573 に代入し、上記すべてを証明できたときだけ閉じる。例や fallback table は入力としない。第二周で閉じない場合は検証できた部品を独立に残し、残りの名前と範囲を報告する。

## 第二周の実装結果

`Emit574.frozen_surface_S1_goal : SurfaceS1Goal573` は、実行可能な一つの `emit` と、任意の元 File・実 call に対する全フィールドの証明を与える。出力を前提にせず、元 AST と元 bytes から作る。links は最大 `8n²` の元番地の組を安定濾過し、独立述語 `OriginalLink` と全件で照合する。scope が保証する元 span と LF 区間を元ファイルの切り出しに使い、空 gap も保持。C573 で検査した decoder 分解を再利用して全構文の読戻しを示した。これは任意の生 bytes の parser や S2 型付け・選出の証明ではない。

## 同じ独立条件を使う候補 tape の検査

`checkSourceTape f q t` は、元の SyntaxScope と実 call の位置を確かめ、再計算した tape と全表を比較する一つの Bool。独立な ExactTape の一意性を使い、true と「元 File に実 call があり、t が exact」が同値と証明した。正しい seed は通る。同じ範囲の子 bytes だけを置換、子一行の複製、where role の行き先の変更、元 call ではない番号は落ちる。型付けの判定器ではない。[主監査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle574I111S1Emitter.lean)、[反例の実行検査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle574I111S1ReplayCheck.lean)、[次段境界](dots-cycle-574-s2-handoff-guard.md)。
