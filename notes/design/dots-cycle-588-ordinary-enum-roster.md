# C588 | 元 File に戻る enum report / wire の全項目検査

固定命題 ScopedEnumPositiveWireGoal587 の maker は File と occurrence だけを入力とし、同一 Tape の実 S2/S3 と enum roster を順につなぐ。実際に選ばれた slot から親・子の元本文と一つの finite wire を生成する。独立の Selects / Ids / ReadsProblem / ReadsMarks を別々に証明し、同じ maker を再実行する検査器は C586 の全項目比較を使う。元 where span、子位置、本体、子候補列、元 raw 座標を変更しても通るという検査にならないことを、実 seed と対照で確認する。最終 C570 合成の完成や signed/dynamic/legacy trace の検証はこの段に混ぜない。

## 固定 C570 合成の設計
元の surface lower は正の選出に依存しない。Scope を確認し、実 File→Tape→S2/S3→一意な元 method から Packet を組む。元 File の call operand で二つの既存明示入口（enum、再帰）に分岐する。報告を渡す前に lower が返した Packet と、枝が実際に組んだ Packet が同一であることを、Tape と各演算段の関数性から示す。C570 の source 健全性が量化するのはその実 lower が返した Packet であって、任意に作られた FullProblem の認証ではない。旧 legacy/legacy の分岐は定義どおり、混じった組は false のまま。K2 の有無や一般的な型エラーを C570 の「正の report がない」と同一視しない。
