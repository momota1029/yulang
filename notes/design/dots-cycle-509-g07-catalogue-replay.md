# G07: 実子の順序つき tree replay の範囲

遅延案と同状態の両案は実際の selected tree に依存する。ここでは
元の q を添字に持つ、検証済み local event の表が与えられた場合の
有限 replay だけを構成する。データ側は表の物理 slot と ordered forest
のみ。子の demand・位置・出力は表の元 event が作るので wire に任せない。
全原 event を表そのものから発見したとはみなさない。
