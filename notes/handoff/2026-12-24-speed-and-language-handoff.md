# 高速化と言語の不足分の引き継ぎ（2026-12-24）

Codex の利用上限で作業が途中で止まったため、残りをここに置く。
公開済みの内容は [preview.16](../../.github/release-notes/v0.2.0-preview.16.md) と
[preview.17](../../.github/release-notes/v0.2.0-preview.17.md) のリリースノート、
時間の測定は [loops.md](../verification/2026-12-24-language-coverage/loops.md) を参照。

## 途中で止まった二件

### HTTP クライアント

枝 `work/native-exchange-20261224`（`8ec038719d`、手元のみ、未公開）に通信部分がある。
`script/host/system/http.rs` は GET と POST、HTTPS の証明書、転送しない 3xx、
本文とヘッダーの上限、全体の期限を扱い、ローカル試験 6 件が通った。
Yulang から呼ぶ公開関数はまだない。`ureq` と `rustls` の依存だけが先に増えるので、
`main` には入れていない。契約は [native-requests](../design/2026-12-24-native-requests.md) の HTTP の節にある。

次に決めるのはヘッダーの値の型。通信部分は `Vec<u8>` で返すが、公開する型を
`str` にするかバイト列にするかは未定（要確認）。決まれば `std::io::process` と同じ形で操作を足せる。

### 協調スケジューラの別の書き方

[23_cooperative.yu](../../examples/23_cooperative.yu) の形は動く。次の二つは止まる。
どちらも誤った値は返さず、実行前にエラーになる。

1. 捕捉した継続を、別の継続と一緒に自分へ渡す形は `Unsupported(MlArgument)`。

   ```yu
   act task:
       our pause: () -> ()
   my first () =
       say "A1"
       task::pause ()
       say "A2"
   my second () =
       say "B1"
       task::pause ()
       say "B2"
   my drain (work:[task] _) = catch work:
       task::pause (), k -> drain: k ()
       done -> done
   my alternate a b = catch (a ()):
       task::pause (), k -> alternate b k
       _ -> drain: b ()
   alternate first second
   ```

2. 列から取り出した継続を再開しながら、今の継続 `k` を列の末尾に残す腕は
   `InconsistentTypes`。`dispatch(job false, rest + [k])` のように書いたとき。
   `effects/queue.rs` の列を分ける処理（`split_shots`）が、今の継続を `_` で捨てる腕だけを
   受け付けることが原因と見られる。修正は未着手。

どちらも継続の意味は [§5](../../spec/05-effects.md) で確定済みで、新しい意味論の決定は要らない見込み。

## まだ手を付けていないもの

- 標準入力とディレクトリ一覧の API。値がないことの表し方と名前順は
  [native-requests](../design/2026-12-24-native-requests.md) に書いてある。
- `say` で JSON の `value` を直接表示すること。`Unsupported(FieldTail)` で止まり、
  ヒントがフィールドの選択を指すので分かりにくい。`stringify` を通せば表示できる。
- 二分再帰の本体の機械語への変換。`fib 30` と Python の差は 1 割未満。
- パッケージ管理、スレッド、非同期の入出力。

## 確認の範囲

preview.16 に入れた高階型の列挙型（`6f517aef03`）は、`fmt`、`check-graph`、
`check --workspace`、既定のスタックでの関連 993 件、構成全体の試験、フォントを使う試験、
Lean の `--wfail` ビルドと公理の監査を通した。Lean の `payload` が扱うのは
一つの代入と構成子の選択の順序だけで、Rust の解法との対応は証明していない。
