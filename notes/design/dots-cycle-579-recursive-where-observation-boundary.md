# C579 | 同じ where 位置でも、子の型観測は異なる

- `[seed::one].show_pack ()` と `[loop 0].show_pack ()` は同じ名目引数位置を持つ。元 root raw ordinal 0、receiver slot 42、実 item slot 43、親 registry 2 / source 6 / role 21、where span [269,287)、binder key 22、child [10,0] / ShowAtom。これは候補の適合・不適合でも旧 `AuthoredInputEvent561` でもない。
- seed の最初の item equation は raw 1 の enum source 0（nominal key 16、引数なし）。一方 loop の実 prefix は raw 1 が別の record RHS equation（slot 37）。境界は 37→36、36↔43。実 prefix の普通の `Bound` は {36,43} から出ず、二方向の `Alias` も出ない。任意の普通の head tag は slot 43 から観測できない。同じ lexical receipt だけを読む関数では、この二本について普通の shallow readiness を判別できない。これは第三のソースの拒否ではない。
- 同じ raw equation 列と三つの元の向きが保たれる場合、slot 43 で record `next` が shallow-readable になることは、ordinary の逆向き bound 36→37 と同値。逆向きはこの実 prefix には無い。勝手に足さず、もし §10.21 で recursive head を出すなら、bound の一辺から型の等号を作るのでなく独立な求解の証拠を使う。
- 次の固定命題の閉鎖のため、まず C576 の正確な prefix と C578 の exact stage を入力時に得て、raw 0 の exact argument と `matches_role_exact` を用い、同じ registry ordinal の同じ元 where を両方向で辿る。固定命題に含まれない duplicate-free / order は独立な補助定理で保持する。
- その後の C561 gate は独立。C456 は nullary にも legacy nominal 解釈を要求するのに、C577 の exact static snapshot は unclassified。実 enum 行を mode-erased semantic witness にしない。別に正当化した typed snapshot が既存 compiler を満たすか、または物理的な `.nominal key []` の観測を独立な read モードにして C561 との意味・位置の橋を証明するかを切り分ける。前者の構築を済ませたとは数えない。後者でも origin と certified condition は別証明である。
- 参照: [C570 の段分け](dots-cycle-570-surface-a1-fixed-goal.md) S3/S4、[spec 4.5](../../spec/04-types.md) の enum、[6.3–6.4](../../spec/06-roles.md) の where と選出、[10.21](../../spec/10-inference-core.md) の正則再帰型。候補 mark、K2、C561 全 stage/ledger、最終 A は未完。

## 二つの検査結果

- `Operand579` は lexical enum owner と raw ordinal 1 を二重に照合する。実 lower が出したすべてのこの形の enum 値について、同じ ordinal の元タグ `.enumItem i` と `.nominal (key i) []` の普通の式が一致する。seed の実 where と実 enum 入口は slot 43 を共有し、証人はそれぞれ raw 0 / raw 1 にある。raw 1 に別の行を置き、正しい式を raw 2 に移しても探索し直さない。また既存の純構造 `OriginProbe502` の名目位置に渡せるが、G06 の record-tail reader の成功や C561 input を与えない。
- `Model579` はまったく同じ実 loop の ordinary rows を満たす二つの解を full nominal carrier の意味で作る。一つは return/item が `any`、RHS が `{next:any}`。もう一つは一状態の有限記述で表した正則 `T={next:T}`。後者は全観察深さで展開と同値になり、前者と後者を深さ 0 の record 観測が区別する。生成済みの制約だけでは item と RHS の等しさやひとつの head を強制しない。principal scheme の選択・実装や K2 の判定にこの二例を流し込まない。
- `provisionalChildRequest` は同じ source の seed にある既存の C578 の元 frame の子と一致する（その照合は C578 の reference stage を使う）。二つの実 where rival は、同じ子 request に射影されるが、親の registry ordinal と clause span が違う。子 request 自体を親の provenance key として deduplicate しない。
