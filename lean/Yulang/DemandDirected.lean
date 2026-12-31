import Yulang.DemandResolve

/-!
# Recognizing supplies with a least computation under monomorphic binders

A positive answer needs no type information about the initial parameter,
and no assumption on the rest of the environment. A marked local is known
to be an arrow, as for the continuation in a handler. Its domain and range
can still depend on the initial parameter. The conditional least witness
orders both the result type and the signed row.
-/
namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M

/-- The list covers a known monomorphic prefix. A true entry additionally
guarantees an arrow head. No claim is made about the remaining slots. -/
def directedAt : List Bool → Expr Op K (Fin d) → Bool
  | ctx, .var i => ctx[i]?.isSome
  | _, .lit _ | _, .emptyRecord => true
  | ctx, .pair x y | ctx, .fst (.pair x y) | ctx, .snd (.pair x y) =>
    directedAt ctx x && directedAt ctx y
  | ctx, .variant _ x | ctx, .request _ x | ctx, .boundary _ x => directedAt ctx x
  | ctx, .branch g x y => directedAt ctx g && directedAt ctx x && directedAt ctx y
  | ctx, .letE x body | ctx, .app (.lam body) x =>
    directedAt ctx x && directedAt (false :: ctx) body
  | ctx, .app (.var i) _ => ctx[i]?.getD false
  | ctx, .handler _ x y n =>
    directedAt ctx x && directedAt (false :: ctx) y && directedAt (false :: true :: ctx) n
  | _, _ => false

def directedBody : Expr Op K (Fin d) → Bool := directedAt [false]

def MonoPrefix (ctx : List Bool) (Γ : List (Binding M Op K (Fin d))) : Prop :=
  ∀ (i : Nat) (flag : Bool), ctx[i]? = some flag → ∃ a : C, Γ[i]? = some (.mono a) ∧
    (flag = true → ∃ p q : C, a.1 = Comp.arrow M p q)

variable {Γ : List (Binding (model d K) Op K (Fin d))} {ctx : List Bool}

theorem MonoPrefix.push (known : MonoPrefix ctx Γ) (a : C) :
    MonoPrefix (false :: ctx) (.mono a :: Γ) := by
  rintro (_ | i) flag h
  · simp at h
    exact ⟨a, rfl, by simp [h]⟩
  · exact known i flag h

theorem MonoPrefix.arrow (known : MonoPrefix ctx Γ) (p q : C) :
    MonoPrefix (true :: ctx) (.mono (Comp.pure M (Comp.arrow M p q)) :: Γ) := by
  rintro (_ | i) flag h
  · exact ⟨_, rfl, fun _ => ⟨p,q,rfl⟩⟩
  · exact known i flag h

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {x y z g body : Expr Op K (Fin d)} {a b c : Comp (model d K)}

def HasLeast (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d)))
    (x : Expr Op K (Fin d)) : Prop :=
  ∀ {a}, Typing M V s Γ x a →
    ∃ p, Typing M V s Γ x p ∧ ∀ {b}, Typing M V s Γ x b → Comp.le M p b

private theorem mono_iff {i : Nat} (get : Γ[i]? = some (.mono a)) :
    Typing M V s Γ (.var i) c ↔ Comp.le M a c := by
  constructor
  · intro h
    obtain ⟨b, hb, ok⟩ := (Typing.var_iff ..).mp h
    rw [get] at hb
    cases hb
    exact (BindingTyping.mono_iff ..).mp ok
  · exact fun h => .var get (.mono h)

private theorem least_call {i : Nat} (get : Γ[i]? = some (.mono a))
    (arrow : a.1 = Comp.arrow M b c) : HasLeast s Γ (.app (.var i) x) := by
  have exactCall (t : C) : Typing M V s Γ (.app (.var i) x) t →
      Typing M V s Γ x b ∧ Comp.le M (c.1, (M).join a.2 c.2) t := by
    intro ok
    obtain ⟨u, hf, hx⟩ := app_iff.mp ok
    obtain ⟨ty, row⟩ := (mono_iff get).mp hf
    rw [arrow] at ty
    obtain ⟨dom, cod⟩ := arrowBounds (p := b) (q := c) (a := u) (b := t) ty
    exact ⟨widen hx dom, cod.1, row_join_least row cod.2⟩
  intro t ok
  refine ⟨_, .app (a := b) (b := c) (ef := a.2) ((mono_iff get).mpr ?_)
    (exactCall t ok).1 ⟨.refl _, row_refl _⟩, fun h => (exactCall _ h).2⟩
  exact ⟨arrow ▸ .refl _, row_refl _⟩

private theorem least_pair (left : HasLeast s Γ x) (right : HasLeast s Γ y) :
    HasLeast s Γ (.pair x y) := by
  intro a h
  obtain ⟨_, _, hx, hy, _⟩ := pair_iff.mp h
  obtain ⟨p, hp, lp⟩ := left hx
  obtain ⟨q, hq, lq⟩ := right hy
  refine ⟨_, .pair hp hq ⟨.refl _, row_refl _⟩, ?_⟩
  intro b k
  obtain ⟨_, _, tx, ty, sub⟩ := pair_iff.mp k
  exact ⟨.trans (.pair (lp tx).1 (lq ty).1) sub, row_join_least (lp tx).2 (lq ty).2⟩

private theorem least_fst (left : HasLeast s Γ x) (right : HasLeast s Γ y) :
    HasLeast s Γ (.fst (.pair x y)) := by
  intro a h
  obtain ⟨hx, hy⟩ := direct_pair.mp (fst_iff.mp h)
  obtain ⟨p, hp, lp⟩ := left hx
  obtain ⟨q, hq, lq⟩ := right hy
  refine ⟨(p.1, (M).join p.2 q.2), .fst (.pair hp hq ⟨.refl _, row_refl _⟩)
    ⟨.refl _, row_refl _⟩, ?_⟩
  intro b k
  obtain ⟨tx, ty⟩ := direct_pair.mp (fst_iff.mp k)
  exact ⟨(lp tx).1, row_join_least (lp tx).2 (lq ty).2⟩

private theorem least_snd (left : HasLeast s Γ x) (right : HasLeast s Γ y) :
    HasLeast s Γ (.snd (.pair x y)) := by
  intro a h
  obtain ⟨hx, hy⟩ := direct_pair.mp (snd_iff.mp h)
  obtain ⟨p, hp, lp⟩ := left hx
  obtain ⟨q, hq, lq⟩ := right hy
  refine ⟨(q.1, (M).join p.2 q.2), .snd (.pair hp hq ⟨.refl _, row_refl _⟩)
    ⟨.refl _, row_refl _⟩, ?_⟩
  intro b k
  obtain ⟨tx, ty⟩ := direct_pair.mp (snd_iff.mp k)
  exact ⟨(lq ty).1, row_join_least (lp tx).2 (lq ty).2⟩

private theorem least_variant {l : Nat} (arg : HasLeast s Γ x) :
    HasLeast s Γ (.variant l x) := by
  intro a h
  obtain ⟨_, hx, _⟩ := variant_iff.mp h
  obtain ⟨p, hp, lp⟩ := arg hx
  refine ⟨_, .variant hp ⟨.refl _, row_refl _⟩, ?_⟩
  intro b k
  obtain ⟨_, tx, sub⟩ := variant_iff.mp k
  exact ⟨.trans (.variant (lp tx).1) sub, (lp tx).2⟩

private theorem least_request {op : Op} (arg : HasLeast s Γ x) :
    HasLeast s Γ (.request op x) := by
  intro a h
  obtain ⟨p, hp, lp⟩ := arg (request_iff.mp h).1
  refine ⟨((s op).output, (A).join p.2 ((A).join ((A).head (s op).key)
      (RowInference.keysRow A (s op).extra))),
    .request (er := p.2) (widen hp ⟨(lp (request_iff.mp h).1).1, row_refl _⟩)
    (.refl _) (row_refl _), ?_⟩
  intro b k
  obtain ⟨tx, out, row⟩ := request_iff.mp k
  exact ⟨out, row_join_least (lp tx).2 row⟩

private theorem least_boundary {b : RowInference.Boundary K (Fin d)} (arg : HasLeast s Γ x) :
    HasLeast s Γ (.boundary b x) := by
  intro _ h
  obtain ⟨_, hx, _, _⟩ := (Typing.boundary_iff ..).mp h
  obtain ⟨p, hp, lp⟩ := arg hx
  refine ⟨(p.1, b.row A p.2), .boundary hp (.refl _) (row_refl _), ?_⟩
  intro c k
  obtain ⟨_, tx, out, row⟩ := (Typing.boundary_iff ..).mp k
  refine ⟨.trans (lp tx).1 out, ?_⟩
  cases b <;> intro o mem <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem <;>
    exact row _ (List.mem_map_of_mem ((lp tx).2 u hu))

private theorem least_branch (guard : HasLeast s Γ g)
    (left : HasLeast s Γ x) (right : HasLeast s Γ y) : HasLeast s Γ (.branch g x y) := by
  intro a h
  obtain ⟨hg, hx, hy⟩ := branch_iff.mp h
  obtain ⟨r, hr, lr⟩ := guard hg
  obtain ⟨p, hp, lp⟩ := left hx
  obtain ⟨q, hq, lq⟩ := right hy
  refine ⟨_, .branch (eg := r.2) (widen hr ⟨(lr hg).1, row_refl _⟩) hp hq
    ⟨.refl _, row_refl _⟩, ?_⟩
  intro b k
  obtain ⟨tg, tx, ty⟩ := branch_iff.mp k
  exact ⟨.unionElim (lp tx).1 (lq ty).1,
    row_join_least (lr tg).2 (row_join_least (lp tx).2 (lq ty).2)⟩

/-- For a least right-hand side, even the independently instantiated
uses of a value can all be supplied by its least monomorphic result. -/
private theorem least_let (rhs : HasLeast s Γ x)
    (use : ∀ p, HasLeast s (.mono p :: Γ) body) :
    HasLeast s Γ (.letE x body) := by
  intro a h
  obtain ⟨t, ht⟩ : ∃ t, Typing M V s Γ x t := by
    cases h with
    | letValue _ decl _ => exact ⟨_, decl⟩
    | letComputed decl _ _ => exact ⟨_, decl⟩
  obtain ⟨p, hp, lp⟩ := rhs ht
  have atMin {b : C} (ok : Typing M V s Γ (.letE x body) b) :
      Typing M V s (.mono (Comp.pure M p.1) :: Γ) body b ∧ RowLe p.2 b.2 := by
    cases ok with
    | letComputed decl used le =>
      exact ⟨narrow_return (lp decl) (widen used ⟨le.1,
        fun o ho => le.2 o (row_join_right _ _ o ho)⟩),
        fun o ho => le.2 o (row_join_left _ _ o ((lp decl).2 o ho))⟩
    | letValue _ decl used =>
      refine ⟨?_, fun o ho => row_bottom _ o ((lp decl).2 o ho)⟩
      rw [← infer_exact, lookup_push, sat_push] at used ⊢
      obtain ⟨trace, path, env, demands⟩ := used
      refine ⟨trace, path, env, fun c hc => ?_⟩
      exact .mono ⟨(lp ((BindingTyping.poly_iff ..).mp (demands c hc)).1).1, row_bottom _⟩
  obtain ⟨q, hq, lq⟩ := use _ (atMin h).1
  refine ⟨_, .letComputed hp hq ⟨.refl _, row_refl _⟩, ?_⟩
  intro b k
  obtain ⟨use', row⟩ := atMin k
  exact ⟨(lq use').1, row_join_least row (lq use').2⟩

/-- An immediate lambda application binds the full computation. The
argument effects are paid only where the body demands them. -/
private theorem least_beta (arg : HasLeast s Γ x)
    (use : ∀ p, HasLeast s (.mono p :: Γ) body) :
    HasLeast s Γ (.app (.lam body) x) := by
  intro a h
  obtain ⟨_, _, hx⟩ := app_iff.mp h
  obtain ⟨p, hp, lp⟩ := arg hx
  have atMin {b : C} (ok : Typing M V s Γ (.app (.lam body) x) b) :
      Typing M V s (.mono p :: Γ) body b := by
    obtain ⟨u, hf, hu⟩ := app_iff.mp ok
    obtain ⟨v, w, hw, le⟩ := (Typing.lam_iff ..).mp hf
    obtain ⟨dom, cod⟩ := arrowBounds (p := v) (q := w) (a := u) (b := b) le.1
    have le' : Comp.le M p v :=
      ⟨.trans (lp hu).1 dom.1, fun o ho => dom.2 o ((lp hu).2 o ho)⟩
    have hb := widen hw cod
    rw [← infer_exact] at hb ⊢
    exact narrow_close le' hb
  obtain ⟨q, hq, lq⟩ := use _ (atMin h)
  exact ⟨q, app_iff.mpr ⟨p, .lam hq ⟨.refl _, row_bottom _⟩, hp⟩,
    fun k => lq (atMin k)⟩

private theorem least_handler {op : Op} (action : HasLeast s Γ x)
    (ret : ∀ p, HasLeast s (.mono p :: Γ) y)
    (arm : ∀ p q r, HasLeast s (.mono p :: .mono (Comp.pure M (Comp.arrow M q r)) :: Γ) z) :
    HasLeast s Γ (.handler op x y z) := by
  intro a h
  obtain ⟨_, hx, _⟩ := handler_iff.mp h
  obtain ⟨p, hp, lp⟩ := action hx
  have atMin {b : C} (ok : Typing M V s Γ (.handler op x y z) b) :
      Typing M V s (.mono (Comp.pure M p.1) :: Γ) y b ∧
      Typing M V s (.mono (Comp.pure M (s op).input) ::
        .mono (Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) p)) :: Γ) z b ∧
      RowLe ((A).residual [(s op).key] p.2) b.2 := by
    obtain ⟨_, tx, ty, tz, row⟩ := handler_iff.mp ok
    exact ⟨narrow_return (lp tx) ty, narrow_operation (lp tx) tz,
      fun o ho => row o (residual_mono _ (lp tx).2 o ho)⟩
  obtain ⟨hy, hz, _⟩ := atMin h
  obtain ⟨q, hq, lq⟩ := ret _ hy
  obtain ⟨r, hr, lr⟩ := arm _ _ _ hz
  refine ⟨(.union q.1 r.1, (A).join ((A).residual [(s op).key] p.2) ((A).join q.2 r.2)),
    .handler hp hq hr (.refl _) (row_refl _), ?_⟩
  intro b k
  obtain ⟨ty, tz, row⟩ := atMin k
  exact ⟨.unionElim (lq ty).1 (lr tz).1,
    row_join_least row (row_join_least (lq ty).2 (lr tz).2)⟩

theorem directedAt_least {e : Expr Op K (Fin d)}
    (known : MonoPrefix ctx Γ) (ok : directedAt ctx e = true) : HasLeast s Γ e := by
  induction ctx, e using directedAt.induct generalizing Γ with
  | case1 ctx i =>
    obtain ⟨flag, get⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨a, found, _⟩ := known i flag get
    exact fun _ => ⟨a, .var found (.mono ⟨.refl _, row_refl _⟩), fun h => (mono_iff found).mp h⟩
  | case2 _ b =>
    exact fun _ => ⟨(.base b, []), .lit ⟨.refl _, row_refl _⟩, fun h => (Typing.lit_iff ..).mp h⟩
  | case3 =>
    exact fun _ => ⟨(.emptyRecord, []), .emptyRecord ⟨.refl _, row_refl _⟩,
      fun h => (Typing.emptyRecord_iff ..).mp h⟩
  | case4 _ _ _ ix iy =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp ok
    exact least_pair (ix known hx) (iy known hy)
  | case5 _ _ _ ix iy =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp ok
    exact least_fst (ix known hx) (iy known hy)
  | case6 _ _ _ ix iy =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp ok
    exact least_snd (ix known hx) (iy known hy)
  | case7 _ _ _ ix => exact least_variant (ix known ok)
  | case8 _ _ _ ix => exact least_request (ix known ok)
  | case9 _ _ _ ix => exact least_boundary (ix known ok)
  | case10 _ _ _ _ ig ix iy =>
    obtain ⟨both, hy⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hg, hx⟩ := Bool.and_eq_true_iff.mp both
    exact least_branch (ig known hg) (ix known hx) (iy known hy)
  | case11 _ _ _ ix ib =>
    obtain ⟨hx, hb⟩ := Bool.and_eq_true_iff.mp ok
    exact least_let (ix known hx) (fun a => ib (known.push a) hb)
  | case12 _ _ _ ix ib =>
    obtain ⟨hx, hb⟩ := Bool.and_eq_true_iff.mp ok
    exact least_beta (ix known hx) (fun a => ib (known.push a) hb)
  | case13 ctx i arg =>
    have get : ctx[i]? = some true := by
      change ctx[i]?.getD false = true at ok
      cases test : ctx[i]? with
      | none => simp [test] at ok
      | some b => simp [test] at ok; rw [ok]
    obtain ⟨_, found, shape⟩ := known i true get
    obtain ⟨_, _, arrow⟩ := shape rfl
    intro _ h
    exact least_call found arrow h
  | case14 _ _ _ _ _ ix iy iz =>
    obtain ⟨both, hz⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp both
    exact least_handler (ix known hx) (fun a => iy (known.push a) hy)
      (fun a p q => iz ((known.arrow p q).push a) hz)
  | case15 => simp_all only [directedAt, Bool.false_eq_true]

theorem directedBody_least {e : Expr Op K (Fin d)} {x : C} (ok : directedBody e = true) :
    HasLeast s (.mono x :: Γ) e := by
  have empty : MonoPrefix [] Γ := by intro i flag h; simp at h
  intro _ h
  exact directedAt_least (empty.push x) ok h

theorem directedBody_sound {e : Expr Op K (Fin d)} {x : C} (ok : directedBody e = true)
    (ha : Typing M V s (.mono x :: Γ) e a) (hb : Typing M V s (.mono x :: Γ) e b) :
    ∃ c, Typing M V s (.mono x :: Γ) e c ∧ Comp.le M c a ∧ Comp.le M c b := by
  obtain ⟨p, hp, lower⟩ := directedBody_least ok ha
  exact ⟨p, hp, lower ha, lower hb⟩

/-! ## Captured monomorphic parameters -/

private def isArrow : Ty d K → Bool
  | .arrow .. => true
  | _ => false

def captured : Locals C → List Bool
  | some p :: ps => isArrow p.1 :: captured ps
  | _ => []

omit [DecidableEq K] in
private theorem captured_lookup {ps : Locals C} {i : Nat} {b : Bool}
    (h : (captured ps)[i]? = some b) :
    ∃ a, ps[i]? = some (some a) ∧ isArrow a.1 = b := by
  induction ps generalizing i with
  | nil => simp [captured] at h
  | cons p ps ih =>
    cases p with
    | none => simp [captured] at h
    | some a =>
      cases i with
      | zero => exact ⟨a, rfl, by simpa [captured] using h⟩
      | succ i => exact ih (i := i) (by simpa [captured] using h)

omit [DecidableEq K] in
theorem captured_sound {ps : Locals C} (h : Matches ps Γ) : MonoPrefix (captured ps) Γ := by
  intro i flag get
  obtain ⟨⟨t,r⟩, found, eq⟩ := captured_lookup get
  refine ⟨(t,r), h _ _ found, fun yes => ?_⟩
  have ht := eq.trans yes
  change isArrow t = true at ht
  cases t <;> try contradiction
  rename_i x u y v
  exact ⟨(x,u), (y,v), rfl⟩

/-- Inspect the outer table only if the body needs it. -/
def directedIn (ps : Locals C) (e : Expr Op K (Fin d)) :=
  directedBody e || directedAt (false :: captured ps) e

theorem directedIn_sound {ps : Locals C} (h : Matches ps Γ)
    {e : Expr Op K (Fin d)} {w : C} (ok : directedIn ps e = true)
    (ha : Typing M V s (.mono w :: Γ) e a) (hb : Typing M V s (.mono w :: Γ) e b) :
    ∃ c, Typing M V s (.mono w :: Γ) e c ∧ Comp.le M c a ∧ Comp.le M c b := by
  rcases Bool.or_eq_true_iff.mp ok with plain | outer
  · exact directedBody_sound plain ha hb
  · obtain ⟨p, hp, lower⟩ := directedAt_least ((captured_sound h).push w) outer ha
    exact ⟨p, hp, lower ha, lower hb⟩

end Yulang.Demand
