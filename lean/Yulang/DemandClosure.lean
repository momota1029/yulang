import Yulang.DemandWiden
import Yulang.StructuralDecisions

/-!
# When independent pure uses can share one type

The demand set must be nonempty. With no uses, an independent check of
the definition is still necessary. We quantify over every representative
of a greatest lower bound in the structural preorder.
-/
namespace Yulang.DemandClosure

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralBase (IsRecord)
open StructuralDecisions (Comparison)

variable {d : Nat} {K Op : Type}
local notation "T" => Ty d K
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

def Closed (R : T → Prop) : Prop :=
  ∀ {a b}, R a → R b → R (.inter a b)

def FiniteClosed (R : T → Prop) : Prop :=
  ∀ ts : List T, ts ≠ [] → ∀ m : T,
    (∀ a, Subtype a m ↔ ∀ t ∈ ts, Subtype a t) →
    ((∀ t ∈ ts, R t) ↔ R m)

private theorem common {R : T → Prop} (closed : Closed R) (ts : List T)
    (nonempty : ts ≠ []) (ok : ∀ t ∈ ts, R t) :
    ∃ a, R a ∧ ∀ t ∈ ts, Subtype a t := by
  induction ts with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs ih =>
    have hx := ok x (.head _)
    cases xs with
    | nil =>
      exact ⟨x, hx, fun t h => (List.mem_singleton.mp h) ▸ .refl _⟩
    | cons y ys =>
      obtain ⟨a, ha, low⟩ := ih (by simp) (fun t h => ok t (.tail _ h))
      refine ⟨.inter x a, closed hx ha, ?_⟩
      intro t mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .interLeft _ _
      · exact .trans (.interRight _ _) (low _ tail)

theorem closed_iff_finite {R : T → Prop}
    (up : ∀ {a b}, R a → Subtype a b → R b) :
    Closed R ↔ FiniteClosed R := by
  constructor
  · intro closed ts ne m glb
    constructor
    · intro ok
      obtain ⟨a, ha, low⟩ := common closed ts ne ok
      exact up ha ((glb _).mpr low)
    · exact fun hm t mem => up hm ((glb _).mp (.refl _) t mem)
  · intro finite a b ha hb
    apply (finite [a,b] (by simp) (.inter a b) ?_).mp
    · simp [ha, hb]
    · intro c
      simp [StructuralBase.inter_is_meet]

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ Δ : List (Binding (model d K) Op K (Fin d))}
  {e x y g v body : Expr Op K (Fin d)} {l : Nat}

def Supply (s : Op → Signature (model d K) K)
    (Γ : List (Binding (model d K) Op K (Fin d)))
    (e : Expr Op K (Fin d)) (t : T) : Prop :=
  Typing M V s Γ e (Comp.pure M t)

theorem supply_iff_finite : Closed (Supply s Γ e) ↔ FiniteClosed (Supply s Γ e) :=
  closed_iff_finite fun h le => Demand.widen h ⟨le, row_refl _⟩

theorem lit_closed (b : Inference.Base) : Closed (Supply s Γ (.lit b)) := by
  intro _ _ h k
  exact .lit ⟨.interIntro ((Typing.lit_iff ..).mp h).1 ((Typing.lit_iff ..).mp k).1,
    row_refl _⟩

theorem emptyRecord_closed : Closed (Supply s Γ .emptyRecord) := by
  intro _ _ h k
  exact .emptyRecord ⟨.interIntro ((Typing.emptyRecord_iff ..).mp h).1
    ((Typing.emptyRecord_iff ..).mp k).1, row_refl _⟩

theorem mono_closed {i : Nat} {a : C} (atIndex : Γ[i]? = some (.mono a)) :
    Closed (Supply s Γ (.var i)) := by
  have bound {t : T} (h : Supply s Γ (.var i) t) : Comp.le M a (Comp.pure M t) := by
    obtain ⟨b, get, ok⟩ := (Typing.var_iff ..).mp h
    rw [atIndex] at get
    cases get
    exact (BindingTyping.mono_iff ..).mp ok
  intro _ _ h k
  exact .var atIndex (.mono ⟨.interIntro (bound h).1 (bound k).1, (bound h).2⟩)

theorem pair_closed (left : Closed (Supply s Γ x)) (right : Closed (Supply s Γ y)) :
    Closed (Supply s Γ (.pair x y)) := by
  intro _ _ h k
  obtain ⟨a, b, ha, hb, ab⟩ := Demand.pair_iff.mp h
  obtain ⟨c, d', hc, hd, cd⟩ := Demand.pair_iff.mp k
  exact Demand.pair_iff.mpr ⟨_, _, left ha hc, right hb hd,
    .interIntro (.trans (.pair (.interLeft _ _) (.interLeft _ _)) ab)
      (.trans (.pair (.interRight _ _) (.interRight _ _)) cd)⟩

theorem variant_closed (arg : Closed (Supply s Γ x)) :
    Closed (Supply s Γ (.variant l x)) := by
  intro _ _ h k
  obtain ⟨a, ha, left⟩ := Demand.variant_iff.mp h
  obtain ⟨b, hb, right⟩ := Demand.variant_iff.mp k
  exact Demand.variant_iff.mpr ⟨_, arg ha hb, .interIntro
    (.trans (.variant (.interLeft _ _)) left) (.trans (.variant (.interRight _ _)) right)⟩

theorem branch_closed (yes : Closed (Supply s Γ x)) (no : Closed (Supply s Γ y)) :
    Closed (Supply s Γ (.branch g x y)) := by
  intro _ _ h k
  obtain ⟨guard, hy, hn⟩ := Demand.branch_iff.mp h
  obtain ⟨_, ky, kn⟩ := Demand.branch_iff.mp k
  exact Demand.branch_iff.mpr ⟨guard, yes hy ky, no hn kn⟩

/-! ## Record tails

The side condition in `Typing.record` is a subtype constraint. The rule
`Subtype.record` additionally requires syntactic record spines. An
equivalent tail need not be a spine (cf. `RecordTailBoundary`).
-/

omit [DecidableEq K] in
private theorem rows {x y z : Directed.Row d K} (xy : RowLe x y) (yz : RowLe y z) :
    RowLe x z := fun o h => yz o (xy o h)

omit [DecidableEq K] in
private theorem incompatible_tails (a b c : T) (l : Nat)
    (proper : Subtype (.record l b c) (.record l a .emptyRecord))
    (raw : Subtype (.record l b c) (.record l a (.inter .emptyRecord .emptyRecord))) :
    False := by
  have shape : IsRecord c := by
    cases Comparison.complete (leRow := @RowLe d K) rows proper with
    | refl => exact .empty
    | record src => cases src with | field h => exact h
  cases Comparison.complete (leRow := @RowLe d K) rows raw with
  | refl => cases shape
  | record _ tgt => cases tgt with | field h => cases h

/-- Every inhabited pure record expression has two individually
satisfiable demands with no common offer. This uses the actual tail
condition, with no syntactic restriction imposed on the clients. -/
theorem record_closed_iff : Closed (Supply s Γ (.record l x y)) ↔
    ¬ ∃ t, Supply s Γ (.record l x y) t := by
  constructor
  · rintro closed ⟨_, h⟩
    obtain ⟨a, b, hx, hy, sub, _⟩ := Demand.record_iff.mp h
    have proper : Supply s Γ (.record l x y) (.record l a .emptyRecord) :=
      Demand.record_iff.mpr
        ⟨a, .emptyRecord, hx, Demand.widen hy ⟨sub, row_refl _⟩, .refl _, .refl _⟩
    have raw : Supply s Γ (.record l x y) (.record l a (.inter .emptyRecord .emptyRecord)) :=
      Demand.record_iff.mpr ⟨a, .inter .emptyRecord .emptyRecord, hx,
        Demand.widen hy ⟨.interIntro sub sub, row_refl _⟩, .interLeft _ _, .refl _⟩
    obtain ⟨u, v, _, _, _, le⟩ := Demand.record_iff.mp (closed proper raw)
    exact incompatible_tails a u v l (.trans le (.interLeft _ _)) (.trans le (.interRight _ _))
  · exact fun empty _ _ h _ => False.elim (empty ⟨_, h⟩)

theorem literal_record_not_closed :
    ¬ Closed (Supply s Γ (.record l (.lit .int) .emptyRecord)) := by
  intro h
  exact record_closed_iff.mp h ⟨.record l (.base .int) .emptyRecord, Demand.record_iff.mpr
    ⟨.base .int, .emptyRecord, .lit ⟨.refl _, row_refl _⟩,
      .emptyRecord ⟨.refl _, row_refl _⟩, .refl _, .refl _⟩⟩

omit [DecidableEq K] in
private theorem head_mono {a b tail : T} (proper : IsRecord tail) (h : Subtype a b) :
    Subtype (.record l a tail) (.record l b tail) := by
  refine .record (.field proper) (.field proper) ?_ ?_
  · intro i v get
    by_cases same : i = l
    · exact ⟨a, by simp [StructuralBase.Ty.lookup, same]⟩
    · exact ⟨v, by simpa [StructuralBase.Ty.lookup, same] using get⟩
  · intro i u v hu hv
    by_cases same : i = l
    · simp [StructuralBase.Ty.lookup, same] at hu hv
      rw [← hu, ← hv]
      exact h
    · simp [StructuralBase.Ty.lookup, same] at hu hv
      rw [Option.some.inj (hu.symm.trans hv)]
      exact .refl _

def FixedTail (R : T → Prop) (l : Nat) (tail t : T) : Prop :=
  ∃ a, R a ∧ Subtype (.record l a tail) t

omit [DecidableEq K] in
/-- Fixing one proper spine makes the record constructor monotone
in the head. The resulting subrelation can be checked at one meet. -/
theorem fixed_tail_closed {tail : T} (proper : IsRecord tail) {R : T → Prop}
    (head : Closed R) (l : Nat) : FiniteClosed (FixedTail R l tail) := by
  have up {u v} (h : FixedTail R l tail u) (le : Subtype u v) : FixedTail R l tail v := by
    obtain ⟨a, ha, sub⟩ := h
    exact ⟨a, ha, .trans sub le⟩
  apply (closed_iff_finite up).mp
  rintro _ _ ⟨a, ha, left⟩ ⟨b, hb, right⟩
  exact ⟨_, head ha hb, .interIntro (.trans (head_mono proper (.interLeft _ _)) left)
    (.trans (head_mono proper (.interRight _ _)) right)⟩

/-- A successful check with this restriction witnesses a real typing.
The converse would discard instances even for a singleton literal. -/
theorem fixed_tail_sound {tail t : T} (proper : IsRecord tail) (rest : Supply s Γ y tail)
    (h : FixedTail (Supply s Γ x) l tail t) : Supply s Γ (.record l x y) t := by
  obtain ⟨a, ha, sub⟩ := h
  exact Demand.record_iff.mpr
    ⟨a, tail, ha, rest, StructuralBase.record_width_to_empty proper, sub⟩

/-! ## Let expressions

A smaller monomorphic input, or a captured value admitting all the
instances of that input, preserves an arbitrary body typing. Nested
generalization must use its new captured environment as well.
-/
private def Includes (s : Op → Signature (model d K) K)
    (Γ Δ : List (Binding (model d K) Op K (Fin d))) : Prop :=
  ∀ i c, BindingLookup M V s Γ i c → BindingLookup M V s Δ i c

private theorem extend {a b : Binding M Op K (Fin d)} (base : Includes s Γ Δ)
    (head : ∀ c, BindingTyping M V s a c → BindingTyping M V s b c) :
    Includes s (a :: Γ) (b :: Δ) := by
  intro i c h
  cases i with
  | zero =>
    obtain ⟨b', get, ok⟩ := h
    change some a = some b' at get
    cases get
    exact ⟨_, rfl, head c ok⟩
  | succ i => exact base i c h

private theorem keep {a : Binding M Op K (Fin d)} (base : Includes s Γ Δ) :
    Includes s (a :: Γ) (a :: Δ) := extend base (fun _ h => h)

private theorem transfer {c : C} (inc : Includes s Γ Δ) (h : Typing M V s Γ e c) :
    Typing M V s Δ e c := by
  induction e generalizing Γ Δ c with
  | var i => exact (Typing.var_iff ..).mpr (inc i c ((Typing.var_iff ..).mp h))
  | lit => cases h with | lit ht => exact .lit ht
  | lam _ ih => cases h with | lam hb le => exact .lam (ih (keep inc) hb) le
  | app _ _ f x => cases h with | app hf hx le => exact .app (f inc hf) (x inc hx) le
  | letE _ _ rhs body =>
    cases h with
    | letValue val hv hb =>
      refine .letValue val (rhs inc hv) (body (extend inc ?_) hb)
      intro t typed
      obtain ⟨ht, row⟩ := (BindingTyping.poly_iff ..).mp typed
      exact .poly (rhs inc ht) row
    | letComputed hv hb le => exact .letComputed (rhs inc hv) (body (keep inc) hb) le
  | branch _ _ _ g x y =>
    cases h with
    | branch hg hx hy le => exact .branch (g inc hg) (x inc hx) (y inc hy) le
  | pair _ _ x y => cases h with | pair hx hy le => exact .pair (x inc hx) (y inc hy) le
  | fst _ x => cases h with | fst hx le => exact .fst (x inc hx) le
  | snd _ x => cases h with | snd hx le => exact .snd (x inc hx) le
  | emptyRecord => cases h with | emptyRecord ht => exact .emptyRecord ht
  | record _ _ _ x y =>
    cases h with
    | record hx hy r le => exact .record (x inc hx) (y inc hy) r le
  | recordDefault => cases h
  | field _ _ x => cases h with | field hx le => exact .field (x inc hx) le
  | variant _ _ x => cases h with | variant hx le => exact .variant (x inc hx) le
  | request _ _ x => cases h with | request hx t r => exact .request (x inc hx) t r
  | boundary _ _ x => cases h with | boundary hx t r => exact .boundary (x inc hx) t r
  | handler _ _ _ _ x y z =>
    cases h with
    | handler hx hy hz t r =>
      exact .handler (x inc hx) (y (keep inc) hy) (z (keep (keep inc)) hz) t r

theorem narrow {a b t : T} (le : Subtype a b)
    (h : Supply s (.mono (Comp.pure M b) :: Γ) body t) :
    Supply s (.mono (Comp.pure M a) :: Γ) body t := by
  refine transfer (extend (fun _ _ h => h) ?_) h
  intro c typed
  obtain ⟨sub, row⟩ := (BindingTyping.mono_iff ..).mp typed
  exact .mono ⟨.trans le sub, row⟩

private theorem computed {a b : C} {t : T}
    (hv : Typing M V s Γ v a) (hb : Typing M V s (.mono (Comp.pure M a.1) :: Γ) body b)
    (le : Comp.le M (b.1, (M).join a.2 b.2) (Comp.pure M t)) :
    Supply s Γ v a.1 ∧ Supply s (.mono (Comp.pure M a.1) :: Γ) body t :=
  ⟨Demand.widen hv ⟨.refl _, rows (row_join_left _ _) le.2⟩,
    Demand.widen hb ⟨le.1, rows (row_join_right _ _) le.2⟩⟩

theorem let_computed_closed (nonValue : v.isValue = false) (rhs : Closed (Supply s Γ v))
    (use : ∀ a, Closed (Supply s (.mono (Comp.pure M a) :: Γ) body)) :
    Closed (Supply s Γ (.letE v body)) := by
  intro _ _ h k
  obtain ⟨a, b, hv, hb, le⟩ := (Typing.letComputed_iff _ _ _ _ _ _ _ nonValue).mp h
  obtain ⟨c, e', kv, kb, sub⟩ := (Typing.letComputed_iff _ _ _ _ _ _ _ nonValue).mp k
  obtain ⟨ha, left⟩ := computed hv hb le
  obtain ⟨hc, right⟩ := computed kv kb sub
  exact .letComputed (rhs ha hc) (use (.inter a.1 c.1)
    (narrow (.interLeft _ _) left) (narrow (.interRight _ _) right)) ⟨.refl _, row_refl _⟩

theorem value_iff (val : v.isValue = true) {t : T} :
    Supply s Γ (.letE v body) t ↔
      (∃ a, Supply s Γ v a) ∧ Supply s (.poly v Γ :: Γ) body t := by
  constructor
  · intro h
    rcases (Typing.letValue_iff _ _ _ _ _ _ _ val).mp h with gen | ⟨a, b, hv, hb, le⟩
    · exact gen
    obtain ⟨ha, use⟩ := computed hv hb le
    refine ⟨⟨_, ha⟩, transfer (extend (fun _ _ h => h) ?_) use⟩
    intro c typed
    obtain ⟨sub, row⟩ := (BindingTyping.mono_iff ..).mp typed
    exact .poly (Demand.widen ha ⟨sub, row_refl _⟩) row
  · rintro ⟨⟨_, hv⟩, hb⟩
    exact .letValue val hv hb

theorem let_value_closed (val : v.isValue = true)
    (use : Closed (Supply s (.poly v Γ :: Γ) body)) : Closed (Supply s Γ (.letE v body)) := by
  intro _ _ h k
  obtain ⟨inhabited, left⟩ := (value_iff val).mp h
  exact (value_iff val).mpr ⟨inhabited, use left ((value_iff val).mp k).2⟩

end Yulang.DemandClosure
