import Fresh.ScriptRecordHandlers
import Fresh.WeakCalls

/-! One projection for §4.3, §4.7 and §5.5. Value intervals and
    latent rows share the selected field, not the sort of its port.
    Projections keep an arbitrary disjoint value alphabet and arbitrary
    signed callback and captured rows. -/
namespace Fresh.Effect.ScriptRows.OpenRecord
open Interval.UnionFlow

structure Context (α : Type) where
  values : Interval.UnionFlow.System α
  weak : WeakCalls.Groups
  rows : Filtered
  handlers : List Handler
  arg : Nat
  result : Nat
  now : Nat
  observe : Nat

structure Report (α : Type) where
  values : Interval.UnionFlow.Scheme α
  rows : List (Atom × List Key)

variable {α κ : Type} [DecidableEq κ] {n : Nat}

def Report.Offers (r : Report α) (x y : Interval.UnionFlow.Ty α) (ρ : Atom → Row n) (upper : Row n) :=
  r.values.Offers x y ∧ Fits r.rows ρ upper

variable (e : Form κ) (need : Products.Layout κ) (src : Input κ)
    (p : Context α) (allow : Atom → Permission)

def constrain : Interval.UnionFlow.System α :=
  { p.values with edges := p.values.edges ++ edges e need src }

theorem constrained (ok : check e need src = true) (s : Interval.UnionFlow.Env α) :
    Models (constrain e need src p) s ↔ Models p.values s ∧ Projects e need src s := by
  rw [← projects e need src ok]
  constructor
  · intro h
    exact ⟨⟨h.seed,fun a m => h.step a (List.mem_append.mpr (.inl m)),h.cap⟩,
      fun a m => h.step a (List.mem_append.mpr (.inr m))⟩
  · rintro ⟨h,l⟩
    exact ⟨h.seed,fun a m => (List.mem_append.mp m).elim (h.step a) (l a),h.cap⟩

/-- A single assignment must serve all allowed layouts of this
    argument. No use of the compiler's finite samples or summary. -/
def Typing (x y : Interval.UnionFlow.Ty α) (ρ : Atom → Row n) (upper : Row n) :=
  (∃ b, Allowed e need src b) ∧
  (∃ s, ((Models p.values s ∧ Projects e need src s) ∧ WeakCalls.Shared p.weak s) ∧
      Interval.UnionFlow.Sub x (s p.arg) ∧ Interval.UnionFlow.Sub (s p.result) y) ∧
  (∃ r, Rows e need src p.rows p.now p.handlers allow ρ r ∧
      ∀ z, r p.observe z → upper (release z))

variable [DecidableEq α]

def infer : Option (Report α) :=
  if check e need src then
    let v := WeakCalls.attach (constrain e need src p) p.weak
    if valid v then
      some ⟨Interval.UnionFlow.project v p.arg p.result,
        (generate e need src p.rows p.now p.handlers).summary allow p.observe⟩
    else none
  else none

theorem principal (x y : Interval.UnionFlow.Ty α) (ρ : Atom → Row n) (upper : Row n) :
    (∃ report, infer e need src p allow = some report ∧ report.Offers x y ρ upper) ↔
      Typing e need src p allow x y ρ upper := by
  rw [Typing,← feasible]
  unfold infer
  split
  · rename_i ok
    dsimp only
    split
    · rename_i valid
      simp only [Option.some.injEq,exists_eq_left',Report.Offers,
        WeakCalls.offers _ _ valid,constrained e need src p ok,fits_iff,
        generated e need src p.rows p.now p.handlers allow ρ ok,ok,true_and]
    · rename_i bad
      constructor
      · simp
      · rintro ⟨_,⟨s,⟨h,w⟩,_⟩,_⟩
        exact absurd ((WeakCalls.exact _ _).mpr
          ⟨s,(constrained e need src p ok s).mpr h,w⟩) bad
  · rename_i bad
    simp [bad]

/-- No upper bound is asked for at definition time. Rejection then
    means that no argument and result types and no row bound work,
    even with arbitrary callback substitutions fixed in advance. -/
theorem accepted_iff (ρ : Atom → Row n) :
    (infer e need src p allow).isSome = true ↔
      ∃ x y upper, Typing e need src p allow x y ρ upper := by
  constructor
  · intro h
    refine ⟨Interval.UnionFlow.never,fun _ => True,fun _ => True,?_⟩
    unfold infer at h
    split at h
    · rename_i ok
      dsimp only at h
      split at h
      · rename_i valid
        obtain ⟨s,m,w⟩ := (WeakCalls.exact _ _).mp valid
        have rows := (generate e need src p.rows p.now p.handlers).admissible allow ρ
        exact ⟨(feasible e need src).mp ok,
          ⟨s,⟨(constrained e need src p ok s).mp m,w⟩,fun _ a => False.elim a,fun _ _ => trivial⟩,
          ⟨_,(generated e need src p.rows p.now p.handlers allow ρ ok _).mp rows,
            fun _ _ => trivial⟩⟩
      · contradiction
    · contradiction
  · rintro ⟨x,y,upper,h⟩
    obtain ⟨report,eq,_⟩ := (principal e need src p allow x y ρ upper).mpr h
    simp [eq]

/-- The summary bounds the trace of a handler at the observation
    port. Its action and both arms are checked at the inferred rows,
    before release. This statement does not assume handler soundness. -/
theorem handled {β γ : Type} {P : β → Prop} {Q : γ → Prop}
    {x y : Interval.UnionFlow.Ty α} {ρ : Atom → Row n} {upper : Row n}
    {report : Report α} (built : infer e need src p allow = some report)
    (offer : report.Offers x y ρ upper)
    (h : Handler) (mem : h ∈ p.handlers) (out : h.result = p.observe)
    (t : Trace (n+1) β) (value : β → Trace (n+1) γ)
    (arm : Nat → (Nat → Trace (n+1) β) → Trace (n+1) γ) :
    let r := (generate e need src p.rows p.now p.handlers).trace allow ρ
    t.Fits (r h.action) P →
    (∀ a, P a → (value a).Fits (r h.values) Q) →
    (∀ z k, h.pattern.matchesPayload z = true →
      (∀ w, (k w).Fits (r h.action) P) → (arm z k).Fits (r h.arm) Q) →
    (t.handle (raw h.key) h.pattern.matchesPayload value arm).Fits
      (fun z => upper (release z)) Q := by
  obtain ⟨possible,_,s,model,bound⟩ :=
    (principal e need src p allow x y ρ upper).mp ⟨report,built,offer⟩
  have eq := generated e need src p.rows p.now p.handlers allow ρ
    ((feasible e need src).mpr possible)
  let g := generate e need src p.rows p.now p.handlers
  have ok := (eq _).mp (g.admissible allow ρ)
  intro r body v op
  apply (h.sound (ok.2.2.2 h mem) t body value arm v op).mono _ (fun _ => id)
  rw [out]
  exact fun z m => bound z (g.minimal allow ρ ((eq s).mpr model) p.observe z m)

end Fresh.Effect.ScriptRows.OpenRecord
