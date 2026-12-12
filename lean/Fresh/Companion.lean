import Fresh.Qualified

namespace Fresh.Companion
open Qualified

/-- The sole field of the nominal receiver is lowered to variable 0.
    No nested lambda slots in this fragment. -/
structure Method where
  body : Raw
  closedSlots : body.slots = 0

/-- A resolved nominal declaration ID, independent of its representation. -/
abbrev Owner := Nat

structure World where
  scope : Scope
  /-- Visible members, including the field as the projection body 'var 0'.
      Names are disjoint within a declaration. -/
  member : Owner → String → Option Method

inductive Source where
  | structural (r : Receiver)
  | construct (owner : Owner) -- C(x), with x the sole field

structure Site where
  arg : Input
  visible : Option Owner → Nat → Input → List Nat

def Site.atOwner (o : Option Owner) (c : Site) : Call :=
  ⟨c.arg, c.visible o⟩

def compile (m : Method) := inferRaw [] (.lam m.body)

def applyMember (s : Scheme) (c : Site) : Option Answer :=
  useAt (c.atOwner none) (.field s)

def direct (m : Method) (cs : List Site) : Option (List Answer) := do
  let s ← compile m
  cs.mapM (applyMember s)

/-- The receiver constructor is known before the argument is instantiated. -/
def run (w : World) (src : Source) (k : String) (cs : List Site) : Option (List Answer) :=
  match src with
  | .structural r => inferLet w.scope r k (cs.map (Site.atOwner none))
  | .construct o =>
    match w.member o k with
    | some m => direct m cs
    | none =>
      if (w.scope.roles k).isEmpty then none
      else inferLet w.scope .var k (cs.map (Site.atOwner (some o)))

theorem method_principal (m : Method) (t : Ty) :
    Derives (fun _ => True) [] (.lam m.body) t ↔
      ∃ s, compile m = some s ∧ s.Instance t :=
  raw_principal _ _ _

theorem priority {w : World} {o k m} (found : w.member o k = some m) (cs) :
    run w (.construct o) k cs = direct m cs := by
  simp [run, found]

theorem fallback_exact {w : World} {o k} (missing : w.member o k = none) (cs as) :
    run w (.construct o) k cs = some as ↔
      ∃ i, Only (w.scope.roles k) i ∧
        Uses w.scope .var k (some i) (cs.map (Site.atOwner (some o))) as := by
  simp only [run, missing]
  cases h : w.scope.roles k with
  | nil => simp [Only]
  | cons a l =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Qualified.let_exact]
    constructor
    · rintro ⟨_ | i, hp, hu⟩
      · rcases hp with p | p
        · obtain ⟨v, e⟩ := p .any; contradiction
        · simp [h] at p
      · exact ⟨i, h ▸ hp.2, hu⟩
    · rintro ⟨i, hi, hu⟩
      exact ⟨some i, ⟨fun _ => rfl, by rw [h]; exact hi⟩, hu⟩

def bodyAt (m : Method) (x : Input) := decorate (assign [x]) 1 m.body

theorem apply_eq {m s} (ok : compile m = some s) (c : Site) :
    applyMember s c = (infer [c.arg.ty] (bodyAt m c.arg)).map (fun t => ⟨t, none⟩) := by
  unfold compile at ok
  rw [inferRaw_eq] at ok
  split at ok
  · cases ok
    have len : [c.arg].length = (Raw.lam m.body).slots := by
      simp [Raw.slots, m.closedSlots]
    simp only [applyMember, useAt, Site.atOwner, instantiate_eq _ _ _ len, decorate, infer]
    change (match (do return Ty.arr c.arg (← infer [c.arg.ty] (bodyAt m c.arg))) with
      | some (.arr _ t) => some (Answer.mk t none)
      | _ => none) = _
    cases infer [c.arg.ty] (bodyAt m c.arg) <;> rfl
  · contradiction

/-- Every call types the same body under its own field type. -/
inductive Checks (m : Method) : List Site → List Ty → Prop where
  | nil : Checks m [] []
  | cons : Typing [c.arg.ty] (bodyAt m c.arg) t → Checks m cs ts →
      Checks m (c :: cs) (t :: ts)

inductive Fits : List Answer → List Ty → Prop where
  | nil : Fits [] []
  | cons : Below u t → Fits as ts → Fits (⟨u, none⟩ :: as) (t :: ts)

private theorem calls_exact {m s} (ok : compile m = some s) (cs ts) :
    Checks m cs ts ↔ ∃ as, cs.mapM (applyMember s) = some as ∧ Fits as ts := by
  induction cs generalizing ts with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[], rfl, .nil⟩
    · rintro ⟨as, h, hf⟩
      change some [] = some as at h
      cases h; cases hf; constructor
  | cons c cs ih =>
    constructor
    · intro h
      cases h with
      | cons ht rest =>
        obtain ⟨u, hu, le⟩ := complete ht
        obtain ⟨as, ha, fits⟩ := (ih _).mp rest
        exact ⟨_, by rw [List.mapM_cons, apply_eq ok, hu, ha]; rfl, .cons le fits⟩
    · simp only [List.mapM_cons, apply_eq ok, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff]
      rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, as, ha, rfl⟩, hf⟩
      cases hf with
      | cons le rest => exact .cons (.widen (sound hu) le) ((ih _).mpr ⟨as, ha, rest⟩)

theorem direct_principal (m : Method) (cs ts) :
    ((∃ t, Derives (fun _ => True) [] (.lam m.body) t) ∧ Checks m cs ts) ↔
      ∃ as, direct m cs = some as ∧ Fits as ts := by
  constructor
  · rintro ⟨⟨t, ht⟩, h⟩
    obtain ⟨s, ok, _⟩ := (method_principal m t).mp ht
    simpa [direct, ok] using (calls_exact ok cs ts).mp h
  · rintro ⟨as, h, fits⟩
    simp only [direct, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, ok, ha⟩ := h
    refine ⟨?_, (calls_exact ok cs ts).mpr ⟨as, ha, fits⟩⟩
    unfold compile at ok
    rw [inferRaw_eq] at ok
    split at ok
    · exact (solve_typable _ _).mp (by assumption)
    · contradiction

theorem let_principal {w : World} {o k m} (found : w.member o k = some m) (cs ts) :
    ((∃ t, Derives (fun _ => True) [] (.lam m.body) t) ∧ Checks m cs ts) ↔
      ∃ as, run w (.construct o) k cs = some as ∧ Fits as ts := by
  rw [priority found]
  exact direct_principal m cs ts

end Fresh.Companion
