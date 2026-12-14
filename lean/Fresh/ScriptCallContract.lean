import Fresh.ScriptCallOmission
import Fresh.EffectCast

/-! §§3.3, 3b.3, 6.5. What can be guaranteed for *every*
    implementation of a public arrow? No evidence about the body
    of a default crosses the arrow boundary. -/
namespace Fresh.Effect.ScriptRows.Contract
variable {n : Nat} {R A B : Type} {P : R → Prop} {Q : B → Prop}
    {X : A → Prop} {first second : Row n}

/-- A particular argument, even a record with all fields present,
    cannot narrow either bound of an opaque strict arrow. -/
theorem exact (r : R) (ok : P r) (inhabited : ∃ b, Q b)
    (target : Row n) (result : B → Prop) :
    (∀ f, Strict R B P Q first f → (f r).Fits target result) ↔
      Below first target ∧ ∀ b, Q b → result b := by
  constructor
  · intro all
    obtain ⟨b,hb⟩ := inhabited
    exact ⟨fun m mem =>
      (all (fun _ => .ask m 0 (fun _ => .ret b)) (fun _ _ => ⟨mem,fun _ => hb⟩)).1,
      fun v hv => all (fun _ => .ret v) (fun _ _ => hv)⟩
  · rintro ⟨rows,values⟩ f hf
    exact (hf r ok).mono rows values

/-- A supplied value skips the default operationally. Both branches
    meet the same contract, even if the default requests an effect. -/
theorem pattern {fallback : Trace n B} (valid : fallback.Fits first Q) :
    Strict (Option B) B (fun x => ∀ v, x = some v → Q v) Q first
      (fun x => match x with | none => fallback | some v => .ret v) := by
  rintro (_ | v) h
  · exact valid
  · exact h v rfl

/-- A function accepting records need not accept even one nonrecord.
    A same-arity change of input type requires a contravariant
    inclusion. The counterexample can be pure and test the input domain. -/
theorem domain [DecidablePred P] (required : R → Prop) :
    (∀ f, Strict R Bool P (· = true) first f →
      Strict R Bool required (· = true) first f) ↔
    ∀ r, required r → P r := by
  constructor
  · intro all r hr
    have h := all (fun x => .ret (decide (P x))) (fun _ hx => decide_eq_true hx) r hr
    exact of_decide_eq_true h
  · exact fun inc _ hf r hr => hf r (inc r hr)

/-- An explicit lambda supplies the blank record on each call. -/
def explicitLambda (blank : R) (h : R → Trace n (A → Trace n B)) (x : A) :=
  (h blank).bind (fun g => g x)

theorem strict {h : R → Trace n (A → Trace n B)}
    (typed : Strict _ _ P (Strict _ _ X Q second) first h)
    {blank : R} (ok : P blank) {Y : A → Prop} (input : ∀ x, Y x → X x) :
    Strict _ _ Y Q (join second first) (explicitLambda blank h) :=
  fun x hx => (typed blank ok).bind fun _ s => s x (input x hx)

/-- The explicit lambda has exactly the ordinary force cast
    of its joined row. No incoming operation can be hidden by this
    conversion. Necessity uses constant functions, without inspecting
    a default or assuming anything about handler selection. -/
theorem universal (blank : R) (ok : P blank) (first second : Row n) (dst : Arrow n) :
    Accepts (.omitted (join second first)) dst ↔
      ∀ h : R → Trace n (Nat → Trace n Nat),
        Strict _ _ P (Strict _ _ (fun _ => True) (fun _ => True) second) first h →
        Handles (fun _ => True) (fun _ => True) dst (force (explicitLambda blank h)) := by
  constructor
  · exact fun accepted _ typed => cast_sound (strict typed ok (fun _ => id)) accepted
  intro all
  apply (omitted_exact _ _).mpr
  constructor
  · rintro m (later | earlier)
    · have v := all (fun _ => .ret (fun _ => .ask m 0 .ret))
        (fun _ _ _ _ => ⟨later,fun _ => trivial⟩) (.ret 0) trivial
      exact v.1
    · have v := all (fun _ => .ask m 0 (fun _ => .ret .ret))
        (fun _ _ => ⟨earlier,fun _ _ _ => trivial⟩) (.ret 0) trivial
      exact v.1
  · intro m hit
    have v := all (fun _ => .ret .ret) (fun _ _ _ _ => trivial)
      (.ask m 0 .ret) ⟨hit,fun _ => trivial⟩
    exact v.1

/-- Check blank-record eligibility and the signed effect bound of
    the explicit wrapper together. No arity-changing cast is inferred. -/
theorem inferred {k : Type} (g : Omission.Inputs k) (i : Nat)
    (first second : Row n) (dst : Arrow n) :
    (Omission.automatic g i = true ∧ Accepts (.omitted (join second first)) dst) ↔
      Omission.Eligible g i ∧
      ∀ h : Option Nat → Trace n (Nat → Trace n Nat),
        Strict _ _ (fun _ => True) (Strict _ _ (fun _ => True) (fun _ => True) second) first h →
        Handles (fun _ => True) (fun _ => True) dst (force (explicitLambda none h)) := by
  rw [Omission.exact, universal (P := fun _ => True) (none : Option Nat) trivial]

end Fresh.Effect.ScriptRows.Contract
