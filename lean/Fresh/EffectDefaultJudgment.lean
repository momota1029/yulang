import Fresh.EffectDefaultTrace

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

open Yulang
variable {k : Nat} {S : Type}

/-- The source judgment checks each payload, even if a particular
    call supplies the field and never performs the request. -/
def Checks (le : Order k) (xs : List Nat) (body : Term) (Γ : Context k) :
    (ps : List Field) → Slots k (xs.length + (ps.map Field.erase).length) → Signature k → Prop
  | [], a, r => ∃ t, body.Types le (locals Γ xs a) t ∧ r = ⟨[],curry t xs a⟩
  | p :: ps, a, r =>
    ∃ d, Option.Rel (Rhs.Types le Γ) p.fallback d ∧
      ∃ tail, Checks le xs body (put Γ p.name (addr (a ⟨0,Nat.succ_pos _⟩ true))) ps (shift a) tail ∧
        r = {tail with params := p.erase.param (a ⟨0,Nat.succ_pos _⟩) d :: tail.params}

theorem checks_exact (le : Order k) (xs body Γ ps a sig) :
    Checks le xs body Γ ps a sig ↔ Defines le xs body Γ (ps.map Field.erase) a sig := by
  induction ps generalizing Γ sig with
  | nil => rfl
  | cons p ps ih =>
    simp only [Checks,ih]
    apply exists_congr
    intro t
    exact and_congr (Rhs.default_exact le Γ p.fallback t).symm Iff.rfl

namespace Call
variable (p : Call)

abbrev size := p.erase.size

def Typing (z : Ref p.size) (m : Graph 0 S) (v : Ref p.size → S) (row : List Op) :=
  ∃ (sig : Signature p.size) (act : Actual p.size) (input : Input (Ref p.size)),
    Checks (order m v) p.positional p.body empty p.params (fresh p.erase.count) sig ∧
    p.args.Types (order m v) empty empty (token p.erase.count) act ∧
    Supplies sig.params act.view act.call input ∧
    RegularNestedModels.Realizes (layout sig.fn.nodes) m Structural.rowLe v ∧
    Pattern.Typing sig.params (order m v) input.src ∧
    Applied sig.fn.nodes (order m v) sig.fn.root input.rest z ∧
    ∀ op, Needed input.src p.params op → op ∈ row

theorem exact (z) (m : Graph 0 S) (v row) :
    p.Typing z m v row ↔ p.erase.Typing z m v ∧ p.effects ⊆ row := by
  constructor
  · rintro ⟨sig,act,input,h,a,s,r,t,b,allowed⟩
    have defn := (checks_exact ..).mp h
    exact ⟨⟨sig,act,input,defn,a,s,r,t,b⟩,
      by rw [p.effects_eq defn a s]; exact (effects_least ..).mpr allowed⟩
  · rintro ⟨⟨sig,act,input,h,a,s,r,t,b⟩,bound⟩
    rw [p.effects_eq h a s] at bound
    exact ⟨sig,act,input,(checks_exact ..).mpr h,a,s,r,t,b,(effects_least ..).mp bound⟩

end Call

namespace Use
variable (e : Use)

abbrev size := e.initial.size

def Typing (z : Ref e.size) (n : Nat) (m : Graph 0 S) (v : Ref e.size → S) (row : List Op) :=
  ∃ t sig, e.initial.Typing t m v row ∧
    Checks (order m v) e.initial.positional e.initial.body empty e.initial.params
      (fresh e.initial.erase.count) sig ∧
    e.body.Types sig.fn.nodes (order m v) (e.erase.scope t) ⟨z,n⟩

theorem exact (z n) (m : Graph 0 S) (v row) :
    e.Typing z n m v row ↔ e.erase.Typing z n m v ∧ e.effects ⊆ row := by
  constructor
  · rintro ⟨t,sig,h,b,steps⟩
    obtain ⟨init,bound⟩ := (e.initial.exact ..).mp h
    exact ⟨⟨t,_,init,⟨sig,(checks_exact ..).mp b,rfl⟩,steps⟩,bound⟩
  · rintro ⟨⟨t,_,init,⟨sig,b,rfl⟩,steps⟩,bound⟩
    exact ⟨t,sig,(e.initial.exact ..).mpr ⟨init,bound⟩,(checks_exact ..).mpr b,steps⟩

end Use

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
