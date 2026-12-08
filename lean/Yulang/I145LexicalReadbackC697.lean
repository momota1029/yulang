import Yulang.I145ExistingCodeNormalC696

/-! Keep the semantic environment and per-use fresh slots separate, while
emitting the existing value/row syntax.  A saved template isn't granted
the meaning of a checked public scheme solely by this composition. -/
namespace Yulang.I145.C697.Lexical

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (cleanCode cleanCode_eval)

inductive Key (Cap Use Local : Type) where
  | captured : Cap → Key Cap Use Local
  | localAt : Use → Local → Key Cap Use Local
  deriving DecidableEq, Repr

def siteSubst (sub : Cap → CompTerm (Key Cap Use Local)) (atUse : Use) :
    Cap ⊕ Local → CompTerm (Key Cap Use Local)
  | .inl c => sub c
  | .inr n => CompTerm.var (.localAt atUse n)

def emit (saved : CompTerm (Cap ⊕ Local)) (cap : Cap → CompTerm (Key Cap Use Local))
    (atUse : Use) : CompTerm (Key Cap Use Local) :=
  cleanCode (saved.subst (siteSubst cap atUse))

def splitVal (cap : Cap → Computation) (localValues : Local → Computation) :
    Cap ⊕ Local → Computation := Sum.elim cap localValues

theorem emit_eval (saved : CompTerm (Cap ⊕ Local)) (cap : Cap → CompTerm (Key Cap Use Local))
    (atUse : Use) (ρ : Key Cap Use Local → Computation) :
    (emit saved cap atUse).eval Common.model ρ =
      saved.eval Common.model
        (splitVal (fun c => (cap c).eval Common.model ρ) (fun j => ρ (.localAt atUse j))) := by
  rw [emit,cleanCode_eval,CompTerm.eval_subst]
  congr 1
  funext index
  cases index <;> rfl

def captureIdentity (c : Cap) : CompTerm (Key Cap Use Local) :=
  CompTerm.var (.captured c)

def collect (cap : Cap → Computation) (family : Use → Local → Computation) :
    Key Cap Use Local → Computation
  | .captured c => cap c
  | .localAt use localId => family use localId

theorem eval_all_sites (saved : CompTerm (Cap ⊕ Local)) (cap : Cap → Computation)
    (family : Use → Local → Computation) :
    ∀ use, (emit saved captureIdentity use).eval Common.model (collect cap family) =
      saved.eval Common.model (splitVal cap (family use)) := by
  intro use
  rw [emit_eval]
  rfl

theorem unrestricted_local_models (saved : CompTerm (Cap ⊕ Local)) (cap : Cap → Computation)
    (uses : List Use) (test : Use → Computation → Prop) :
    (∃ ρ : Key Cap Use Local → Computation, (∀ c, ρ (.captured c) = cap c) ∧
      ∀ use ∈ uses, test use ((emit saved captureIdentity use).eval Common.model ρ)) ↔
    (∃ family : Use → Local → Computation, ∀ use ∈ uses,
      test use (saved.eval Common.model (splitVal cap (family use)))) := by
  constructor
  · rintro ⟨ρ,eq,h⟩
    refine ⟨fun u j => ρ (.localAt u j),fun u mem => ?_⟩
    simpa only [emit_eval,captureIdentity,CompTerm.eval_var,eq] using h u mem
  · rintro ⟨family,h⟩
    exact ⟨collect cap family,fun _ => rfl,fun u mem => eval_all_sites saved cap family u ▸ h u mem⟩

theorem distinct_locals (a b : Use) (j k : Local) (ne : a ≠ b) :
    (Key.localAt a j : Key Cap Use Local) ≠ Key.localAt b k := fun h =>
  ne (Key.localAt.inj h).1

end Yulang.I145.C697.Lexical
