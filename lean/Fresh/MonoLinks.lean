import Fresh.MonoCompile

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

def Entry.target : Entry → Nat
  | .intInt i | .intBool i | .boolInt i | .boolBool i => i

def Client.entries {fs} : Client fs → List Entry
  | .result _ => []
  | .letVal _ _ b | .call _ _ _ b | .apply _ _ _ b => b.entries
  | .invoke _ a _ b => a :: b.entries

theorem entries_exact {fs} {b : Uses fs} {r c} (hit : lower b r = some c) :
    c.entries = r.map (fun x => specialize x.1 x.2) := by
  induction b generalizing r c with
  | result => cases r <;> cases hit; rfl
  | letVal _ _ _ ih | call _ _ _ _ ih | apply _ _ _ _ ih =>
    obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [Client.entries, ih h]
  | invoke x i arg b ih =>
    cases r with
    | nil => contradiction
    | cons u r =>
      obtain ⟨j,s⟩ := u
      rw [lower] at hit
      split at hit
      next eq =>
        subst j
        obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp hit
        rw [Client.entries,ih h,List.map_cons]
      · contradiction

end Fresh.Mono
