import Fresh.EffectFromCapture

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {ns : Nodes 0 k} {le : Order k}

abbrev Scope (k : Nat) := Row (Slot k)
abbrev Frame := Row Returned

def save {A : Type} (s : Row A) (name : Nat) (a : A) := overlay (single name a) s

/-- Scalar expressions can use completed results. A pending closure
    must first be applied through the function part of the language. -/
def scalars (s : Scope k) : Context k := fun i =>
  (s i).bind fun x => if x.left = 0 then some x.ty else none

def store (e : Frame) : Store := fun i => (e i).bind Returned.value?

abbrev Aligned (ns : Nodes 0 k) (le : Order k) := Eval.Covers (Returned.Typed ns le)

theorem save_aligned {s e x slot r} (ctx : Aligned ns le s e)
    (member : Returned.Typed ns le slot r) :
    Aligned ns le (save s x slot) (save e x r) := by
  intro i t eq
  by_cases h : x = i
  · simp [save,overlay,single,h] at eq ⊢
    exact eq ▸ member
  · simp [save,overlay,single,h] at eq ⊢
    exact ctx i t eq

theorem scalars_valid {s e} (ctx : Aligned ns le s e) :
    Valid le (scalars s) (store e) := by
  intro i t eq
  obtain ⟨slot,hit,ty⟩ := Option.bind_eq_some_iff.mp eq
  split at ty
  next finished =>
    cases ty
    obtain ⟨r,get,member⟩ := ctx i slot hit
    cases r with
    | scalar v => exact ⟨v,by rw [store,get]; rfl,member.2⟩
    | closure =>
      have bad := member.1
      rw [finished] at bad
      contradiction
  next => contradiction

namespace Slot

def call (ns : Nodes 0 k) (f : Slot k) (x : Ref k) : Build k (Slot k) :=
  if 0 < f.left then
    match walk ns f.ty [x] with
    | .ready path => some (⟨path.result,f.left - 1⟩,path.edges)
    | _ => none
  else none

theorem call_exact (ns : Nodes 0 k) (le : Order k) (f x next) :
    Build.Yields le (call ns f x) next ↔
      0 < f.left ∧ Applied ns le f.ty [x] next.ty ∧ next.left = f.left - 1 := by
  rw [call,← walk_exact]
  split
  next openFn =>
    cases walk ns f.ty [x] with
    | wait | fail => simp [Build.Yields_none]
    | ready path =>
      cases next
      simp [Build.some_iff,openFn,and_assoc,and_comm,eq_comm]
  next shut => simp [Build.Yields_none,shut]

end Slot
end Fresh.Effect.Branch.Regular.Nested.Args.Source
