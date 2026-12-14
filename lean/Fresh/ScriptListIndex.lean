import Fresh.Fatal
import Fresh.ScriptListFlow

/-! §3.2. After resolving Index to the list implementation, the
    receiver and index are strict. A failed read never resumes. -/
namespace Fresh.Effect.ScriptRows.ListFlow
open Yulang.NominalListViews
variable {n : Nat} {α : Type}

def normal (P : α → Prop) : Except String α → Prop
  | .error _ => True
  | .ok x => P x

def read (xs : Fatal.Run n (List α)) (key : Fatal.Run n Int) :=
  Fatal.bind xs fun vs => Fatal.bind key fun i => Fatal.index "bounds" vs i

def Reads (element : α → Prop) (receiver index out : Row n) (result : α → Prop) :=
  ∀ (xs : Fatal.Run n (List α)) (key : Fatal.Run n Int), xs.Fits receiver (normal (fun vs : List α => ∀ x ∈ vs, element x)) →
    key.Fits index (normal (fun _ => True)) → (read xs key).Fits out (normal result)

/-- Every element of the invariant center is observable in a singleton.
    Effects from either input can occur even when the lookup will fail. -/
theorem read_exact (element result : α → Prop) (receiver index out : Row n) :
    Reads element receiver index out result ↔
      (∀ a, element a → result a) ∧ (∀ o, join receiver index o → out o) := by
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · intro x hx
      exact all (Fatal.value [x]) (Fatal.value 0) (by
        change ∀ a ∈ [x], element a
        simpa using hx) True.intro
    · intro o h
      rcases h with left | right
      · exact (all (.ask o 0 fun _ => Fatal.value []) (Fatal.value 0)
          ⟨left,fun _ _ m => nomatch m⟩ True.intro).1
      · exact (all (Fatal.value []) (.ask o 0 fun _ => Fatal.value 0)
          (fun _ m => nomatch m) ⟨right,fun _ => True.intro⟩).1
  · rintro ⟨subset,upper⟩ xs key hx hk
    have retrieve (vs : List α) (ok : ∀ x ∈ vs, element x) (i : Int) :
        (Fatal.index (n := n) "bounds" vs i).Fits out (normal result) := by
      unfold Fatal.index
      cases h : integerIndex vs i with
      | none => trivial
      | some a =>
        obtain ⟨j,_,atPos⟩ := (integerIndex_exact ..).mp h
        have found : a ∈ vs := List.mem_of_getElem? ((index_exact ..).mpr atPos)
        exact subset a (ok a found)
    have hit (vs : List α) (ok : ∀ x ∈ vs, element x) :
        (Fatal.bind key fun i => Fatal.index "bounds" vs i).Fits out (normal result) := by
      exact (hk.bind (Q := normal result) (b := out)
        (f := Fatal.thenDo fun i => Fatal.index "bounds" vs i) (fun a _ => by
          cases a with
          | error => trivial
          | ok i => exact retrieve vs ok i)).mono
        (fun o m => m.elim id (fun h => upper o (.inr h))) (fun _ => id)
    exact (hx.bind (Q := normal result) (b := out)
      (f := Fatal.thenDo fun vs => Fatal.bind key fun i => Fatal.index "bounds" vs i)
      (fun s ok => by cases s with
        | error => trivial
        | ok vs => exact hit vs ok)).mono
      (fun o m => m.elim id (fun h => upper o (.inl h))) (fun _ => id)

end Fresh.Effect.ScriptRows.ListFlow
