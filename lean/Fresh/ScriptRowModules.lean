import Fresh.ModuleScope
import Fresh.ScriptRows

/-! §§2.2–4, 5.4. A qualified path selects an export of a reachable
    module. Locals, explicit aliases and globs use lexical lookup.
    The selected declaration, not the spelling of the use, owns the
    row graph. Only the formal rows move at instantiation. -/
namespace Fresh.Effect.ScriptRows.Modules
open Fresh.ModuleScope

inductive Ref
  | lexical (scopes : List (Frame Nat))
  | qualified (access : Access) (decl : Nat)

def resolve : Ref → Result Nat
  | .lexical scopes => ModuleScope.search scopes
  | .qualified a i => if visible .sameBand a then .found i else .missing

def Points (d : Nat) : Ref → Prop
  | .lexical scopes => ∃ before f after, scopes = before ++ f :: after ∧
      (∀ x ∈ before, Frame.answer x = .missing) ∧ Frame.answer f = .found d
  | .qualified a i => (a = .band ∨ a = .publicName) ∧ i = d

theorem resolved (ref : Ref) (d : Nat) : resolve ref = .found d ↔ Points d ref := by
  cases ref with
  | lexical scopes => exact nearest scopes (.found d) (by intro h; cases h)
  | qualified a i => cases a <;> simp [resolve,Points,visible]

structure Use where
  ref : Ref
  port : Nat
  offset : Nat

variable (graphs : Nat → Graph)

def link (u : Use) : Option (List Atom) :=
  match resolve u.ref with
  | .found d => some (((graphs d).solve u.port).map (Atom.fresh u.offset))
  | _ => none

theorem selected (u : Use) (d : Nat) (ok : Points d u.ref) :
    link graphs u = some (((graphs d).solve u.port).map (Atom.fresh u.offset)) := by
  simp [link,(resolved _ _).mpr ok]

theorem aliases (a b : Ref) (d : Nat) (ha : Points d a) (hb : Points d b) (i offset : Nat) :
    link graphs ⟨a,i,offset⟩ = link graphs ⟨b,i,offset⟩ := by
  rw [selected graphs _ d ha, selected graphs _ d hb]

theorem all_linked (uses : List Use) :
    (uses.mapM (link graphs)).isSome = true ↔ ∀ u ∈ uses, ∃ d, Points d u.ref := by
  induction uses with
  | nil => simp
  | cons u us ih =>
    have one : (link graphs u).isSome = true ↔ ∃ d, Points d u.ref := by
      simp only [← resolved]
      unfold link
      cases resolve u.ref <;> simp
    rw [List.forall_mem_cons, ← ih, ← one]
    simp only [List.mapM_cons]
    cases link graphs u <;> cases us.mapM (link graphs) <;> simp

variable {n : Nat}

/-- A mark at a use of a resolved export is exactly one forced by
    every solution for that use's input rows and the same captured rows.
    This includes cycles in the graph of the declaring component. -/
theorem exact (u : Use) (input shared : Nat → Row n) (m : Mark n) :
    (∃ atoms, link graphs u = some atoms ∧ ∃ a ∈ atoms, Atom.eval input shared a m) ↔
    ∃ d, Points d u.ref ∧ ∀ r, (graphs d).Model
      (Atom.eval (fun i => input (u.offset + i)) shared) r → r u.port m := by
  constructor
  · rintro ⟨atoms,h,a,mem,hit⟩
    unfold link at h
    cases eq : resolve u.ref with
    | found d =>
      rw [eq] at h
      cases h
      obtain ⟨b,bmem,rfl⟩ := List.mem_map.mp mem
      rw [instantiate] at hit
      exact ⟨d,(resolved _ _).mp eq,(Graph.exact ..).mp ⟨b,bmem,hit⟩⟩
    | _ => simp [eq] at h
  · rintro ⟨d,ok,forced⟩
    obtain ⟨b,bmem,hit⟩ := (Graph.exact ..).mpr forced
    refine ⟨_,selected graphs u d ok,_,List.mem_map.mpr ⟨b,bmem,rfl⟩,?_⟩
    rwa [instantiate]

end Fresh.Effect.ScriptRows.Modules
