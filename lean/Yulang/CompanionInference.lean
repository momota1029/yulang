import Yulang.MethodInference

/-! §2.5, §4.6. Resolve nominal declarations and their ordered, nonrecursive
members before inference. Methods are let-bound once, including unused methods.
The caller supplies source references, not the layout of a method or its code. -/
namespace Yulang.UnifiedInference.CompanionInference

open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (SchemeEnv)
open FieldInference (Layout Term Program Artifact shapes)

variable {n : Nat} {Key Atom α : Type}

structure Header where
  owner : Nat
  first : Nat × Layout
  more : List (Nat × Layout)

def Header.labels (h : Header) := h.first.1 :: h.more.map Prod.fst

def Header.fields (h : Header) : Layout :=
  h.more.foldr (fun p k a => Layout.pair a (k p.2)) id h.first.2

def Header.receiver (h : Header) : Layout := .record h.owner h.fields

theorem Header.fits (h : Header) : FieldInference.Fits h.labels h.fields := by
  obtain ⟨owner, first, more⟩ := h
  induction more generalizing first with
  | nil => rfl
  | cons p tail ih => exact ih p

abbrev Name := Nat × Nat

structure Member (n : Nat) (Key Atom : Type) where
  name : Name
  body : Term n Key Atom

inductive Reference where
  | companion (name : Name)
  | role (id : Nat)

structure Decls (n : Nat) (Key Atom : Type) where
  roles : MethodInference.Decls n Key Atom
  headers : List Header
  members : List (Member n Key Atom)
  references : Nat → Option Reference

variable (δ : Decls n Key Atom)

def header (owner : Nat) := δ.headers.find? fun h => h.owner == owner

def roles : MethodInference.Decls n Key Atom :=
  { δ.roles with fields := fun owner => (header δ owner).map Header.labels }

def ValidDecls := MethodInference.ValidDecls (roles δ)

def distinct : Bool :=
  decide (δ.headers.map Header.owner).Nodup &&
  δ.headers.all (fun h => decide h.labels.Nodup) &&
  decide (δ.members.map Member.name).Nodup

/-- The list starts at the most recently introduced declaration. -/
def offset (key : Name) : List Name → Option Nat
  | [] => none
  | h :: t => if key = h then some 0 else (offset key t).map Nat.succ

theorem offset_exact (key : Name) (names : List Name) (i : Nat) (unique : names.Nodup) :
    offset key names = some i ↔ names[i]? = some key := by
  induction names generalizing i with
  | nil => simp [offset]
  | cons h t ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp unique
    cases i with
    | zero =>
      by_cases same : key = h
      · simp [offset, same]
      · cases he : offset key t <;> simp [offset, same, he, Ne.symm same]
    | succ i =>
      by_cases same : key = h
      · subst key
        simp only [offset, ite_true, List.getElem?_cons_succ]
        exact iff_of_false (by simp) (fun hit => absent (List.mem_of_getElem? hit))
      · simp [offset, same, ih i rest]

/-- Shift free indices over the declaration block, keeping lam, let and
both handler contexts distinct. Method references point below local binders. -/
def link (names : List Name) (depth : Nat) : Term n Key Atom → Option (Term n Key Atom)
  | .var i => some (.var (if i < depth then i else i + names.length))
  | .head id => do
    match ← δ.references id with
    | .role index => return .head index
    | .companion key => return .var (depth + (← offset key names))
  | .lit v => some (.lit v)
  | .pair x y => return .pair (← link names depth x) (← link names depth y)
  | .field x k => return .field (← link names depth x) k
  | .record k x => return .record k (← link names depth x)
  | .letE x y => return .letE (← link names depth x) (← link names (depth+1) y)
  | .lam l x => return .lam l (← link names (depth+1) x)
  | .app f x => return .app (← link names depth f) (← link names depth x)
  | .request k x => return .request k (← link names depth x)
  | .boundary b x => return .boundary b (← link names depth x)
  | .handler k x y z => do
    let action ← link names depth x
    return .handler k action (← link names (depth+1) y) (← link names (depth+2) z)

theorem member_exact (names : List Name) (depth id i : Nat) (key : Name)
    (ref : δ.references id = some (.companion key)) (unique : names.Nodup) :
    link δ names depth (.head id) = some (.var (depth + i)) ↔ names[i]? = some key := by
  rw [← offset_exact key names i unique]
  cases h : offset key names <;> simp [link, ref, h]

def entry (names : List Name) (depth : Nat) : Program n Key Atom → Option (Program n Key Atom)
  | .last x => return .last (← link δ names depth x)
  | .bind x rest => return .bind (← link δ names depth x) (← entry names (depth+1) rest)

variable (src : Program n Key Atom)

inductive Placed : List Name → List (Member n Key Atom) → Program n Key Atom → Prop where
  | done : entry δ names 0 src = some p → Placed names [] p
  | member : header δ m.name.1 = some h → link δ names 1 m.body = some f →
      Placed (m.name :: names) ms p →
      Placed names (m :: ms) (.bind (.lam h.receiver f) p)

def place (names : List Name) : List (Member n Key Atom) → Option (Program n Key Atom)
  | [] => entry δ names 0 src
  | m :: ms => do
    let h ← header δ m.name.1
    let f ← link δ names 1 m.body
    return .bind (.lam h.receiver f) (← place (m.name :: names) ms)

theorem place_exact (names : List Name) (ms : List (Member n Key Atom)) (p : Program n Key Atom) :
    place δ src names ms = some p ↔ Placed δ src names ms p := by
  induction ms generalizing names p with
  | nil =>
    constructor
    · exact Placed.done
    · intro h; cases h with | done e => exact e
  | cons m ms ih =>
    constructor
    · intro e
      obtain ⟨h, found, more⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨f, body, rest⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨tail, ok, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj eq
      exact .member found body ((ih _ _).mp ok)
    · intro h
      cases h with
      | member found body tail => simp [place, found, body, (ih _ _).mpr tail]

variable [DecidableEq Key]

def infer (Γ : List Layout) (ctx : SchemeEnv Key (Fin n) α) :=
  if distinct δ then (place δ src [] δ.members).bind (MethodInference.infer (roles δ) Γ ctx)
  else none

theorem sound (Γ : List Layout) (ctx : SchemeEnv Key (Fin n) α)
    (out : Artifact n Key Atom Γ α) (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ) (ok : infer δ src Γ ctx = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth (eval env out.code) ∧ distinct δ ∧
    ∃ p block, Placed δ src [] δ.members p ∧
      FieldInference.Compiles (MethodInference.declarations (roles δ)) Γ p out.layout block ∧ code block = out.code ∧
      ∀ id h, (MethodInference.declarations (roles δ)).lookup id = some h →
        ∃ g, δ.roles.references id = some g ∧ MethodInference.Linked (roles δ) g h := by
  unfold infer at ok
  split at ok
  next nodup =>
    obtain ⟨p, installed, success⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨safe, block, compiled, erased, refs⟩ :=
      MethodInference.sound (roles δ) Γ ctx p out ρ c env depth valid success typed inputs
    refine ⟨safe, nodup, p, block, (place_exact δ src _ _ _).mp installed,
      compiled, erased, ?_⟩
    intro id h found
    obtain ⟨g, _, ref, linked, _⟩ := refs id h found
    exact ⟨g, ref, linked⟩
  next => contradiction

private def sample : Decls 1 Nat Nat where
  roles := MethodInference.exampleDecls 0 5
  headers := [⟨5,(40,.arrow .atom .atom),[]⟩]
  members := [⟨(5,1), .app (.field (.var 0) 40) (.lit 0)⟩,
    ⟨(5,2), .handler 7 (.app (.head 1) (.var 0)) (.var 0) (.app (.var 1) (.var 0))⟩]
  references i := some (.companion (5,i))

private def run (ds : Decls 1 Nat Nat) (i : Nat) (owner := 5) : Option (Bool × Nat) :=
  let p : Program 1 Nat Nat := Program.last (.app (.head i) (.record owner (.lam .atom (.request 7 (.lit 9)))))
  match infer (α := Empty) ds p [] [] with
  | some ⟨.atom,e,_⟩ =>
    match eval Env.nil e with
    | .pure v => some (true,v)
    | .request m _ _ => some (false,m.key)
  | _ => none

#guard run sample 1 == some (false,7)
#guard run sample 2 == some (true,9)
#guard (run sample 2 6).isNone
#guard (run sample 3).isNone
#guard (run { sample with members := sample.members ++ sample.members } 1).isNone
#guard (run { sample with members := ⟨(5,3), .field (.var 0) 41⟩ :: sample.members } 1).isNone

end Yulang.UnifiedInference.CompanionInference
