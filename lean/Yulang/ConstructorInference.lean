import Yulang.ConstructorColumns
import Yulang.FieldInference

/-! §3b, §4.5. The owner is resolved before checking the arms. Each
constructor has a finite set of payload tests (by position or field).
Generate scoped axes instead of requiring a proof of scoping from the
caller. Dispatch tests only the chosen constructor's payload. -/
namespace Yulang.UnifiedInference.ConstructorInference

open Fresh.ProductCoverage.Matrix
open Fresh.ProductCoverage.Matrix.ConstructorColumns
open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (SchemeEnv)
open FieldInference (Layout Artifact Program Decls shapes)

variable {m n : Nat} {B : Type} {Key Atom α : Type}

def mask (live : B → Bool) : Axis B → Axis B
  | .bits test => .bits fun r b => !live r || test r b
  | .ranges spans => .ranges fun r => if live r then spans r else [⟨none,none⟩]
  | .pair x y => .pair (mask live x) (mask live y)
  | .optional missing a => .optional (fun r => !live r || missing r) (mask live a)

def liftInput (live : B → Bool) :
    (a : Axis B) → a.Domain → (mask live a).Domain
  | .bits _, x => x
  | .ranges _, x => x
  | .pair a b, x => (liftInput live a x.1, liftInput live b x.2)
  | .optional _ a, x => x.map (liftInput live a)

theorem active (live : B → Bool) (a : Axis B) (r : B) (on : live r = true) :
    ∀ x, (mask live a).accept r (liftInput live a x) = a.accept r x := by
  induction a with
  | bits test => intro x; simp [mask, liftInput, Axis.accept, on]
  | ranges spans => intro x; simp [mask, liftInput, Axis.accept, on]
  | pair x y ix iy =>
    rintro ⟨l,h⟩
    exact congr (congrArg Bool.and (ix l)) (iy h)
  | optional missing a ih =>
    rintro (_ | x)
    · simp [mask, liftInput, Axis.accept, on]
    · exact ih x

theorem masked (live : B → Bool) (a : Axis B) (r : B) (off : live r = false) :
    ∀ x, (mask live a).accept r x = true := by
  induction a with
  | bits test => intro x; simp [mask, Axis.accept, off]
  | ranges spans => intro x; simp [mask, Axis.accept, off, hit]
  | pair x y ix iy =>
    rintro ⟨l,h⟩
    exact Bool.and_eq_true_iff.mpr ⟨ix l, iy h⟩
  | optional missing a ih =>
    rintro (_ | x)
    · simp [mask, Axis.accept,off]
    · exact ih x

variable (tag : B → Option (Fin (m+1))) (cs : List (Column m B))
    (rows : List B) (guarded : B → Bool)

def scopedColumns : List (Column m B) :=
  cs.map fun c => (c.1, mask (fun r => decide (tag r = some c.1)) c.2)

theorem scope_ok : Scoped tag (scopedColumns tag cs) := by
  intro c mem r off
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  exact masked _ p.2 r (decide_eq_false off)

def accepts : (as : List (Axis B)) → B → Input as → Bool
  | [], _, _ => true
  | a :: as, r, x => a.accept r x.1 && accepts as r x.2

theorem accepts_iff (as : List (Axis B)) (r : B) (x : Input as) :
    accepts as r x = true ↔ Matches as r x := by
  induction as with
  | nil => simp [accepts, Matches]
  | cons a as ih => simp [accepts, Matches, ih]

def covers := unguarded (compile tag [] [] (scopedColumns tag cs)) rows guarded

variable (passed : B → Bool) (i : Fin (m+1))
    (x : Input (selected [] i (scopedColumns tag cs)))

def admits (r : B) : Bool :=
  (tag r).all (· == i) && accepts _ r x && (!guarded r || passed r)

theorem admits_iff (r : B) : admits tag cs guarded passed i x r = true ↔
    Fits tag i r ∧ Matches _ r x ∧ (guarded r = false ∨ passed r = true) := by
  cases h : tag r <;> simp [admits,h,Fits,accepts_iff,and_assoc]

theorem dispatch (ok : covers tag cs rows guarded = true) :
    ∃ r, rows.find? (admits tag cs guarded passed i x) = some r := by
  obtain ⟨r,mem,g,_,fits,hit⟩ :=
    (exact_coverage tag [] [] _ rows guarded (scope_ok tag cs)).mp ok i () x
  have yes := (admits_iff tag cs guarded passed i x r).mpr ⟨fits,hit,Or.inl g⟩
  cases found : rows.find? (admits tag cs guarded passed i x) with
  | none => exact False.elim (by simpa [yes] using List.find?_eq_none.mp found r mem)
  | some a => exact ⟨a,rfl⟩

variable [DecidableEq Key]
variable (δ : Decls n Key Atom) (Γ : B → List Layout)
    (ctx : B → SchemeEnv Key (Fin n) α) (body : B → Program n Key Atom)

def checked : Bool :=
  covers tag cs rows guarded &&
  rows.all (fun r => (FieldInference.infer δ (Γ r) (ctx r) (body r)).isSome)

theorem sound (ok : checked tag cs rows guarded δ Γ ctx body = true) :
    ∃ r, rows.find? (admits tag cs guarded passed i x) = some r ∧
      Fits tag i r ∧ Matches _ r x ∧ (guarded r = false ∨ passed r = true) ∧
      ∃ a : Artifact n Key Atom (Γ r) α, FieldInference.infer δ (Γ r) (ctx r) (body r) = some a ∧
      ∀ (ρ : α → CoreComp n Key) (c : CoreComp n Key)
        (env : Env (Tree n Key Atom) (shapes (Γ r))) (depth : Nat),
        Instance a.scheme ρ c → EnvRel (ctx r) ρ env → SafePrefix c depth (eval env a.code) := by
  obtain ⟨coverage,typed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,found⟩ := dispatch tag cs rows guarded passed i x coverage
  obtain ⟨fits,hit,g⟩ := (admits_iff tag cs guarded passed i x r).mp (List.find?_some found)
  obtain ⟨a,inferred⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp typed) r (List.mem_of_find?_eq_some found))
  exact ⟨r,found,fits,hit,g,a,inferred,FieldInference.sound inferred⟩

section Checks

-- The first two rows cover both Booleans of one constructor. Tests for
-- the other constructor would reject both rows without the mask.
private def owner (r : Nat) : Option (Fin 2) := some (if r < 2 then 0 else 1)
private def columns : List (Column 1 Nat) :=
  [(0, .bits fun r b => (r == 0 && b) || (r == 1 && !b)),
   (0, .ranges fun r => if r < 2 then [⟨none,none⟩] else []),
   (1, .bits fun r _ => r == 2)]
#guard covers owner columns [0,1,2] (fun _ => false)
#guard !covers owner columns [0,1,2] (· == 1)
#guard !covers owner columns [0,1] (fun _ => false)
#guard [0,1,2].find? (admits owner columns (· == 0) (fun _ => true) 0 (true,(0 : Int),())) == some 0

private def exampleDecls : Decls 1 Nat Nat where
  fields id := if id = 0 then some [10,11] else some [7]
  lookup _ := none

private def testBody (label : Nat) (r : Nat) : Program 1 Nat Nat :=
  if r < 2 then .last (.field (.record 0 (.pair (.lit 1) (.lit 2))) 11)
  else .last (.field (.record 1 (.lit 3)) label)

#guard checked (α := Empty) owner columns [0,1,2] (fun _ => false)
  exampleDecls (fun _ => []) (fun _ => []) (testBody 7)
#guard !checked (α := Empty) owner columns [0,1,2] (fun _ => false)
  exampleDecls (fun _ => []) (fun _ => []) (testBody 11)

end Checks
end Yulang.UnifiedInference.ConstructorInference
