import Fresh.ScalarWork

/-! Backward propagation of scalar requirements. Each slot is either
    unused or has a two-bit mask. A read with both bits set still needs
    a definition. A lexical binder temporarily hides the outer mask. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Fresh.Mono

structure Mask where
  num : Bool
  bit : Bool
  deriving Repr, DecidableEq

namespace Mask
def any : Mask := ⟨true,true⟩
def number : Mask := ⟨true,false⟩

def test (m : Mask) : Scalar → Bool
  | .int => m.num
  | .bool => m.bit

def both (a b : Mask) := Mask.mk (a.num && b.num) (a.bit && b.bit)

@[simp] theorem any_test (c) : test any c = true := by cases c <;> rfl
@[simp] theorem number_test (c) : test number c = true ↔ c = .int := by cases c <;> decide
@[simp] theorem both_test (a b c) :
    test (both a b) c = true ↔ test a c = true ∧ test b c = true := by
  cases c <;> simp [both,test]

end Mask

structure Needs where
  ok : Bool := true
  slots : Index (Option Mask) := .empty

namespace Needs

def get (q : Needs) (i) := (q.slots.read i).join
def allow (q : Needs) (i) := (q.get i).getD Mask.any
def put (q : Needs) (i v) := {q with slots := q.slots.write i v}
def clear (q : Needs) (i) := q.put i none
def require (q : Needs) (i m) := q.put i (some ((q.allow i).both m))
def guard (q : Needs) (b) := {q with ok := b && q.ok}

def Holds (m : Option Mask) (v : Option Scalar) :=
  ∀ r, m = some r → ∃ c, v = some c ∧ r.test c = true

def Fits (q : Needs) (env : Env) := q.ok = true ∧ ∀ i, Holds (q.get i) (env i)

variable (q : Needs) (env : Env) (i : Nat)

theorem none_holds (c) : Holds none c := by simp [Holds]

theorem allow_eq (c) : (q.allow i).test c = true ↔ Holds (q.get i) (some c) := by
  unfold allow
  cases q.get i <;> simp [Holds]

theorem put_fits (v) : (q.put i v).Fits env ↔
    (q.ok = true ∧ ∀ j, j ≠ i → Holds (q.get j) (env j)) ∧ Holds v (env i) := by
  have same : (q.put i v).get i = v := by simp [put,get]
  have other (j) (n : j ≠ i) : (q.put i v).get j = q.get j := by simp [put,get,n]
  constructor
  · rintro ⟨ok,h⟩
    exact ⟨⟨ok,fun j n => other j n ▸ h j⟩,by rw [← same]; exact h i⟩
  · rintro ⟨⟨ok,h⟩,now⟩
    refine ⟨ok,fun j => ?_⟩
    by_cases n : j = i
    · subst j; rw [same]; exact now
    · rw [other j n]; exact h j n

theorem clear_fits : (q.clear i).Fits env ↔
    q.ok = true ∧ ∀ j, j ≠ i → Holds (q.get j) (env j) := by
  rw [clear,put_fits,and_iff_left (none_holds _)]

theorem restore (v) :
    (q.put i v).Fits env ↔ (q.clear i).Fits env ∧ Holds v (env i) := by
  rw [put_fits,clear_fits]

theorem split : q.Fits env ↔ (q.clear i).Fits env ∧ Holds (q.get i) (env i) := by
  rw [clear_fits]
  constructor
  · rintro ⟨ok,h⟩; exact ⟨⟨ok,fun j _ => h j⟩,h i⟩
  · rintro ⟨⟨ok,h⟩,now⟩
    refine ⟨ok,fun j => ?_⟩
    by_cases n : j = i
    · subst j; exact now
    · exact h j n

theorem clear_save (c) :
    (q.clear i).Fits (save env i c) ↔ (q.clear i).Fits env := by
  rw [clear_fits,clear_fits]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro n
  simp [save,overlay,single,Ne.symm n]

theorem save_fits (c) : q.Fits (save env i c) ↔
    (q.clear i).Fits env ∧ (q.allow i).test c = true := by
  rw [q.split _ i,clear_save,allow_eq]
  simp [save,overlay,single]

theorem require_fits (m) :
    (q.require i m).Fits env ↔ q.Fits env ∧ ∃ c, env i = some c ∧ m.test c = true := by
  rw [require,restore,q.split env i]
  cases h : env i with
  | none => simp [Holds]
  | some c =>
    simp only [show Holds (some ((q.allow i).both m)) (some c) ↔
      ((q.allow i).both m).test c = true by simp [Holds],Mask.both_test,allow_eq]
    simp [and_assoc]

theorem guard_fits (b) : (q.guard b).Fits env ↔ q.Fits env ∧ b = true := by
  simp only [guard,Fits,Bool.and_eq_true]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨b,c⟩,a⟩,fun ⟨⟨b,c⟩,a⟩ => ⟨⟨a,b⟩,c⟩⟩

@[simp] theorem empty_fits : ({} : Needs).Fits env := by simp [Fits,get,none_holds]

end Needs
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
