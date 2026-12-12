import Fresh.ScalarNeeds
import Fresh.ScalarIndependent

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Independent

/-- Check an expression against the outputs allowed by its users. -/
def before : Term → Mask → Needs → Needs
  | .num _, m, q => q.guard (m.test .int)
  | .bit _, m, q => q.guard (m.test .bool)
  | .var i, m, q => q.require i m
  | .zero a, m, q => before a .number (q.guard (m.test .bool))
  | .add a b, m, q => before a .number (before b .number (q.guard (m.test .int)))
  | .bind i a b, m, q =>
    let t := before b m (q.clear i)
    before a (t.allow i) (t.put i (q.get i))

theorem before_exact (a env m q) :
    (before a m q).Fits env ↔
      q.Fits env ∧ ∃ c, check env a = some c ∧ m.test c = true := by
  induction a generalizing env m q with
  | num | bit => simp [before,check,Needs.guard_fits]
  | var i => exact Needs.require_fits ..
  | zero a ih =>
    simp only [before,ih,Needs.guard_fits,Mask.number_test,check]
    split <;> rename_i h <;> simp [h]
  | add a b ia ib =>
    simp only [before,ia,ib,Needs.guard_fits,Mask.number_test,check]
    by_cases l : check env a = some .int <;> by_cases r : check env b = some .int <;> simp [l,r]
  | bind i a b ia ib =>
    let t := before b m (q.clear i)
    change (before a (t.allow i) (t.put i (q.get i))).Fits env ↔ _
    rw [ia,Needs.restore,q.split env i]
    simp only [check,Option.bind_eq_some_iff]
    have body (c) : (t.clear i).Fits env ∧ (t.allow i).test c = true ↔
        (q.clear i).Fits env ∧ ∃ d, check (save env i c) b = some d ∧ m.test d = true := by
      rw [← Needs.save_fits]
      unfold t; rw [ib,Needs.clear_save]
    constructor
    · rintro ⟨⟨rest,outer⟩,c,ok,h⟩
      obtain ⟨fit,d,run,w⟩ := (body c).mp ⟨rest,h⟩
      exact ⟨⟨fit,outer⟩,d,⟨c,ok,run⟩,w⟩
    · rintro ⟨⟨fit,outer⟩,d,⟨c,ok,run⟩,w⟩
      obtain ⟨rest,h⟩ := (body c).mpr ⟨fit,d,run,w⟩
      exact ⟨⟨rest,outer⟩,c,ok,h⟩

def viable (t : Profiles) (i : Nat) (m : Mask) (c : Scalar) (s : Signature) :=
  decide (s ∈ offered t i) && decide (c = s.arg) && m.test s.out

def inputs (t : Profiles) (i : Nat) (m : Mask) : Mask :=
  ⟨signatures.any (viable t i m .int),signatures.any (viable t i m .bool)⟩

theorem inputs_exact (t i m c) :
    (inputs t i m).test c = true ↔
      ∃ s ∈ offered t i, c = s.arg ∧ m.test s.out = true := by
  cases c <;> simp [inputs,Mask.test,List.any_eq_true,viable,exhaustive,and_assoc]

structure Back where
  need : Needs
  outputs : List Mask

/-- One saved result mask per invocation, in source order. -/
def backward (t : Profiles) : Uses [] → Back
  | .result i => ⟨({} : Needs).require i .any,[]⟩
  | .letVal i a b =>
    let tail := backward t b
    ⟨before a (tail.need.allow i) (tail.need.clear i),tail.outputs⟩
  | .invoke i j a b =>
    let tail := backward t b
    let m := tail.need.allow i
    ⟨before a (inputs t j m) (tail.need.clear i),m :: tail.outputs⟩
  | .apply .. => ⟨{ok := false},[]⟩

def Possible (t : Profiles) (env : Env) (b : Uses []) :=
  ∃ r, permits t r = true ∧ ∃ c, run env b r = some c

theorem permits_cons (t i s r) :
    permits t ((i,s)::r) = true ↔ s ∈ offered t i ∧ permits t r = true := by
  simp [permits]

theorem backward_exact (t env b) : (backward t b).need.Fits env ↔ Possible t env b := by
  induction b generalizing env with
  | result i =>
    simp only [backward,Needs.require_fits,Needs.empty_fits,true_and,Mask.any_test,and_true]
    constructor
    · rintro ⟨c,h⟩; exact ⟨[],rfl,c,h⟩
    · rintro ⟨_|_,_,c,h⟩
      · exact ⟨c,h⟩
      · contradiction
  | letVal i a b ih =>
    simp only [backward,before_exact,Possible,run,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨fit,c,ok,h⟩
      obtain ⟨r,p,d,l⟩ := (ih (save env i c)).mp ((Needs.save_fits ..).mpr ⟨fit,h⟩)
      exact ⟨r,p,d,c,ok,l⟩
    · rintro ⟨r,p,d,c,ok,l⟩
      obtain ⟨fit,h⟩ := (Needs.save_fits ..).mp ((ih (save env i c)).mpr ⟨r,p,d,l⟩)
      exact ⟨fit,c,ok,h⟩
  | invoke i j a b ih =>
    simp only [backward,before_exact,inputs_exact]
    constructor
    · rintro ⟨fit,c,ok,s,mem,rfl,h⟩
      obtain ⟨r,p,d,l⟩ := (ih (save env i s.out)).mp ((Needs.save_fits ..).mpr ⟨fit,h⟩)
      exact ⟨(j,s)::r,(permits_cons ..).mpr ⟨mem,p⟩,d,by simp [run,ok,l]⟩
    · rintro ⟨_|⟨⟨k,s⟩,r⟩,p,d,l⟩
      · contradiction
      rw [run] at l
      split at l
      next yes =>
        obtain ⟨rfl,ok⟩ := yes
        obtain ⟨mem,p⟩ := (permits_cons ..).mp p
        obtain ⟨fit,h⟩ := (Needs.save_fits ..).mp ((ih (save env i s.out)).mpr ⟨r,p,d,l⟩)
        exact ⟨fit,_,ok,s,mem,rfl,h⟩
      · contradiction
  | apply =>
    constructor
    · intro h; exact False.elim (Bool.false_ne_true h.1)
    · rintro ⟨_|_,_,_,h⟩ <;> contradiction
  | call _ i => exact Fin.elim0 i

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
