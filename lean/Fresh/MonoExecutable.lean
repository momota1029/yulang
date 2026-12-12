import Fresh.MonoDense
import Fresh.MonoSearchCost

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

def Program.runDense (p : Program) (depth : Nat) :=
  let code := p.image.load
  p.body.interpret (fun i _ => code.run i depth) 0 p.captured (Poly.frame p.captured)

variable {p : Program} {fs : Functions}

theorem interpret_eq (valid : p.image.Linked) (depth) (b : Client fs) (idx env s)
    (pos : ∀ j a, b.entries[j]? = some a → p.image.entries[idx+j]? = some a) :
    b.interpret (fun i _ => p.image.load.run i depth) idx env s =
    b.interpret (fun _ a => a.run (eval p.code depth)) idx env s := by
  induction b generalizing s idx with
  | result => rfl
  | letVal _ _ _ ih | call _ _ _ _ ih | apply _ _ _ _ ih =>
    simp only [Client.entries] at pos
    simp only [Client.interpret,ih _ _ pos]
  | invoke x a arg b ih =>
    have head : p.image.entries[idx]? = some a := pos 0 a rfl
    have tail (j u) (h : b.entries[j]? = some u) : p.image.entries[idx+1+j]? = some u := by
      rw [show idx+1+j = idx+(j+1) by omega]
      exact pos (j+1) u h
    simp only [Client.interpret,dense_eq valid,head,ih _ _ tail]

theorem runDense_eq (valid : p.image.Linked) (depth) : p.runDense depth = p.run depth := by
  apply interpret_eq valid
  intro j a h
  rw [Nat.zero_add]
  exact h

variable {e : Rec.Module} {r : Result e.block.size}

theorem runDense_correct (out : compile e = some p) (mem : r ∈ e.infer) (depth) :
    p.runDense depth = e.run r depth :=
  (runDense_eq (linked out) depth).trans (correct out mem depth)

theorem runDense_checked {cs mask} (out : compileChecked e cs mask = some p)
    (mem : r ∈ e.check cs mask) (depth) : p.runDense depth = e.run r depth :=
  (runDense_eq (checked_linked out) depth).trans (checked_correct out mem depth)

open Joint

theorem runDense_closed {cs} (out : compileChecked e cs (.only []) = some p)
    (mem : r ∈ e.check cs (.only [])) (depth) :
    ∃ v, handleAll (p.runDense depth) (cs.map Catcher.arm) = .done v ∧ Post r.report.Supports v ∧
      ∀ {n : Nat} (z : Effect.Zone n) (i : Fin n),
        under z i (Joint.trace z (p.runDense depth)) cs = .ret (some v) := by
  rw [runDense_checked out mem]
  exact e.closed mem depth

end Fresh.Mono
