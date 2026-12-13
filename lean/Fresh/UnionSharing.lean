import Fresh.UnionMono

/-! A body has the same stack instructions at each input kind. Only
    call operands differ. Factor those operands into a vector in program
    order, including both branches and the saved continuation. -/
namespace Fresh.Interval.UnionFlow.Specialize

def skeleton : Code → Code
  | .ret => .ret
  | .stop => .stop
  | .action p k => .action p (skeleton k)
  | .load i k => .load i (skeleton k)
  | .push v k => .push v (skeleton k)
  | .save i b k => .save i (skeleton b) (skeleton k)
  | .call _ k => .call 0 (skeleton k)
  | .op op k => .op op (skeleton k)
  | .test a b k => .test (skeleton a) (skeleton b) (skeleton k)
  | .index r k => .index r (skeleton k)
  | .cast c k => .cast c (skeleton k)
  | .display k => .display (skeleton k)

def operands : Code → List Nat → List Nat
  | .ret,tail | .stop,tail => tail
  | .load _ k,tail | .action _ k,tail | .push _ k,tail | .op _ k,tail | .index _ k,tail | .cast _ k,tail | .display k,tail => operands k tail
  | .save _ b k,tail => operands b (operands k tail)
  | .call i k,tail => i :: operands k tail
  | .test a b k,tail => operands a (operands b (operands k tail))

def refill : Code → List Nat → Option (Code × List Nat)
  | .ret,xs => some (.ret,xs)
  | .stop,xs => some (.stop,xs)
  | .action p k,xs => (refill k xs).map fun (q,r) => (.action p q,r)
  | .load i k,xs => (refill k xs).map fun (q,r) => (.load i q,r)
  | .push v k,xs => (refill k xs).map fun (q,r) => (.push v q,r)
  | .op op k,xs => (refill k xs).map fun (q,r) => (.op op q,r)
  | .index view k,xs => (refill k xs).map fun (q,r) => (.index view q,r)
  | .cast c k,xs => (refill k xs).map fun (q,r) => (.cast c q,r)
  | .display k,xs => (refill k xs).map fun (q,r) => (.display q,r)
  | .call _ k,i::xs => (refill k xs).map fun (q,r) => (.call i q,r)
  | .call ..,[] => none
  | .save i b k,xs => do
    let (u,ys) ← refill b xs
    let (q,r) ← refill k ys
    return (.save i u q,r)
  | .test a b k,xs => do
    let (u,ys) ← refill a xs
    let (v,zs) ← refill b ys
    let (q,r) ← refill k zs
    return (.test u v q,r)

theorem refill_operands (c xs) : refill (skeleton c) (operands c xs) = some (c,xs) := by
  induction c generalizing xs <;>
    simp [refill,skeleton,operands, *]

theorem operands_bound (c xs) :
    (operands c xs).length ≤ words c + xs.length := by
  induction c generalizing xs with
  | ret | stop => simp [operands,words]
  | action p k ih =>
    have := ih xs
    simp only [operands,words]; omega
  | load _ k ih | push _ k ih | op _ k ih | index _ k ih | cast _ k ih | display k ih | call _ k ih =>
    have h := ih xs
    simp only [operands,words,List.length_cons]
    omega
  | save _ b k ib ik =>
    have := ik xs
    have := ib (operands k xs)
    simp only [operands,words]
    omega
  | test a b k ia ib ik =>
    have := ik xs
    have := ib (operands k xs)
    have := ia (operands b (operands k xs))
    simp only [operands,words]
    omega

theorem shared (b l e) {k h} (eq : skeleton k = skeleton h) :
    skeleton (emit (plan b l e).body k) = skeleton (emit e h) := by
  induction e generalizing l k h with
  | lit | action | read => simp [plan,emit,skeleton,eq]
  | bind _ _ _ ia ib =>
    apply ia
    simp only [skeleton,eq]
    rw [ib _ rfl]
  | ascribe _ _ _ ih | call _ _ _ ih | index _ _ _ ih | display _ _ ih =>
    apply ih
    simp only [skeleton,eq]
  | binary _ _ _ _ ia ib =>
    apply ia
    apply ib
    simp only [skeleton,eq]
  | branch _ _ _ _ ic ia ib =>
    apply ic
    simp only [skeleton,eq]
    rw [ia _ rfl,ib _ rfl]
  | cover _ _ _ ih => exact ih _ eq
  | abort _ _ ih => exact ih _ rfl

theorem skeleton_size (c) : words (skeleton c) = words c := by
  induction c <;> simp only [words,skeleton, *]

theorem plan_calls (b l e) :
    (plan b l e).body.targets.length = e.targets.length := by
  induction e generalizing l <;> simp [plan,Expr.targets, *]

/-- An explicit stop can drop some later calls, but emission never
    duplicates a call site, even after a branch with two returns. -/
theorem call_sites (e : Expr) (k xs) :
    (operands (emit e k) xs).length ≤ e.targets.length + (operands k xs).length := by
  induction e generalizing k xs with
  | lit | action | read => simp [operands,emit,Expr.targets]
  | bind i a b ia ib =>
    refine Nat.le_trans (ia (.save i (emit b .ret) k) xs) ?_
    have := ib .ret (operands k xs)
    simp only [operands,Expr.targets,List.length_append] at this ⊢
    omega
  | call x i a ih =>
    refine Nat.le_trans (ih (.call i k) xs) ?_
    simp only [operands,Expr.targets,List.length_cons]; omega
  | binary x op a b ia ib =>
    refine Nat.le_trans (ia (emit b (.op op k)) xs) ?_
    have := ib (.op op k) xs
    simp only [operands,Expr.targets,List.length_append] at this ⊢
    omega
  | branch x c a b ic ia ib =>
    refine Nat.le_trans (ic (.test (emit a .ret) (emit b .ret) k) xs) ?_
    have l := ia .ret (operands (emit b .ret) (operands k xs))
    have r := ib .ret (operands k xs)
    simp only [operands,Expr.targets,List.length_append] at l r ⊢
    omega
  | cover _ _ _ ih =>
    have := ih k xs
    simp only [emit,Expr.targets,List.length_append]; omega
  | ascribe _ ks _ ih => exact ih (.cast (castTo ks) k) xs
  | index x r a ih => exact ih (.index r k) xs
  | display x a ih => exact ih (.display k) xs
  | abort x a ih =>
    have := ih .stop xs
    have keep (c : Code) (ys : List Nat) : ys.length ≤ (operands c ys).length := by
      induction c generalizing ys with
      | ret | stop => exact Nat.le_refl _
      | action _ k ik | push _ k ik | load _ k ik | op _ k ik | index _ k ik | cast _ k ik | display k ik => exact ik ys
      | call _ k ik => exact Nat.le_succ_of_le (ik ys)
      | save _ b k ib ik => exact Nat.le_trans (ik ys) (ib _)
      | test p q k ip iq ik => exact Nat.le_trans (ik ys) (Nat.le_trans (iq _) (ip _))
    exact Nat.le_trans this (Nat.add_le_add_left (keep k xs) _)

end Fresh.Interval.UnionFlow.Specialize
