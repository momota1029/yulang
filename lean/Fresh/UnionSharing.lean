import Fresh.UnionMono

/-! A body has the same stack instructions at each input kind. Only
    call operands differ. Factor those operands into a vector in program
    order, including both branches and the saved continuation. -/
namespace Fresh.Interval.UnionFlow.Specialize

def skeleton : Code → Code
  | .ret => .ret
  | .stop => .stop
  | .load i k => .load i (skeleton k)
  | .push v k => .push v (skeleton k)
  | .save i b k => .save i (skeleton b) (skeleton k)
  | .call _ k => .call 0 (skeleton k)
  | .op op k => .op op (skeleton k)
  | .test a b k => .test (skeleton a) (skeleton b) (skeleton k)
  | .display k => .display (skeleton k)

def operands : Code → List Nat → List Nat
  | .ret,tail | .stop,tail => tail
  | .load _ k,tail | .push _ k,tail | .op _ k,tail | .display k,tail => operands k tail
  | .save _ b k,tail => operands b (operands k tail)
  | .call i k,tail => i :: operands k tail
  | .test a b k,tail => operands a (operands b (operands k tail))

def refill : Code → List Nat → Option (Code × List Nat)
  | .ret,xs => some (.ret,xs)
  | .stop,xs => some (.stop,xs)
  | .load i k,xs => (refill k xs).map fun (q,r) => (.load i q,r)
  | .push v k,xs => (refill k xs).map fun (q,r) => (.push v q,r)
  | .op op k,xs => (refill k xs).map fun (q,r) => (.op op q,r)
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
  | load _ k ih | push _ k ih | op _ k ih | display k ih | call _ k ih =>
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
  | lit | read => simp [plan,emit,skeleton,eq]
  | bind _ _ _ ia ib =>
    apply ia
    simp only [skeleton,eq]
    rw [ib _ rfl]
  | call _ _ _ ih | display _ _ ih =>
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
  | abort _ _ ih => exact ih _ rfl

end Fresh.Interval.UnionFlow.Specialize
