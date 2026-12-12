import Fresh.ScalarSelect

/-! Count the expression and statement nodes examined by one direct
    client check. A lookup, binding, or signature comparison is one
    local operation. This count excludes solving the group's exports. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local

abbrev Work := Option Scalar × Nat

def size : Term → Nat
  | .num _ | .bit _ | .var _ => 1
  | .zero a => size a + 1
  | .add a b | .bind _ a b => size a + size b + 1

def measure (env : Env) : Term → Work
  | .num _ => (some .int,1)
  | .bit _ => (some .bool,1)
  | .var i => (env i,1)
  | .zero a =>
    let (x,n) := measure env a
    (if x = some .int then some .bool else none,n+1)
  | .add a b =>
    let (x,n) := measure env a
    if x = some .int then
      let (y,m) := measure env b
      (if y = some .int then some .int else none,n+m+1)
    else (none,n+1)
  | .bind i a b =>
    let (x,n) := measure env a
    match x with
    | none => (none,n+1)
    | some c =>
      let (y,m) := measure (save env i c) b
      (y,n+m+1)

theorem measure_spec (env : Env) (a : Term) :
    (measure env a).1 = check env a ∧ (measure env a).2 ≤ size a := by
  induction a generalizing env with
  | num | bit | var => exact ⟨rfl,Nat.le_refl _⟩
  | zero a ih =>
    simp only [measure,check,size,(ih env).1]
    exact ⟨trivial,Nat.add_le_add_right (ih env).2 _⟩
  | add a b ia ib =>
    have ha := ia env
    have hb := ib env
    simp only [measure,check,size,ha.1,hb.1]
    by_cases h : check env a = some .int <;> simp [h] <;> omega
  | bind i a b ia ib =>
    have ha := ia env
    simp only [measure,check,size,ha.1]
    cases check env a with
    | none => exact ⟨rfl,by dsimp; omega⟩
    | some c =>
      have hb := ib (save env i c)
      exact ⟨hb.1,by dsimp; omega⟩

def nodes : Uses [] → Nat
  | .letVal _ a b | .invoke _ _ a b => size a + nodes b + 1
  | _ => 1

def cost (env : Env) : Uses [] → Route → Work
  | .result i, [] => (env i,1)
  | .letVal i a b, r =>
    let (x,n) := measure env a
    match x with
    | none => (none,n+1)
    | some c =>
      let (y,m) := cost (save env i c) b r
      (y,n+m+1)
  | .invoke i j a b, (l,sig) :: r =>
    if j = l then
      let (x,n) := measure env a
      if x = some sig.arg then
        let (y,m) := cost (save env i sig.out) b r
        (y,n+m+1)
      else (none,n+1)
    else (none,1)
  | _, _ => (none,1)

theorem linear (env : Env) (b : Uses []) (r) :
    (cost env b r).1 = run env b r ∧ (cost env b r).2 ≤ nodes b := by
  induction b generalizing env r with
  | result | apply => cases r <;> exact ⟨rfl,Nat.le_refl _⟩
  | call _ i => exact Fin.elim0 i
  | letVal i a b ih =>
    have ha := measure_spec env a
    simp only [cost,run,nodes,ha.1]
    cases check env a with
    | none => exact ⟨rfl,by dsimp; omega⟩
    | some c =>
      have hb := ih (save env i c) r
      exact ⟨hb.1,by dsimp; omega⟩
  | invoke i j a b ih =>
    cases r with
    | nil => exact ⟨rfl,Nat.le_add_left _ _⟩
    | cons d r =>
      obtain ⟨l,sig⟩ := d
      have ha := measure_spec env a
      have hb := ih (save env i sig.out) r
      by_cases h : j = l
      · by_cases ok : check env a = some sig.arg <;>
          simp [cost,run,nodes,ha.1,h,ok,hb.1] <;> omega
      · simp [cost,run,nodes,h]

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
