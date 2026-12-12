import Fresh.ScalarTwoPass

/-! Count visited expression and statement nodes. Charge a scan of four
    signatures at full length even when it can stop early. Reads and writes
    of a name are primitive operations in this cost model. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Fresh.Interval Independent

def preCost : Term → Mask → Needs → Needs × Nat
  | .num _, m, q => (q.guard (m.test .int),1)
  | .bit _, m, q => (q.guard (m.test .bool),1)
  | .var i, m, q => (q.require i m,1)
  | .zero a, m, q =>
    let (p,n) := preCost a .number (q.guard (m.test .bool))
    (p,n+1)
  | .add a b, m, q =>
    let (u,n) := preCost b .number (q.guard (m.test .int))
    let (v,k) := preCost a .number u
    (v,k+n+1)
  | .bind i a b, m, q =>
    let (u,n) := preCost b m (q.clear i)
    let (v,k) := preCost a (u.allow i) (u.put i (q.get i))
    (v,k+n+1)

theorem preCost_eq (a m q) : preCost a m q = (before a m q,size a) := by
  induction a generalizing m q <;> simp_all only [preCost,before,size]

structure Workload (α : Type) where
  result : α
  visits : Nat
  signatures : Nat

def backCost (t : Profiles) : Uses [] → Workload Back
  | .result i => ⟨⟨({} : Needs).require i .any,[]⟩,1,0⟩
  | .letVal i a b =>
    let u := backCost t b
    let (q,n) := preCost a (u.result.need.allow i) (u.result.need.clear i)
    ⟨⟨q,u.result.outputs⟩,n+u.visits+1,u.signatures⟩
  | .invoke i j a b =>
    let u := backCost t b
    let m := u.result.need.allow i
    let (q,n) := preCost a (inputs t j m) (u.result.need.clear i)
    ⟨⟨q,m::u.result.outputs⟩,n+u.visits+1,u.signatures+2*signatures.length⟩
  | .apply .. => ⟨⟨{ok := false},[]⟩,1,0⟩

theorem backCost_spec (t b) :
    (backCost t b).result = backward t b ∧ (backCost t b).visits = nodes b ∧
    (backCost t b).signatures ≤ 8*b.crossings := by
  induction b with
  | result => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | apply => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | call _ i => exact Fin.elim0 i
  | letVal i a b ih =>
    simp only [backCost,backward,preCost_eq,ih.1,ih.2.1,nodes,Uses.crossings]
    exact ⟨trivial,trivial,ih.2.2⟩
  | invoke i j a b ih =>
    simp only [backCost,backward,preCost_eq,ih.1,ih.2.1,nodes,Uses.crossings,
      show signatures.length = 4 from rfl]
    exact ⟨trivial,trivial,by omega⟩

def forwardCost (t : Profiles) (env : Env) : Uses [] → List Mask → Workload (Option Answer)
  | .result i, [] => ⟨(env i).map ([],·),1,0⟩
  | .letVal i a b, ms =>
    let (c,n) := measure env a
    match c with
    | none => ⟨none,n+1,0⟩
    | some v =>
      let u := forwardCost t (save env i v) b ms
      ⟨u.result,n+u.visits+1,u.signatures⟩
  | .invoke i j a b, m::ms =>
    let (c,n) := measure env a
    match c with
    | none => ⟨none,n+1,0⟩
    | some v =>
      match signatures.find? (viable t j m v) with
      | none => ⟨none,n+1,signatures.length⟩
      | some s =>
        let u := forwardCost t (save env i s.out) b ms
        ⟨u.result.map (prefixCall j s),n+u.visits+1,u.signatures+signatures.length⟩
  | _,_ => ⟨none,1,0⟩

theorem forwardCost_spec (t env b ms) :
    (forwardCost t env b ms).result = forward t env b ms ∧
    (forwardCost t env b ms).visits ≤ nodes b ∧
    (forwardCost t env b ms).signatures ≤ 4*b.crossings := by
  induction b generalizing env ms with
  | result | apply => cases ms <;> exact ⟨rfl,Nat.le_refl _,Nat.zero_le _⟩
  | call _ i => exact Fin.elim0 i
  | letVal i a b ih =>
    have h := measure_spec env a
    simp only [forwardCost,forward,h.1,nodes,Uses.crossings]
    cases check env a with
    | none => exact ⟨rfl,by dsimp; omega,Nat.zero_le _⟩
    | some c =>
      have l := ih (save env i c) ms
      exact ⟨l.1,by dsimp; omega,l.2.2⟩
  | invoke i j a b ih =>
    cases ms with
    | nil => exact ⟨rfl,Nat.le_add_left _ _,Nat.zero_le _⟩
    | cons m ms =>
      have h := measure_spec env a
      simp only [forwardCost,forward,h.1,nodes,Uses.crossings,show signatures.length = 4 from rfl]
      cases check env a with
      | none => exact ⟨rfl,by dsimp; omega,Nat.zero_le _⟩
      | some v =>
        simp only [Option.bind_some]
        cases signatures.find? (viable t j m v) with
        | none => exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩
        | some s =>
          have l := ih (save env i s.out) ms
          exact ⟨congrArg (Option.map _) l.1,by dsimp; omega,by dsimp; omega⟩

def measuredPair (t : Profiles) (env : Env) (b : Uses []) : Workload (Option Answer) :=
  let a := backCost t b
  let v := forwardCost t env b a.result.outputs
  ⟨v.result,a.visits+v.visits,a.signatures+v.signatures⟩

theorem fast_bound {g x} (ok : Scc.Online.infer g = some x) (closed : g.captured = [])
    (s : Store) (b : Uses []) :
    let is := b.firstPath.map Prod.fst
    let t := Independent.prepare g x is
    let w := measuredPair t (initial s) b
    w.result = (choose g s b x).map Choice.answer ∧ w.visits ≤ 2 * nodes b ∧
      w.signatures ≤ 12 * b.crossings ∧
      (queries (trimmed g x) is).length ≤ 4 * is.eraseDups.length := by
  intro is t w
  have a := backCost_spec t b
  have f := forwardCost_spec t (initial s) b (backward t b).outputs
  simp only [w,measuredPair,a.1,a.2.1,f.1]
  exact ⟨fastChoice_eq s b ok closed,by omega,by omega,profile_bound ..⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
