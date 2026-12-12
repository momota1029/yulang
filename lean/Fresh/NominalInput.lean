import Fresh.NominalDemand

/-! Constructors constrain the parameters of their common nominal head.
    A nullary constructor leaves all those parameters open. Calls through
    different constructors sharing a parameter must agree on its input. -/
namespace Fresh.Effect.Branch.Nominal
variable {n : Nat}

inductive Subject (n : Nat) where
  | null (k : Key)
  | data (k : Key) (x : Term n)
  | fn (k : Key) (f : Escape.Source n)
  | branch (test : Term n) (yes no : Subject n)

structure Info (n : Nat) where
  row : Events n := []
  values : Uses := []
  functions : List (Nat × Summary n) := []

def Info.branch (test : Summary n) (a b : Info n) : Info n :=
  ⟨test.row ++ (a.row ++ b.row),a.values ++ b.values,a.functions ++ b.functions⟩

def Info.calls (a : Info n) (i : Nat) : Summary n :=
  ⟨a.functions.flatMap fun (j,s) => if j = i then s.vals else [],
   a.functions.flatMap fun (j,s) => if j = i then s.row else []⟩

def param (d : Decl) (k) := (d.field k).join

theorem param_exact (d : Decl) (k i) :
    param d k = some i ↔ d.field k = some (some i) := by
  unfold param
  cases d.field k <;> simp

def Subject.infer (d : Decl) (u : Uses) : Subject n → Option (Info n)
  | .null k => if d.field k = some none then some {} else none
  | .data k x => do
    let i ← param d k
    let s ← x.infer {}
    return ⟨s.row,[(i,s.vals)],[]⟩
  | .fn k f => do
    let i ← param d k
    let (s,_) ← f.compile (need u i)
    return ⟨s.now,[],[(i,s.later)]⟩
  | .branch test a b => do
    let s ← test.infer {}
    guard (s.vals.all fun p => decide (p ∈ booleans))
    return Info.branch s (← a.infer d u) (← b.infer d u)

inductive Build (d : Decl) (u : Uses) : Subject n → Info n → Prop where
  | null {k} : d.field k = some none → Build d u (.null k) {}
  | data {k i} {x : Term n} {s} :
      d.field k = some (some i) → x.Typing {} s →
      Build d u (.data k x) ⟨s.row,[(i,s.vals)],[]⟩
  | fn {k i} {f : Escape.Source n} {s} :
      d.field k = some (some i) → f.Typing (need u i) s →
      Build d u (.fn k f) ⟨s.now,[],[(i,s.later)]⟩
  | branch {test : Term n} {s a b l r} :
      test.Typing {} s → (∀ p ∈ s.vals, p ∈ booleans) →
      Build d u a l → Build d u b r → Build d u (.branch test a b) (Info.branch s l r)

theorem input_exact (d : Decl) (u) (x : Subject n) (a) :
    x.infer d u = some a ↔ Build d u x a := by
  constructor
  · induction x generalizing a with
    | null k =>
      rw [Subject.infer]
      split
      · intro h; cases h; exact .null (by assumption)
      · intro h; contradiction
    | data k x =>
      simp only [Subject.infer,Option.bind_eq_bind,Option.bind_eq_some_iff,param_exact,Term.exact]
      rintro ⟨_,h,_,t,e⟩
      cases e
      exact .data h t
    | fn k f =>
      simp only [Subject.infer,Option.bind_eq_bind,Option.bind_eq_some_iff,param_exact]
      rintro ⟨_,h,⟨_,_⟩,t,e⟩
      cases e
      exact .fn h ((Escape.complete ..).mp ⟨_,t⟩)
    | branch test l r il ir =>
      simp only [Subject.infer,Option.bind_eq_bind,Option.bind_eq_some_iff,Term.exact,guard,
        List.all_eq_true,decide_eq_true_eq]
      rintro ⟨s,t,_,good,_,a,_,b,e⟩
      cases e
      split at good
      · exact .branch t (by assumption) (il _ a) (ir _ b)
      · contradiction
  · intro h
    induction h with
    | null k => simp [Subject.infer,k]
    | data k t => simp [Subject.infer,(param_exact ..).mpr k,(Term.exact ..).mpr t]
    | fn k t =>
      obtain ⟨m,e⟩ := (Escape.complete ..).mpr t
      simp [Subject.infer,(param_exact ..).mpr k,e]
    | branch t good _ _ il ir =>
      simp [Subject.infer,(Term.exact ..).mpr t,guard,List.all_eq_true,ite_eq_left good,il,ir]

end Fresh.Effect.Branch.Nominal
