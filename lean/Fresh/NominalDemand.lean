import Fresh.NominalLayout

/-! Accumulate use sites by parameter before specializing any producer.
    One parameter may be used at several constructors. -/
namespace Fresh.Effect.Branch.Nominal
variable {n : Nat}

inductive Body (n : Nat) where
  | ignore (expr : Term n)
  | read (expr : Term n)
  | call (arg : Term n)

abbrev Rows (n : Nat) := List (Arm (Body n))
abbrev Uses := List (Nat × Domain)

def need (u : Uses) (i : Nat) :=
  u.flatMap fun (j,d) => if j = i then d else []

def demand (d : Decl) (r : Arm (Body n)) : Option Uses := do
  let field ← d.field r.key
  match r.body,field with
  | .ignore _,_ | .read _,some _ => some []
  | .call arg,some i => (arg.infer {}).map fun a => [(i,a.vals)]
  | _,_ => none

inductive Demand (d : Decl) : Arm (Body n) → Uses → Prop where
  | ignore {k v x} : d.field k = some v → Demand d ⟨k,.ignore x⟩ []
  | read {k i x} : d.field k = some (some i) → Demand d ⟨k,.read x⟩ []
  | call {k i} {x : Term n} {s} : d.field k = some (some i) → x.Typing {} s →
      Demand d ⟨k,.call x⟩ [(i,s.vals)]

def gather (d : Decl) : Rows n → Option Uses
  | [] => some []
  | r::rs => do return (← demand d r) ++ (← gather d rs)

inductive Gather (d : Decl) : Rows n → Uses → Prop where
  | nil : Gather d [] []
  | cons {r rs a b} : Demand d r a → Gather d rs b → Gather d (r::rs) (a ++ b)

theorem demand_exact (d : Decl) (r : Arm (Body n)) (u) :
    demand d r = some u ↔ Demand d r u := by
  constructor
  · intro hit
    obtain ⟨v,h,out⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨k,b⟩ := r
    cases b with
    | ignore => cases out; exact .ignore h
    | read => cases v <;> cases out; exact .read h
    | call x =>
      cases v with
      | none => contradiction
      | some i =>
        obtain ⟨a,ty,rfl⟩ := Option.map_eq_some_iff.mp out
        exact .call h ((x.exact ..).mp ty)
  · intro h
    cases h with
    | ignore h | read h => simp [demand,h]
    | call h ty => simp [demand,h,(Term.exact ..).mpr ty]

theorem gather_exact (d : Decl) (rs : Rows n) (u) :
    gather d rs = some u ↔ Gather d rs u := by
  constructor
  · induction rs generalizing u with
    | nil => intro h; cases h; exact .nil
    | cons r rs ih =>
      intro h
      simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨a,x,b,y,e⟩ := h
      cases e
      exact .cons ((demand_exact ..).mp x) (ih b y)
  · intro h
    induction h with
    | nil => rfl
    | cons t _ ih => simp [gather,(demand_exact ..).mpr t,ih]

theorem Gather.member {d : Decl} {rs : Rows n} {u} (g : Gather d rs u)
    {r} (m : r ∈ rs) : ∃ a, Demand d r a ∧ ∀ z ∈ a, z ∈ u := by
  induction g with
  | nil => contradiction
  | cons t _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,t,fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨_,a,h⟩ := ih m
      exact ⟨_,a,fun _ e => List.mem_append_right _ (h _ e)⟩

theorem Gather.called {d : Decl} {rs : Rows n} {u} (g : Gather d rs u)
    {k i x a} (m : (⟨k,.call x⟩ : Arm (Body n)) ∈ rs)
    (key : d.field k = some (some i)) (ty : x.Typing {} a) :
    ∀ p ∈ a.vals, p ∈ need u i := by
  obtain ⟨_,e,inc⟩ := g.member m
  cases e with
  | call h t =>
    obtain rfl := Option.some.inj (Option.some.inj (h.symm.trans key))
    cases Option.some.inj (((x.exact ..).mpr ty).symm.trans ((x.exact ..).mpr t))
    intro p mem
    exact List.mem_flatMap.mpr ⟨_,inc _ (.head _),by simp [mem]⟩

end Fresh.Effect.Branch.Nominal
