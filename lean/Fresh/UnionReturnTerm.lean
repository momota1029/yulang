import Fresh.UnionReturn

/-! Values may cross function and let boundaries before dispatch. The
    input is resolved: owners, tag numbers, arm targets and the shapes
    (scalar or nominal) at joins and calls have been assigned. -/
namespace Fresh.Interval.UnionFlow.Returns

abbrev Rel := Nat → Kind → Ty Base → Row → Prop
def scalars (r : Rel) : Accept := fun i a b => r i .scalar a (fun _ => b)

theorem scalar_eq (ds t s) :
    scalars (call ds (hooks t s)) = accepts (t .scalar 0) s := by
  funext i a b
  simp [scalars,call,ports,hooks]

def names (xs : List Place) := xs.filterMap fun x =>
  if x.kind = .scalar then some x.first else none

inductive Term where
  | scalar (e : Expr)
  | read (x : Place)
  | bind (a b : Term)
  | make (first owner tag : Nat) (arg : Option Expr)
  | branch (out : Place) (test : Expr) (yes no : Term)
  | jump (out : Place) (i : Nat) (arg : Expr)
  | cases (out : Place) (owner : Nat) (arms : Array Nat) (arg : Term) (emptyArms : Array Bool := #[])
  | absurd (out : Place) (arg : Term)
  | abort (out : Place) (msg : Expr)

def Term.place : Term → Place
  | .scalar e => .scalar e.slot
  | .read x => x
  | .bind _ b => b.place
  | .make x o .. => ⟨.named o,x⟩
  | .branch x .. | .jump x .. | .cases x .. | .absurd x .. | .abort x .. => x

structure Site where
  out : Place
  owner : Nat
  arms : Array Nat
  input : Place
  emptyArms : Array Bool := #[]

/-- A nonreturning arm is still checked at the type of the payload.
    Its output must be empty, regardless of the other arms' owner. -/
def requestEmpty (t : Target) (x : Nat) (g : Graph) :=
  match t with
  | .missing => invalid g
  | .localFn i j => edge x i (bottom j g)
  | .imported q =>
    if atoms.any q.lower then invalid g
    else limit x q.upper (if q.copy then bottom x g else g)

theorem empty_iff (a : Ty Base) : Sub a never ↔ a = never := by
  exact ⟨fun h => funext fun k => propext ⟨h k,False.elim⟩,fun e => by rw [e]; exact fun _ => id⟩

theorem requestEmpty_eq (t : Table) (i x g s) :
    Models (requestEmpty (t i) x g) s ↔ accepts t s i (s x) never ∧ Models g s := by
  unfold accepts requestEmpty
  cases t i with
  | missing => simp [impossible]
  | localFn => simp only [edge_eq,bottom_eq,empty_iff,and_assoc]
  | imported q =>
    dsimp only
    by_cases h : atoms.any q.lower = true
    · obtain ⟨k,_,v⟩ := List.any_eq_true.mp h
      rw [ite_eq_left (List.any_eq_true.mpr ⟨k,all k,v⟩)]
      exact iff_of_false (impossible g s) fun x => x.1.2.1 k v
    · have low : ∀ k, q.lower k = true → never k :=
        fun k v => False.elim (h (List.any_eq_true.mpr ⟨k,all k,v⟩))
      rw [ite_eq_right h,limit_eq,Scheme.Offers]
      rw [and_iff_right low]
      cases q.copy <;> simp [bottom_eq,and_assoc,empty_iff]

def Site.Arm (z : Site) (ds : Catalog) (r : Rel) (s : Env Base) (tag : Nat) :=
  ∃ j f, (ds z.owner).field tag = some j ∧ z.arms[tag]? = some f ∧
    (j = 0 → z.input.row s j .bool) ∧
    if z.emptyArms[tag]?.getD false then scalars r f (z.input.row s j) never
    else r f z.out.kind (z.input.row s j) (z.out.row s)

def Site.Check (z : Site) (ds : Catalog) (r : Rel) (s : Env Base) :=
  z.input.kind = .named z.owner ∧ z.arms.size = (ds z.owner).fields.size ∧
  ∀ tag < (ds z.owner).fields.size, z.Arm ds r s tag

def Site.add (z : Site) (ds : Catalog) (t : Tables) (tag : Nat) (g : Graph) :=
  match (ds z.owner).field tag, z.arms[tag]? with
  | some j, some f =>
    let a := z.input.atPort j
    let p := if z.emptyArms[tag]?.getD false then requestEmpty (t .scalar 0 f) a g
      else requestAll ds t f a z.out g
    if j = 0 then seed a .bool p else p
  | _, _ => invalid g

def Site.gen (z : Site) (ds : Catalog) (t : Tables) (g : Graph) :=
  if z.input.kind = .named z.owner ∧ z.arms.size = (ds z.owner).fields.size then
    (List.range (ds z.owner).fields.size).foldr (z.add ds t) g
  else invalid g

theorem Site.add_eq (z : Site) (ds t tag g s) :
    Models (z.add ds t tag g) s ↔ z.Arm ds (call ds (hooks t s)) s tag ∧ Models g s := by
  unfold add Arm
  cases (ds z.owner).field tag with
  | none => simp [impossible]
  | some j =>
    cases z.arms[tag]? <;> by_cases h : j = 0 <;> cases d : z.emptyArms[tag]?.getD false <;>
      simp [impossible,h,seed_eq,requestAll_eq,requestEmpty_eq,scalar_eq,Place.row,and_assoc]

theorem Site.gen_eq (z : Site) (ds t g s) :
    Models (z.gen ds t g) s ↔ z.Check ds (call ds (hooks t s)) s ∧ Models g s := by
  have fold (xs : List Nat) :
      Models (xs.foldr (z.add ds t) g) s ↔
      (∀ tag ∈ xs, z.Arm ds (call ds (hooks t s)) s tag) ∧ Models g s := by
    induction xs with
    | nil => simp
    | cons => simp only [List.foldr_cons,add_eq,List.forall_mem_cons, *,and_assoc]
  by_cases h : z.input.kind = .named z.owner <;>
    by_cases e : z.arms.size = (ds z.owner).fields.size <;>
      simp [gen,Check,h,e,impossible,fold]

def Term.Check (ds : Catalog) (r : Rel) (s : Env Base) : List Place → Term → Prop
  | ns,.scalar e => Typed (scalars r) s (names ns) e
  | ns,.read x => x ∈ ns
  | ns,.bind a b => a.Check ds r s ns ∧ b.Check ds r s (a.place::ns)
  | _,.make x o k none => (ds o).field k = some 0 ∧ s x .bool
  | ns,.make x o k (some e) => Typed (scalars r) s (names ns) e ∧
    ∃ j, (ds o).field k = some j ∧ j ≠ 0 ∧ Sub (s e.slot) (s (x+j))
  | ns,.branch x c a b => Typed (scalars r) s (names ns) c ∧ Sub (s c.slot) (atom .bool) ∧
    a.Check ds r s ns ∧ b.Check ds r s ns ∧ Fits ds s a.place x ∧ Fits ds s b.place x
  | ns,.jump x i e => Typed (scalars r) s (names ns) e ∧ r i x.kind (s e.slot) (x.row s)
  | ns,.cases x o fs a dead => a.Check ds r s ns ∧ (Site.mk x o fs a.place dead).Check ds r s
  | ns,.absurd _ a => a.Check ds r s ns ∧ a.place.kind = .scalar ∧ s a.place.first = never
  | ns,.abort _ e => Typed (scalars r) s (names ns) e ∧ Sub (s e.slot) (atom .str)

def Term.gen (ds : Catalog) (t : Tables) : List Place → Term → Graph → Graph
  | ns,.scalar e,g => generate (t .scalar 0) (names ns) e g
  | ns,.read x,g => if x ∈ ns then g else invalid g
  | ns,.bind a b,g => a.gen ds t ns (b.gen ds t (a.place::ns) g)
  | _,.make x o k none,g => if (ds o).field k = some 0 then seed x .bool g else invalid g
  | ns,.make x o k (some e),g => generate (t .scalar 0) (names ns) e
    (match (ds o).field k with
     | some (j+1) => edge e.slot (x+(j+1)) g
     | _ => invalid g)
  | ns,.branch x c a b,g => generate (t .scalar 0) (names ns) c (need c.slot .bool
    (a.gen ds t ns (b.gen ds t ns (connect ds a.place x (connect ds b.place x g)))))
  | ns,.jump x i e,g => generate (t .scalar 0) (names ns) e (requestAll ds t i e.slot x g)
  | ns,.cases x o fs a dead,g => a.gen ds t ns ((Site.mk x o fs a.place dead).gen ds t g)
  | ns,.absurd _ a,g => a.gen ds t ns
      (if a.place.kind = .scalar then bottom a.place.first g else invalid g)
  | ns,.abort _ e,g => generate (t .scalar 0) (names ns) e (need e.slot .str g)

theorem Term.gen_eq (ds t ns e g s) :
    Models (gen ds t ns e g) s ↔ e.Check ds (call ds (hooks t s)) s ns ∧ Models g s := by
  induction e generalizing ns g with
  | read x => by_cases h : x ∈ ns <;> simp [h,gen,Check,impossible]
  | absurd _ a _ => by_cases h : a.place.kind = .scalar <;>
      simp only [gen,Check, *,↓reduceIte,bottom_eq,impossible,true_and,false_and,and_false,and_assoc]
  | make x o k a =>
    cases a with
    | none => by_cases h : (ds o).field k = some 0 <;> simp [gen,Check,h,impossible,seed_eq]
    | some =>
      rw [gen,generate_exact,Check,scalar_eq]
      cases (ds o).field k with
      | none => simp [impossible]
      | some j => cases j <;> simp [edge_eq,impossible,and_assoc]
  | _ => simp only [gen,Check, *,generate_exact,scalar_eq,need_eq,connect_eq,
      requestAll_eq,Site.gen_eq,and_assoc]

end Fresh.Interval.UnionFlow.Returns
