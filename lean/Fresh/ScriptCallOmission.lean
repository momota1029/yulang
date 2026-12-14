import Fresh.ScriptRowDefaults
import Fresh.EffectArgsEquiv

/-! §3.3 and §4.3. The argument of a joined arrow flows to every
    possible target. Compute the record demand and the obstruction to
    supplying {} independently of the proposed positional argument. -/
namespace Fresh.Effect.ScriptRows.Omission
open Fresh.Effect.Branch.Regular.Nested Fresh.Effect.Branch.Regular.Nested.Args
variable {κ α : Type}

/-- Edges point from actual to formal after decomposing arrows and
    matching field names. A record pattern may have no required fields. -/
structure Inputs (κ : Type) where
  edges : List (Nat × Nat)
  records : List (Nat × Branch.Regular.Nested.Args.Pattern κ)

variable (g : Inputs κ)

inductive Path : Nat → Nat → Prop where
  | here (i : Nat) : Path i i
  | step {i j k} : (i,j) ∈ g.edges → Path j k → Path i k

def rules := g.edges.map fun (i,j) => Horn.Clause.mk i [j]

theorem reached (seeds : List Nat) (i : Nat) :
    i ∈ Horn.close (rules g) seeds ↔ ∃ j ∈ seeds, Path g i j := by
  constructor
  · apply Horn.least (P := fun k => ∃ j ∈ seeds, Path g k j)
    · intro rule mem prev
      obtain ⟨⟨u,v⟩,edge,rfl⟩ := List.mem_map.mp mem
      obtain ⟨j,h,path⟩ := prev v (.head _)
      exact ⟨j,h,.step edge path⟩
    · exact fun j h => ⟨j,h,.here _⟩
  · rintro ⟨j,h,path⟩
    induction path with
    | here => exact Horn.keep _ _ h
    | @step u v k edge _ ih =>
      apply Horn.closed (rules g) seeds ⟨u,[v]⟩ (List.mem_map.mpr ⟨(u,v),edge,rfl⟩)
      simpa using ih h

theorem reorder {h : Inputs κ} (edges : g.edges.Perm h.edges) (i j : Nat) :
    Path g i j → Path h i j := by
  intro p
  induction p with
  | here => exact .here _
  | step edge _ ih => exact .step (edges.mem_iff.mp edge) ih

def records := g.records.map Prod.fst
def blocked := (g.records.filter fun r => !(Pattern.optional r.2)).map Prod.fst

def automatic (i : Nat) : Bool :=
  decide (i ∈ Horn.close (rules g) (records g)) &&
    !decide (i ∈ Horn.close (rules g) (blocked g))

def Eligible (i : Nat) : Prop :=
  (∃ j d, (j,d) ∈ g.records ∧ Path g i j) ∧
  ∀ j d, (j,d) ∈ g.records → Path g i j → Pattern.optional d = true

theorem exact (i : Nat) : automatic g i = true ↔ Eligible g i := by
  simp only [automatic,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,reached]
  constructor
  · rintro ⟨⟨j,mem,path⟩,ok⟩
    obtain ⟨⟨k,d⟩,item,rfl⟩ := List.mem_map.mp mem
    refine ⟨⟨k,d,item,path⟩,?_⟩
    intro v t src p
    cases test : Pattern.optional t with
    | true => rfl
    | false =>
      exact False.elim (ok ⟨v,List.mem_map.mpr
        ⟨(v,t),List.mem_filter.mpr ⟨src,by simp [test]⟩,rfl⟩,p⟩)
  · rintro ⟨⟨j,d,mem,p⟩,all⟩
    refine ⟨⟨j,List.mem_map.mpr ⟨(j,d),mem,rfl⟩,p⟩,?_⟩
    rintro ⟨v,h,q⟩
    obtain ⟨⟨k,t⟩,item,rfl⟩ := List.mem_map.mp h
    obtain ⟨src,fail⟩ := List.mem_filter.mp item
    simp [all k t src q] at fail

theorem permuted {h : Inputs κ} (edges : g.edges.Perm h.edges)
    (patterns : g.records.Perm h.records) (i : Nat) :
    automatic g i = automatic h i := by
  have move {a b : Inputs κ} (es : a.edges.Perm b.edges) (ps : a.records.Perm b.records) :
      Eligible a i → Eligible b i := by
    rintro ⟨⟨j,d,mem,path⟩,all⟩
    exact ⟨⟨j,d,ps.mem_iff.mp mem,reorder a es _ _ path⟩,
      fun j d src p => all j d (ps.mem_iff.mpr src) (reorder b es.symm _ _ p)⟩
  have eq : (automatic g i = true) ↔ (automatic h i = true) := by
    rw [exact,exact]
    exact ⟨move edges patterns,move edges.symm patterns.symm⟩
  cases e : automatic g i <;> cases f : automatic h i <;> simp [e,f] at eq ⊢

/-- A non-record requires one insertion exactly when all reachable
    record demands accept the empty layout and one such demand exists. -/
theorem insert (i : Nat) (kind : Option Bool) :
    insertEmpty (some (automatic g i)) kind = some true ↔
      Eligible g i ∧ kind = some false := by
  rw [← exact]
  cases automatic g i <;> cases kind with
  | none => decide
  | some b => cases b <;> decide

theorem wait (i : Nat) (kind : Option Bool) :
    insertEmpty (some (automatic g i)) kind = none ↔
      Eligible g i ∧ kind = none := by
  rw [← exact]
  cases automatic g i <;> cases kind with
  | none => decide
  | some b => cases b <;> decide

/-- All positions, including a computation, move by one. -/
theorem positions (i : Nat) (kind : α → Option Bool) (x : α) (xs : List α)
    (yes : Eligible g i) (arg : kind x = some false) (j : Nat) :
    ∃ p, group (some (automatic g i)) kind ((x :: xs).map Arg.pos) = some p ∧
      p.record = some [] ∧ (Defaults.slots p)[j+1]? = (x :: xs)[j]?.map some := by
  rw [Fresh.Effect.Branch.Regular.Nested.Args.positional, (insert g i _).mpr ⟨yes,arg⟩]
  refine ⟨_,rfl,rfl,?_⟩
  cases j <;> simp [Defaults.slots]

/-- The common decision agrees with explicit application for every
    reachable record target, including partial applications. -/
theorem inferred {n k : Nat} (inputs : Inputs (Branch.Regular.Nested.Ref k)) (i : Nat)
    (body : Problem n k) (view : Branch.Regular.Nested.Ref k → View (Branch.Regular.Nested.Ref k)) (a : Branch.Regular.Nested.Ref k) (xs : List (Branch.Regular.Nested.Ref k)) (z : Branch.Regular.Nested.Ref k)
    (decided : insertEmpty (some (automatic inputs i)) (view a).kind = some true)
    (blank : view z = View.record (.fixed empty)) :
    ∀ j ps, (j,ps) ∈ inputs.records → Path inputs i j →
      (Site.mk body ps view (.c ((a :: xs).map Arg.pos))).infer =
      (Site.mk body ps view (.c ((z :: a :: xs).map Arg.pos))).infer := by
  intro j ps mem path
  obtain ⟨⟨_,all⟩,nonrecord⟩ := (insert inputs i _).mp decided
  apply Site.omitted _ _ _ _ _ _ (all j ps mem path) _ blank
  cases h : view a <;> simp [h,View.kind] at nonrecord ⊢

end Fresh.Effect.ScriptRows.Omission
