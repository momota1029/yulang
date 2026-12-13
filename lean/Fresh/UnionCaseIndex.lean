import Fresh.UnionCase
import Fresh.CaseTable

/-! Cache both the declaration layout and the first arm of every tag.
    Resolve the interval slots while checking the shapes. The source
    validator and evaluator retain their list-based meanings. -/
namespace Fresh.Interval.UnionFlow.Cases
open Fresh.Effect.Branch
open Fresh.Effect.Branch.Nominal (Key Decl Covers select)

structure Checked (α : Type) where
  valid : Bool
  value : α
  probes : Nat

structure Index where
  layout : Array (Option Nat)
  table : CaseTable.Slots Nat

def Site.index (s : Site) : Index :=
  let layout := s.decl.layout.toArray
  ⟨layout, CaseTable.fill layout.size s.rows⟩

def Input.leaves : Input → Nat
  | .make .. => 1
  | .branch _ a b => a.leaves + b.leaves

namespace Index
variable (q : Index) (s : Site)

def field (k : Key) := CaseTable.field s.decl.owner q.layout k

theorem field_eq (k) : s.index.field s k = s.decl.field k := by
  simp only [Site.index,field,CaseTable.field,Decl.field,List.getElem?_toArray]

def push (acc : Checked (List ArmUse)) (r : Row) : Checked (List ArmUse) :=
  let f := q.field s r.key
  let u := ArmUse.mk r.body (s.center f.join) f.join.isNone
  ⟨f.isSome && acc.valid, u :: acc.value, 1 + acc.probes⟩

def arms (rs : List Row) := rs.reverse.foldl (q.push s) ⟨true,[],0⟩

theorem cons (r rs) : q.arms s (r::rs) = q.push s (q.arms s rs) r := by
  simp only [arms,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem arms_eq (rs) :
    ((s.index.arms s rs).valid = true ↔ ∀ r ∈ rs, ∃ p, s.decl.field r.key = some p) ∧
    (s.index.arms s rs).value = rs.map s.request ∧ (s.index.arms s rs).probes = rs.length := by
  induction rs with
  | nil => exact ⟨by simp [arms],rfl,rfl⟩
  | cons r rs ih =>
    rw [cons]
    simp only [push,field_eq,Bool.and_eq_true,Option.isSome_iff_exists,List.forall_mem_cons,
      List.map_cons,ih.1,ih.2.1,ih.2.2,List.length_cons,Site.request,Site.param,Nat.add_comm 1]
    simp

def tree : Input → Checked Expr
  | .make k a =>
    let f := q.field s k
    let slot := s.center f.join
    let target := (q.table[k.tag]?.join.map (·.body)).getD 0
    let arg := match a with
      | none => Expr.lit slot (.bit false)
      | some x => Expr.cover slot [] x
    ⟨f.any (fun p => p.isSome == a.isSome), .call s.out target arg, 2⟩
  | .branch c a b =>
    let l := tree a
    let r := tree b
    ⟨l.valid && r.valid, .branch s.out c l.value r.value, l.probes + r.probes⟩

theorem tree_valid (a) :
    (s.index.tree s a).valid = a.fits s.decl ∧
    (s.index.tree s a).probes = 2 * a.leaves := by
  induction a with
  | make => simp only [tree,field_eq,Input.fits,Input.leaves,Nat.mul_one,and_self]
  | branch _ _ _ ia ib =>
    simp only [tree,Input.fits,Input.leaves,ia.1,ia.2,ib.1,ib.2,Nat.mul_add,and_self]

theorem tree_eq (ok : s.Valid) {a} (fits : Input.Fits s.decl a) :
    (s.index.tree s a).value = s.tree a := by
  induction a with
  | branch _ _ _ ia ib => simp only [tree,Site.tree,ia fits.1,ib fits.2]
  | make k a =>
    obtain ⟨p,h,_⟩ := fits
    obtain ⟨owner,tag⟩ := (s.decl.field_exact ..).mp h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp tag
    have hit := CaseTable.lookup s.decl.layout.length s.rows k lt fun r m => by
        obtain ⟨p,f⟩ := ok.2.2.1 r m
        exact ((s.decl.field_exact ..).mp f).1.symm.trans owner
    simp only [tree,field_eq,Site.tree,Site.param,Site.target]
    cases a <;> simp only [Site.index,List.size_toArray,hit,Option.join_some] <;> rfl

/-- Stop as soon as a constructor has no row. -/
def scan : List Nat → Nat → Bool × Nat
  | [], n => (true,n)
  | i :: is, n =>
    if (q.table[i]?.join).isSome then scan is (n+1) else (false,n+1)

theorem scanned (is n) :
    (q.scan is n).1 = is.all (fun i => (q.table[i]?.join).isSome) ∧
    (q.scan is n).2 ≤ n + is.length := by
  induction is generalizing n with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons i is ih =>
    specialize ih (n+1)
    rw [scan,List.all_cons,List.length_cons]
    split
    · rename_i h
      exact ⟨by rw [h,Bool.true_and,ih.1],by omega⟩
    · rename_i h
      exact ⟨by rw [Bool.eq_false_iff.mpr h,Bool.false_and],by simp⟩

def coverage := q.scan (List.range q.table.size) 0

theorem checked : q.coverage.1 = CaseTable.full q.table ∧ q.coverage.2 ≤ q.table.size := by
  simpa only [coverage,CaseTable.full,List.length_range,Nat.zero_add] using
    q.scanned (List.range q.table.size) 0

def build (writes : Nat) : Checked Expr :=
  let rows := q.arms s s.rows
  let slots := q.coverage
  let t := q.tree s s.input
  ⟨s.decl.valid && rows.valid && slots.1 && t.valid,
   .cover s.out rows.value t.value,
   writes + rows.probes + slots.2 + t.probes⟩

end Index

namespace Site
variable (s : Site)

def prepare : Checked Expr :=
  let layout := s.decl.layout.toArray
  let tab := CaseTable.tabulate layout.size s.rows
  (Index.mk layout tab.1).build s tab.2

theorem prepare_eq : s.prepare = s.index.build s s.rows.length := by
  unfold prepare
  simp only [CaseTable.writes]
  rfl

theorem accepted : s.prepare.valid = true ↔ s.Valid := by
  rw [prepare_eq]
  simp only [Index.build,Bool.and_eq_true,Index.checked,Decl.valid_exact,
    (Index.arms_eq ..).1,(Index.tree_valid ..).1,Input.fits_iff,Valid]
  have exactTable (h : ∀ r ∈ s.rows, ∃ p, s.decl.field r.key = some p) :
      CaseTable.full s.index.table = true ↔ Covers s.decl s.rows := by
    simp only [index,List.size_toArray]
    refine CaseTable.full_exact _ _ (fun r m => ?_)
    obtain ⟨p,f⟩ := h r m
    exact ((s.decl.field_exact ..).mp f).1.symm
  exact ⟨fun ⟨⟨⟨v,r⟩,c⟩,a⟩ => ⟨v,(exactTable r).mp c,r,a⟩,
    fun ⟨v,c,r,a⟩ => ⟨⟨⟨v,r⟩,(exactTable r).mpr c⟩,a⟩⟩

theorem prepares (h : s.Valid) : s.prepare.value = s.lower := by
  rw [prepare_eq]
  simp only [Index.build,lower,(Index.arms_eq ..).2.1,Index.tree_eq s h h.2.2.2]

/-- Count layout/table lookups and attempts to set a tag's first row.
    Includes malformed inputs. Excludes array initialization, expression
    typing and execution, and the linear traversal of declaration entries. -/
theorem probe_bound :
    s.prepare.probes ≤ 2 * s.rows.length + s.decl.layout.length + 2 * s.input.leaves := by
  rw [prepare_eq]
  have bound := s.index.checked.2
  have eq : s.index.table.size = s.decl.layout.length := by
    simp only [index,CaseTable.size,List.size_toArray]
  rw [eq] at bound
  simp only [Index.build,(Index.arms_eq ..).2.2,(Index.tree_valid ..).2]
  omega

end Site

/-- The package reuses this code when constructing the graph and when
    emitting bodies. Validation and table construction happen once. -/
structure Ready where
  val : Site
  property : val.Valid
  code : Expr
  correct : code = val.lower

def Site.validate (s : Site) : Option Ready :=
  let c := s.prepare
  if h : c.valid then
    let ok := s.accepted.mp h
    some ⟨s,ok,c.value,s.prepares ok⟩
  else none

theorem Site.validate_iff (s : Site) : s.validate.isSome = true ↔ s.Valid := by
  rw [← s.accepted]
  simp only [validate]
  split <;> simp_all

theorem Ready.typed (x : Ready) (use t ns) :
    Typed use t ns x.code ↔ x.val.Check use t ns := by
  rw [x.correct,x.val.check_iff x.property]

theorem Ready.runs (x : Ready) (f store) :
    eval f store x.code = x.val.run f store x.val.input := by
  rw [x.correct,x.val.evaluation x.property]

theorem Ready.size (x : Ready) :
    x.code.nodes = x.val.input.weight + 2 * x.val.rows.length + 1 := by
  rw [x.correct,x.val.nodes]

end Fresh.Interval.UnionFlow.Cases
