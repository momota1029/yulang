import Fresh.NominalLayout
import Fresh.FoldImage
import Fresh.CaseMessage

/-! An exhaustive, flat case over a named enum. The same table is
    reused at every instantiation. All arms constrain the result,
    including arms hidden by an earlier match. -/
namespace Fresh.Effect.Branch.CaseTable
open Nominal Interval Fold.Local

inductive Action where
  | payload
  | arg (i : Nat)
  | lit (x : ScalarValue)
  | abort (message : Message)

abbrev Row := Nominal.Arm Action

structure Definition where
  decl : Decl
  extra : Nat
  rows : List Row

/-- A result can depend on a declaration parameter, an additional
    function argument, or a fixed scalar type. Abort has no result. -/
inductive Port where
  | param (i : Nat)
  | arg (i : Nat)
  | atom (ty : Regular.Nested.Args.Source.Link.Scalar)

def port (p : Option Nat) : Action → Option Port
  | .payload => p.map Port.param
  | .arg i => some (.arg i)
  | .lit x => some (.atom x.kind)
  | .abort _ => none

def Bound (p : Option Nat) (n : Nat) : Action → Prop
  | .payload => ∃ i, p = some i
  | .arg i => i < n
  | .abort m => m.Bound p.isSome n
  | .lit _ => True

def Definition.Valid (f : Definition) :=
  f.decl.Valid ∧ Covers f.decl f.rows ∧
    ∀ r ∈ f.rows, ∃ p, f.decl.field r.key = some p ∧ Bound p f.extra r.body

abbrev Table := Array (Option Row)

section
variable {α : Type}

abbrev Slots (α : Type) := Array (Option (Nominal.Arm α))

/-- Walk backwards so earlier unguarded patterns win. Count one table
    write attempt per arm, including duplicate and out-of-bounds keys. -/
def write (s : Slots α × Nat) (r : Nominal.Arm α) : Slots α × Nat :=
  (s.1.setIfInBounds r.key.tag (some r),s.2 + 1)

def tabulate (n : Nat) (rs : List (Nominal.Arm α)) :=
  rs.reverse.foldl write (Array.replicate n none,0)

def fill (n : Nat) (rs : List (Nominal.Arm α)) := (tabulate n rs).1

theorem writes (n) (rs : List (Nominal.Arm α)) : (tabulate n rs).2 = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tabulate,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,write,List.length_cons] at ih ⊢
    rw [ih]

theorem fill_cons (n) (r : Nominal.Arm α) rs :
    fill n (r::rs) = (fill n rs).setIfInBounds r.key.tag (some r) := by
  simp [fill,tabulate,List.foldl_append,write]

theorem size (n) (rs : List (Nominal.Arm α)) : (fill n rs).size = n := by
  induction rs with
  | nil => exact Array.size_replicate ..
  | cons => simp only [fill_cons,Array.size_setIfInBounds, *]

theorem lookup (n) (rs : List (Nominal.Arm α)) (k : Nominal.Key) (lt : k.tag < n)
    (owners : ∀ r ∈ rs, r.key.owner = k.owner) :
    (fill n rs)[k.tag]? = some (select rs k) := by
  induction rs with
  | nil => simp [fill,tabulate,lt,select]
  | cons r rs ih =>
    have own := owners r (.head _)
    have eq : r.key = k ↔ r.key.tag = k.tag := by
      cases k
      obtain ⟨⟨_,_⟩,_⟩ := r
      simp_all
    rw [fill_cons,Array.getElem?_setIfInBounds,size]
    by_cases ht : r.key.tag = k.tag
    · simp [lt,select,eq.mpr ht]
    · rw [ite_eq_right ht,ih (fun a h => owners a (.tail _ h))]
      simp [select,mt eq.mp ht]

def full (t : Slots α) := (List.range t.size).all fun i => (t[i]?.join).isSome

theorem full_exact (d : Decl) (rs : List (Nominal.Arm α))
    (owners : ∀ r ∈ rs, r.key.owner = d.owner) :
    full (fill d.layout.length rs) = true ↔ Covers d rs := by
  rw [← covers_exact]
  simp only [full,size,covers,List.all_eq_true,List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro lt
  rw [lookup _ _ ⟨d.owner,i⟩ lt owners]
  rfl

end

def field (owner : Nat) (layout : Array (Option Nat)) (k : Nominal.Key) :=
  if owner = k.owner then layout[k.tag]? else none

def bound (p : Option Nat) (n : Nat) : Action → Bool
  | .payload => p.isSome
  | .arg i => decide (i < n)
  | .abort m => m.parts.all (Message.allows p.isSome n)
  | .lit _ => true

def check (owner n : Nat) (layout : Array (Option Nat)) (r : Row) : Bool :=
  (field owner layout r.key).any fun p => bound p n r.body

theorem check_exact (d : Decl) (n) (r : Row) :
    check d.owner n d.layout.toArray r = true ↔
    ∃ p, d.field r.key = some p ∧ Bound p n r.body := by
  simp only [check,field,List.getElem?_toArray]
  change (d.field r.key).any _ = true ↔ _
  cases d.field r.key with
  | none => simp
  | some p =>
    cases r.body <;> simp [bound,Bound,Message.Bound,Option.isSome_iff_exists]

structure Plan where
  table : Table
  ports : List Port

def makePlan (f : Definition) (layout : Array (Option Nat)) : Plan :=
  ⟨fill layout.size f.rows, f.rows.filterMap fun r =>
    (field f.decl.owner layout r.key).bind fun p => port p r.body⟩

def plan (f : Definition) := makePlan f f.decl.layout.toArray

def compile (f : Definition) : Option Plan :=
  let layout := f.decl.layout.toArray
  if f.decl.valid && f.rows.all (check f.decl.owner f.extra layout) then
    let t := makePlan f layout
    if full t.table then some t else none
  else none

theorem compile_exact (f : Definition) (t) :
    compile f = some t ↔ f.Valid ∧ plan f = t := by
  unfold compile Definition.Valid
  dsimp only
  change (if _ then (if full (plan f).table then some (plan f) else none) else none) = _ ↔ _
  split
  · rename_i ok
    simp only [Bool.and_eq_true,Decl.valid_exact,List.all_eq_true,check_exact] at ok
    have h : full (plan f).table = true ↔ Covers f.decl f.rows := by
      simp only [plan,makePlan,List.size_toArray]
      exact full_exact _ _ fun r m => by
        obtain ⟨p,e,_⟩ := ok.2 r m
        exact ((f.decl.field_exact ..).mp e).1.symm
    split <;> simp_all
  · rename_i fail
    simp only [Bool.and_eq_true,Decl.valid_exact,List.all_eq_true,check_exact] at fail
    exact ⟨fun h => (nomatch h),fun ⟨⟨v,_,b⟩,_⟩ => absurd ⟨v,b⟩ fail⟩

theorem ports (f : Definition) (p) :
    p ∈ (plan f).ports ↔ ∃ r ∈ f.rows, ∃ a, f.decl.field r.key = some a ∧ port a r.body = some p := by
  simp [plan,makePlan,List.mem_filterMap,Option.bind_eq_some_iff,field,Decl.field]

structure Site where
  params : Nat → Named.Term
  args : Nat → Named.Term
  target : Named.Term

def Site.term (s : Site) : Port → Named.Term
  | .param i => s.params i
  | .arg i => s.args i
  | .atom a => a.term

def edges (t : Plan) (s : Site) : Center.System :=
  t.ports.map fun p => .le (s.term p) s.target

theorem bounds {f : Definition} {t} (ok : compile f = some t) (s) :
    t.table.size = f.decl.layout.length ∧ (edges t s).length ≤ f.rows.length := by
  obtain ⟨_,rfl⟩ := (compile_exact ..).mp ok
  simp only [plan,makePlan,size,List.size_toArray,edges,List.length_map,true_and]
  exact List.length_filterMap_le ..

def Below (d : Center.Declarations) (ρ : Named.Env) (a b : Named.Term) :=
  Center.Le d (Named.eval ρ a) (Named.eval ρ b)

def Returns (s : Site) (d : Center.Declarations) (ρ : Named.Env) (p : Option Nat) : Action → Prop
  | .payload => ∀ i, p = some i → Below d ρ (s.params i) s.target
  | .arg i => Below d ρ (s.args i) s.target
  | .lit x => Below d ρ x.kind.term s.target
  | .abort _ => True

def Typing (f : Definition) (s : Site) (d ρ) :=
  ∀ r ∈ f.rows, ∀ p, f.decl.field r.key = some p → Returns s d ρ p r.body

theorem returns_exact (s : Site) (d ρ p a) :
    Returns s d ρ p a ↔ ∀ u, port p a = some u → Below d ρ (s.term u) s.target := by
  cases a <;> simp [Returns,port,Site.term]

theorem constraints (f : Definition) (s d ρ) :
    Center.Satisfies d (edges (plan f) s) ρ ↔ Typing f s d ρ := by
  simp only [Center.Satisfies,edges,List.forall_mem_map,Center.Meaning,ports,
    Typing,returns_exact,Below]
  constructor
  · exact fun h r m p e u a => h u ⟨r,m,p,e,a⟩
  · exact fun h u ⟨r,m,p,e,a⟩ => h r m p e u a

def system (t : Plan) (sites : List Site) (base : Center.System) :=
  sites.flatMap (edges t) ++ base

theorem batch (f : Definition) (sites base d ρ) :
    Center.Satisfies d (system (plan f) sites base) ρ ↔
    (∀ s ∈ sites, Typing f s d ρ) ∧ Center.Satisfies d base ρ := by
  simp only [← constraints,Center.Satisfies,system,List.forall_mem_append,
    List.mem_flatMap]
  constructor
  · exact fun ⟨h,b⟩ => ⟨fun s m c k => h c ⟨s,m,k⟩,b⟩
  · exact fun ⟨h,b⟩ => ⟨fun c ⟨s,m,k⟩ => h s m c k,b⟩

def Accepts (f : Definition) (sites : List Site) (base d ρ) :=
  f.Valid ∧ (∀ s ∈ sites, Typing f s d ρ) ∧ Center.Satisfies d base ρ

/-- Quantify over all environments, including sites which deliberately
    share a parameter or a result with another site or the caller. -/
theorem principal (f : Definition) (sites base d ρ) :
    (∃ t out, compile f = some t ∧ Center.infer d (system t sites base) = some out ∧
      Center.Admits d out ρ) ↔ Accepts f sites base d ρ := by
  unfold Accepts
  rw [← batch,← Center.principal]
  simp only [compile_exact]
  exact ⟨fun ⟨_,out,⟨h,rfl⟩,p⟩ => ⟨h,out,p⟩,fun ⟨h,out,p⟩ => ⟨_,out,⟨h,rfl⟩,p⟩⟩

def solve (f : Definition) (sites base d) :=
  (compile f).bind fun t => (Center.solve d (system t sites base)).map fun _ => t

theorem complete (f : Definition) (sites base d) :
    (∃ t, solve f sites base d = some t) ↔ ∃ ρ, Accepts f sites base d ρ := by
  simp only [solve,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    compile_exact,Accepts,← batch]
  constructor
  · rintro ⟨_,_,⟨v,rfl⟩,ρ,h,_⟩
    obtain ⟨u,q⟩ := (Center.solve_exact ..).mp ⟨ρ,h⟩
    exact ⟨u,v,q⟩
  · rintro ⟨ρ,v,q⟩
    obtain ⟨u,h⟩ := (Center.solve_exact ..).mpr ⟨ρ,q⟩
    exact ⟨_,_,⟨v,rfl⟩,u,h,rfl⟩

end Fresh.Effect.Branch.CaseTable
