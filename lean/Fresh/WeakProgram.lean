import Fresh.WeakLet

/-! Specialization, use-site constraints, monomorphic emission and
    execution for resolved unary list builders and list bindings. -/
namespace Fresh.Weak
open Yulang.LiteralCasts
open Mono.Index (height)
open Fresh.Interval.UnionFlow.OpenFlow.Boundary (Ground)
variable {n : Nat} {fit : Yulang.Casts.Compatibility} {reg : Yulang.CastGraph.Registry n}

def Returns {V : Type} (m : Machine V) (has : V → Ground → Prop) (img : Image) :=
  (∃ msg, m.drive img = .error msg) ∨
  ∃ p vs, img.code[img.result]? = some p ∧ m.drive img = .ok (some vs) ∧
    ∀ v ∈ vs, Member has v p.elementType

theorem safe {V : Type} {m : Machine V} {has : V → Ground → Prop} {b}
    (ok : m.Sound has fit reg b) {img : Image} {e}
    (h : Each (Checks fit reg e) b.jobs img.code) (lt : img.result < img.code.length) :
    Returns m has img := by
  cases done : sequence m.run img.code with
  | error msg => exact .inl ⟨msg,by simp [Machine.drive,done,select]⟩
  | ok rows =>
    obtain ⟨p,vs,hit,row,ran⟩ := position done lt
    obtain ⟨j,mem,hp⟩ := h.position hit
    exact .inr ⟨p,vs,hit,by simp [Machine.drive,done,select,row],Machine.typed ok mem hp ran⟩

/-- The two trie budgets count visited nodes. Size counts emitted
    instructions and headers, not copies of alias declarations. -/
structure Certified (fit : Yulang.Casts.Compatibility) (reg : Yulang.CastGraph.Registry n)
    (p : Program) (f : SourceFile) (b : Bundle Build Ground) (e : Nat → Option Ground)
    (img : Image) : Prop where
  specializes : Specializes p.result (fun _ => none) p.body f.body
  result : f.result = p.result
  routes : f.Routes b
  demands : Exact b.demands e
  ordered : b.jobs.map Prod.snd = allocs f.body
  fresh : b.jobs.map Prod.fst = List.range b.jobs.length
  uses : ∀ d ∈ b.demands, d.1 < b.jobs.length
  route_bound : (route f.result .empty 0 f.body).2 ≤
    (f.body.map Binding.budget).sum + height f.result
  target_bound : (solve .empty b.demands).2 ≤ (b.demands.map fun d => 2 * height d.1).sum
  count : img.code.length = (allocs f.body).length
  limit : img.code.length ≤ p.body.length + 1
  storage : words img = ((allocs f.body).map fun j => 1 + j.body.length).sum
  sites : Each (fun j q => SameSite j.2 q) b.jobs img.code
  in_bounds : img.result < img.code.length
  executes : ∀ {V : Type} (m : Machine V), m.drive img = m.source b e
  types : ∀ {V : Type} (m : Machine V) has, m.Sound has fit reg b → Returns m has img

theorem certify {p : Program} {img} (h : Typed fit reg p.lower img) :
    ∃ b e, Certified fit reg p p.lower b e img := by
  obtain ⟨_,b,e,r,ds,eq,checks⟩ := h
  have spec := (lower_exact p _).mp rfl
  obtain ⟨src,fresh,le,_,ok,uses⟩ := File.layout ((p.lower.resolved b).mpr r)
  obtain ⟨len,space,sites⟩ := size checks
  have lt : img.result < img.code.length := by rw [len,← eq]; exact ok
  refine ⟨b,e,spec,rfl,r,ds,src,fresh,uses,route_cost ..,cost ..,?_,?_,?_,sites,lt,?_,?_⟩
  · rw [← src,List.length_map,len]
  · rw [len]; exact Nat.le_trans le (expanded spec)
  · rw [← src,List.map_map]; exact space
  · intro V m
    simp only [Machine.drive,Machine.source,m.same_code checks,eq]
  · intro V m has ok
    exact safe ok checks lt

variable (fit reg)
def Program.infer (p : Program) := compile fit reg p.lower

def Admits (p : Program) (img : Image) :=
  ∃ bs, Specializes p.result (fun _ => none) p.body bs ∧ Typed fit reg ⟨bs,p.result⟩ img

theorem program_exact (p : Program) (img) : p.infer fit reg = some img ↔ Admits fit reg p img := by
  rw [Program.infer,exact]
  constructor
  · intro h; exact ⟨_,(lower_exact p _).mp rfl,h⟩
  · rintro ⟨bs,s,h⟩
    rw [← (lower_exact p _).mpr s] at h
    exact h

theorem end_to_end (p : Program) :
    match p.infer fit reg with
    | none => ∀ img, ¬ Admits fit reg p img
    | some img => Admits fit reg p img ∧ (∀ other, Admits fit reg p other → other = img) ∧
        ∃ b e, Certified fit reg p p.lower b e img := by
  cases h : p.infer fit reg with
  | none => simp [← program_exact,h]
  | some img =>
    refine ⟨(program_exact ..).mp h,?_,certify ((exact ..).mp h)⟩
    simp [← program_exact,h]

end Fresh.Weak
