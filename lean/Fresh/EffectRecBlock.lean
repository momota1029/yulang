import Fresh.EffectRecSlice

/-! Feed inferred result rows back into the environment of a finite
    group of resolved expressions. This is recursion of value types.
    No evaluation of a recursively defined value is assumed. -/
namespace Fresh.Effect.Branch.Regular

structure Definition (n : Nat) where
  slot : Nat
  frame : Open.Frame n
  body : Term n

variable {A : Type} {n : Nat}

def Definition.plan (d : Definition n) := Open.plan d.body d.frame

abbrev Block (n : Nat) := List (Definition n)

namespace Block

def bounds (v : Profile A) (ds : Block n) := ds.map fun d => (d.slot,v.out d.plan)
def tests (v : Profile A) (ds : Block n) := ds.flatMap fun d => v.queries d.plan []

def Closed (v : Profile A) (ds : Block n) (s : Env A) :=
  ∀ d ∈ ds, v.Fits d.plan s ∧ ∀ x, (v.out d.plan).read s x → s d.slot x

theorem generated (v : Profile A) (ds : Block n) (s) :
    Valid (bounds v ds) (tests v ds) s ↔ Closed v ds s := by
  have val : Satisfies (bounds v ds) s ↔
      ∀ d ∈ ds, ∀ x, (v.out d.plan).read s x → s d.slot x := by
    constructor
    · exact fun f d m => f _ _ (List.mem_map.mpr ⟨d,m,rfl⟩)
    · intro f i e h
      obtain ⟨d,m,eq⟩ := List.mem_map.mp h
      cases eq
      exact f d m
  simp only [Valid,val,tests,Profile.queries,List.append_nil,List.forall_mem_flatMap,
    List.forall_mem_map,Profile.observes,Closed,Profile.Fits,forall_and,and_comm]

/-- This judgment uses the original expression typing relation. Each
    finite input below the proposed rows must check simultaneously. -/
def Typing (ds : Block n) (rows : Open.Requests n) (s : Env Unit) :=
  ∀ d ∈ ds, ∀ θ, Slice θ s → ∃ t, d.body.Typing (d.frame.read ⟨θ,rows⟩) t ∧
    ∀ x ∈ t.vals, s d.slot x

theorem original (ds : Block n) (rows s) :
    Closed simple ds s ↔ Typing ds rows s := by
  constructor
  · intro h d m θ sub
    obtain ⟨fit,f⟩ := h d m
    refine ⟨_,(term_iff ..).mpr ⟨(fits_all ..).mp fit θ sub,rfl⟩,?_⟩
    exact fun x b => f x ((finite_witness ..).mpr ⟨θ,sub,b⟩)
  · intro h d m
    constructor
    · apply (fits_all ..).mpr
      intro θ sub
      obtain ⟨t,ty,_⟩ := h d m θ sub
      exact ((term_iff ..).mp ty).1
    · intro x k
      obtain ⟨θ,sub,b⟩ := (finite_witness ..).mp k
      obtain ⟨t,ty,f⟩ := h d m θ sub
      cases ((term_iff ..).mp ty).2
      exact f x b

def analyze (v : Profile A) [DecidableEq A] (ds : Block n) (i : Nat) :=
  infer (bounds v ds) (tests v ds) (.var i)

theorem exact (ds : Block n) (rows i) :
    (∃ g, analyze simple ds i = some g) ↔ ∃ s, Typing ds rows s := by
  simp only [analyze,infer_exact,generated,original ds rows]

theorem rejected (ds : Block n) (rows i) :
    analyze simple ds i = none ↔ ¬ ∃ s, Typing ds rows s := by
  simp only [analyze,rejection,generated,original ds rows]

theorem principal {ds : Block n} {i g} (ok : analyze simple ds i = some g) (rows x) :
    accepts g (.var i) x = true ↔ ∀ s, Typing ds rows s → s i x := by
  simp only [Regular.principal ok,generated,original ds rows,Form.read]

end Block
end Fresh.Effect.Branch.Regular
