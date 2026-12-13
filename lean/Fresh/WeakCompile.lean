import Fresh.WeakTargets
import Fresh.UnionOpenSpine

/-! Specialize each literal or call once, after all annotations on its
    aliases are known. Validate the registry once per file. -/
namespace Fresh.Weak
open Mono (Index)
open Yulang.LiteralCasts
open Fresh.Interval.UnionFlow.OpenFlow.Boundary (Ground)

structure Build where
  site : Nat
  body : List (Interval.UnionFlow.OpenFlow.Builder.Element Ground)
  input : Ground
  deriving Repr, DecidableEq

def Build.literal (b : Build) : DeferredLiteral :=
  ⟨b.site,b.body.map fun e => match e with
    | .input pos => ⟨pos,b.input⟩
    | .fixed pos a => ⟨pos,a⟩⟩

theorem Build.original (b : Build) (owner i) :
    (Interval.UnionFlow.OpenFlow.Builder.pending owner b.site i b.body b.input).source =
    Yulang.NominalConstructions.ofLiteral owner b.literal := by
  simp [Interval.UnionFlow.OpenFlow.Builder.pending,Yulang.NominalConstructions.ofLiteral,
    literal,List.map_map,Function.comp_def]
  intro e _; cases e <;> rfl

abbrev SourceFile := File Build Ground

structure Image where
  code : List Plan
  result : Nat
  deriving Repr, DecidableEq

variable {n : Nat}
variable (fit : Yulang.Casts.Compatibility) (reg : Yulang.CastGraph.Registry n)

def emit (b : Build) (target : Option Ground) : Option Plan :=
  match target with
  | none => some b.literal.fallbackPlan
  | some a =>
    if sitesAccept fit reg b.literal a then some (b.literal.targetPlan a) else none

theorem emit_exact (ok : reg.WellFormed) (b target plan) :
    emit fit reg b target = some plan ↔ PlanTyping fit reg b.literal target plan := by
  rw [← finish_exact]
  cases target <;> simp only [finish,reg.validate_exact.mpr ok,↓reduceIte,emit]

def assemble (t : Index Ground) : List (Nat × Build) → Option (List Plan)
  | [] => some []
  | (i,b)::bs => (emit fit reg b (t.read i)).bind fun p =>
      (assemble t bs).map fun ps => p::ps

inductive Each {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : Each r [] []
  | cons : r x y → Each r xs ys → Each r (x::xs) (y::ys)

def Checks (e : Nat → Option Ground) (job : Nat × Build) (p : Plan) :=
  PlanTyping fit reg job.2.literal (e job.1) p

theorem assemble_exact (ok : reg.WellFormed) (t bs ps) :
    assemble fit reg t bs = some ps ↔ Each (Checks fit reg t.read) bs ps := by
  induction bs generalizing ps with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons job bs ih =>
    obtain ⟨i,b⟩ := job
    simp only [assemble,Option.bind_eq_some_iff,Option.map_eq_some_iff,emit_exact fit reg ok,ih]
    constructor
    · rintro ⟨p,h,ps,hps,rfl⟩; exact .cons h hps
    · intro h; cases h with | cons h t => exact ⟨_,h,_,t,rfl⟩

def Typed (f : SourceFile) (image : Image) :=
  reg.WellFormed ∧ ∃ b e, f.Routes b ∧ Exact b.demands e ∧ b.result = image.result ∧
    Each (Checks fit reg e) b.jobs image.code

def compile (f : SourceFile) : Option Image :=
  if reg.validate then
    f.resolve.bind fun b =>
    (targets b.demands).bind fun t =>
    (assemble fit reg t b.jobs).map fun code => ⟨code,b.result⟩
  else none

theorem exact (f img) : compile fit reg f = some img ↔ Typed fit reg f img := by
  unfold compile
  split
  next valid =>
    have ok := reg.validate_exact.mp valid
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff,assemble_exact fit reg ok]
    constructor
    · rintro ⟨b,h,t,hit,code,hc,rfl⟩
      exact ⟨ok,b,t.read,(f.resolved _).mp h,(targets_exact ..).mp ⟨t,hit,rfl⟩,rfl,hc⟩
    · rintro ⟨_,b,e,h,hit,eq,hc⟩
      obtain ⟨t,done,rfl⟩ := (targets_exact ..).mpr hit
      exact ⟨b,(f.resolved _).mpr h,t,done,_,hc,by rw [eq]⟩
  next bad => exact iff_of_false (by simp) (fun h => bad (reg.validate_exact.mpr h.1))

end Fresh.Weak
