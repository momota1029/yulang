import Fresh.NativeDrive
import Fresh.MonoCostSize

/-! All the exported conventions in a batch share one ambient
    assignment. No per-signature duplication of recursive bodies. -/
namespace Fresh.Mono.Native
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Fresh.Interval

structure Batch where
  image : Image
  witness : Named.Env

def build (ds : Definitions) (r : Route) : Option Batch := do
  let x ← (resolve ds).result
  let w ← Compact.solve x.exports (requests r)
  return ⟨exportsImage (assemble ds x.plan) r,w⟩

def Typed (ds : Definitions) (r : Route) (plan : Scc.Plan) (ρ : Named.Env) :=
  Scc.Online.Resolves ds.group [] ds.group.dots plan ∧ ds.Valid plan ρ ∧
    ∀ p ∈ r, ds.Accepts plan ρ p.1 p.2

variable {ds : Definitions} {r : Route} {p : Batch} {plan : Scc.Plan} {ρ : Named.Env}

theorem typed_eq (ds r ρ) :
    (∃ plan, Typed ds r plan ρ) ↔ Scc.Online.Meets ds.group (requests r) ρ := by
  apply exists_congr
  intro plan
  unfold Typed
  apply and_congr_right
  intro res
  rw [meets,ds.valid_exact res,Allows,ds.accepts_eq res]

theorem witness (ds r) : (build ds r).map Batch.witness =
    Scc.Online.solve ds.group (requests r) := by
  rw [build,resolve_eq,Scc.Online.solve]
  cases Scc.Online.infer ds.group with
  | none => rfl
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind_some,Compact.solve_eq]
    cases x.exports.solve (requests r) <;> rfl

theorem complete (ds r) : (∃ p, build ds r = some p) ↔ ∃ ρ plan, Typed ds r plan ρ := by
  simp only [typed_eq,← Scc.Online.solve_exact,← witness]
  cases build ds r <;> simp

theorem generated (ok : build ds r = some p) :
    ∃ plan, Typed ds r plan p.witness ∧ p.image = exportsImage (assemble ds plan) r := by
  have sat := Scc.Online.solve_sound (show Scc.Online.solve ds.group (requests r) =
    some p.witness by rw [← witness,ok]; rfl)
  obtain ⟨plan,t⟩ := (typed_eq ..).mpr sat
  have found := t.1.accept ((ds.valid_exact t.1 _).mpr t.2.1)
  rw [build,resolve_eq,found] at ok
  simp only [Option.bind_eq_bind,Option.bind_some] at ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨plan,t,rfl⟩

theorem linked (t : Typed ds r plan ρ) : (exportsImage (assemble ds plan) r).Linked := by
  apply exports_linked (ρ := ρ) t.1
  rw [Allows,ds.accepts_eq t.1]
  exact t.2.2

theorem entry {j i sig} (t : Typed ds r plan ρ) (hit : r[j]? = some (i,sig))
    (d v) (arg : sig.arg.Accepts v) :
    invoke (exportsImage (assemble ds plan) r).load j d v = ds.implementation plan d i v ∧
    (ds.implementation plan d i v).Safe sig.out.Accepts := by
  have adm := t.2.2 _ (List.mem_iff_getElem?.mpr ⟨j,hit⟩)
  rw [← ds.accepts_eq t.1] at adm
  refine ⟨?_,ds.implements t.1 d ρ i sig adm v arg⟩
  rw [invoke_exact,dense_table (t := assemble ds plan) rfl (linked t)]
  simp only [exportsImage,List.getElem?_map,hit,Option.map_some]
  exact export_eq t.1 adm d v arg

/-- One body for each distinct declaration even if the same label
    occurs arbitrarily often with different concrete signatures. -/
theorem sharing (ok : build ds r = some p) :
    p.image.Linked ∧ p.image.entries.length = r.length ∧
    (∀ i, i ∈ p.image.code.map Prod.fst ↔ i ∈ ds.names) ∧
    p.image.code.length ≤ ds.names.length ∧
    ∀ (j i : Nat) (s : Signature), r[j]? = some (i,s) →
      (p.image.load.entries[j]?).map Entry.target = some (p.image.pc i) := by
  obtain ⟨plan,t,e⟩ := generated ok
  rw [e]
  refine ⟨linked t,List.length_map _,labels t.1,?_,?_⟩
  · have nd := (linked t).1
    rw [← List.length_map (f := Prod.fst)]
    exact count_subset nd (fun i m => (labels t.1 i).mp m)
  · intro j i s hit
    rw [load_entry]
    simp only [exportsImage,List.getElem?_map,hit,Option.map_some]
    obtain ⟨a,b⟩ := s
    cases a <;> cases b <;> rfl

end Fresh.Mono.Native
