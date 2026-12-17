import Yulang.GeneralNominalSaturationBasis

/-!
# Generating a candidate table

The search limit bounds certificate construction only. The proof checks
the resulting table independently and covers every transition sequence
without an execution limit. A failed search leaves the question open.
-/
namespace Yulang.GeneralNominalSaturationSearch

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationTable GeneralNominalSaturationBasis
open GeneralSourceDictionaries (Occurrence)
open GeneralNominalRecursiveCandidates (Context arguments)

variable {r : Registry}

private def expand (checked : Checked r) {c : Context} (e : Entry c r.roles) :
    List (Occurrence r.roles) :=
  r.declarations.attach.flatMap fun d =>
    if d.val.role = e.request.demand.role then
      match GeneralNominalInspection.queries c.state c.interpretation d.val with
      | [.nominal name [.variables [_]]] =>
        if name = e.tag then (template checked e d).children else []
      | _ => []
    else []

/-- Include the last request even at depth zero. Its children must still
be accounted for by the independent table check. -/
def gather (checked : Checked r) (c : Context) (depth : Nat)
    (q : Occurrence r.roles) : Table c r.roles :=
  match arguments c q with
  | some [(x,_)] =>
    match c.state.nominals x with
    | some descriptor =>
      match descriptor.arguments with
      | [.type (y,_)] =>
        let e : Entry c r.roles := ⟨q,⟨x,y⟩,descriptor.declaration.name,depth⟩
        e :: match depth with
          | 0 => []
          | n+1 => (expand checked e).flatMap (gather checked c n)
      | _ => []
    | none => []
  | _ => []
termination_by depth

def certify (checked : Checked r) (c : Context) (depth : Nat) (root : Occurrence r.roles) : Bool :=
  check checked root (gather checked c depth root)

theorem sound {checked : Checked r} {c : Context} {root : Occurrence r.roles} {depth : Nat}
    (accepted : certify checked c depth root = true) :
    Nonempty (GeneralNominalSaturationProgress.FiniteBasis r root (initial c root)) ∧
    Acc (fun t s => Step r root s t) (initial c root) ∧ Acc (Child r c root) root :=
  ⟨⟨basis (verified accepted)⟩,accessible accepted,all_paths accepted⟩

/-- Every finite prefix can be completed to a reachable stable state,
without assuming coherence, consistency, or the reflection of output
equations. This does not guarantee successful dictionary resolution. -/
theorem completion {checked : Checked r} {c : Context} {root : Occurrence r.roles} {depth : Nat}
    (accepted : certify checked c depth root = true)
    {s : State r.roles} (path : GeneralNominalSaturationInvariants.Reachable r c root s) :
    ∃ t, B4Target.Steps (Step r root) s t ∧ Stable r t root := by
  have acc : Acc (fun t s => Step r root s t) s := by
    induction path with
    | refl => exact (sound accepted).2.1
    | tail _ update ih => exact ih.inv update
  clear path
  induction acc with
  | intro s _ ih =>
    by_cases next : ∃ t, Step r root s t
    · obtain ⟨t,update⟩ := next
      obtain ⟨last,suffix,stable⟩ := ih t update
      refine ⟨last,?_,stable⟩
      clear stable
      induction suffix with
      | refl => exact .tail .refl update
      | tail _ step prefixPath => exact .tail prefixPath step
    · exact ⟨s,.refl,halted_stable (not_exists.mp next)⟩

end Yulang.GeneralNominalSaturationSearch
