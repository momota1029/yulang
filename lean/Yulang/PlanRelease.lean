import Yulang.PlanReplay
import Yulang.PlanChain
import Yulang.PlanAtom
import Yulang.SignedProjection

/-!
An optional release printed for one Return is not a source of requests.
Match the same scheme origin at printing and at signed activation. A
surviving mark must have traversed some *other* consuming row that used
the input. The statement concerns this contribution, not independent
emissions by a consumer or a different origin.
-/
namespace Yulang.PlanRelease

open PlanDecision (Test Graph Route Chain Direct)
open PlanSurvival (Mark Grant Passes)
open PlanAtom (Key Plan Exposed Removed)
open PlanReplay (Source Projected Path)

def render (origin : Nat) (pure conditional release : Bool) (shown : Nat)
    (walk : List Nat) : Option Plan → Bool
  | none => PlanDecision.checkNone pure shown
  | some (.graph g) => PlanDecision.checkGraph g walk origin pure conditional release shown
  | some (.chain h links) => PlanDecision.checkChain h links origin pure conditional release shown

def Via (plan : Option Plan) (ts : List Test) : Prop :=
  match plan with
  | none => ts = []
  | some (.graph g) => Route g 0 ts
  | some (.chain h links) => Chain links h ts

variable {origin shown : Nat} {pure conditional release : Bool} {walk : List Nat}
    {plan : Option Plan} {grant : Grant} {before inside : Mark} {removed : List Key}
    {uses forwards order : List Nat} {search survived : Option Bool} {emitted : Option Mark}

local notation "PrintOK" => render origin pure conditional release shown walk plan = true
local notation "RunOK" =>
  PlanAtom.check grant before inside removed plan uses forwards order search survived emitted = true

theorem question (hp : PrintOK) (q : shown = 2) {ts : List Test}
    (via : Via plan ts) : ¬Direct origin ts := by
  cases plan with
  | none =>
    have no := (PlanDecision.none_exact hp).question.mp q
    exact (no.2.1 trivial).elim
  | some p =>
    cases p with
    | graph g =>
      exact fun d => ((PlanDecision.graph_exact hp).question.mp q).2.1 ⟨ts, via, d⟩
    | chain h links =>
      obtain ⟨tests, path, choice⟩ := PlanDecision.chain_exact hp
      rw [(path ts).mp via]
      exact (choice.question.mp q).2.1

theorem routes :
    PlanAtom.HasPath grant before uses forwards plan ↔
      ∃ ts, Via plan ts ∧ ∀ t ∈ ts, Passes before (Exposed grant before) uses forwards t := by
  match plan with
  | none => simp [Via, PlanAtom.HasPath]
  | some (.graph _) | some (.chain ..) => rfl

/-- Quantify over arbitrary signed input weights, including a negative head,
and arbitrary consumer responses. No assumption of one-shot use is needed. -/
theorem emitted_requires_use (hp : PrintOK) (q : shown = 2) (ha : RunOK)
    {m : Mark} (present : emitted = some m) :
    m = before ∧ ∃ receiver ∈ uses, receiver ≠ origin := by
  obtain ⟨eq, _, path⟩ := (PlanAtom.emitted_iff ha m).mp present
  obtain ⟨ts, via, passing⟩ := routes.mp path
  refine ⟨eq, Classical.byContradiction fun no => question hp q via ?_⟩
  exact fun i mask mem => Classical.byContradiction fun ne =>
    no ⟨i, (passing (.consume i mask) mem).1, ne⟩

theorem unused (hp : PrintOK) (q : shown = 2) (ha : RunOK)
    (no : ∀ i ∈ uses, i = origin) : emitted = none := by
  cases emitted with
  | none => rfl
  | some m =>
    obtain ⟨_, i, used, ne⟩ := emitted_requires_use hp q ha rfl
    exact (ne (no i used)).elim

/-- The general graph is read as-is. For a compressed chain, order is a
certificate relating the selected shared suffix to its projection. -/
inductive Represents (a : Projected) : Option Plan → Prop where
  | graph : Represents a (some (.graph a.graph))
  | chain {h links indices} : PlanChain.check a.graph h links indices = true →
      Represents a (some (.chain h links))

variable {a : Projected} {s : Source}

theorem representation (r : Represents a plan)
    (accept : Test → Bool) (copy : accept .copy = true) :
    ReachCertificate.Reaches (PlanDecision.nextBy a.graph accept) [1] 0 ↔
      ∃ ts, Via plan ts ∧ ts.all accept = true := by
  cases r with
  | graph => exact PlanDecision.route_iff 0
  | @chain h links indices valid =>
    obtain ⟨_, ts, seen, chain, _⟩ := PlanChain.exact_of_check valid
    rw [PlanChain.reaches_iff valid seen accept copy]
    refine ⟨fun ok => ⟨_, chain, ok⟩, ?_⟩
    rintro ⟨other, path, ok⟩
    rw [PlanDecision.follow_of_chain path h (Nat.le_refl _)] at seen
    exact Option.some.inj seen ▸ ok

def accept (grant : Grant) (before : Mark) (uses forwards : List Nat) :=
  PlanSurvival.pass (PlanSurvival.protect (PlanSurvival.allows grant before.1) before)
    uses forwards

theorem path_iff (h : PlanReplay.check s (some a) = true) (r : Represents a plan) :
    PlanAtom.HasPath grant before uses forwards plan ↔
      Path s a (accept grant before uses forwards) := by
  rw [← PlanReplay.paths h, representation r _ rfl, routes]
  simp only [List.all_eq_true, accept, PlanSurvival.pass_iff, PlanSurvival.protected_pass,
    PlanSurvival.allows_iff, Exposed]

/-- Both the tests internal to a plan and the outer removal of a concrete
key are checked against their raw graphs. The table snapshots and the
association of each view with its plan are explicit inputs. -/
theorem output {n : Nat} (coord : Nat → Fin n)
    {p : ProjectedFlow.Pass} {b : GraphReplay.Boundaries}
    {views : List ProjectedFlow.View} {v : ProjectedFlow.View} {f ord probes}
    (valid : GraphReplay.check p b views = true) (mem : v ∈ views)
    (ret : (origin, f, ord, probes, removed) ∈ v.returns)
    (h : PlanReplay.check s (some a) = true) (r : Represents a plan)
    (ha : RunOK) (m : Mark) :
    emitted = some m ↔ m = before ∧
      ¬ (Exposed grant before ∧ f = false ∧
        RemovedKeys.Eligible origin p.handled p.contracts (before.1, before.2.1) ∧
        ¬ SignedProjection.Emits coord p false [(origin, (before.1, before.2.1))]
          (v.row, (before.1, before.2.1))) ∧
      Path s a (accept grant before uses forwards) := by
  rw [PlanAtom.emitted_iff ha, PlanAtom.Emits, Removed,
    SignedProjection.subtraction coord valid mem ret, path_iff h r]

end Yulang.PlanRelease
