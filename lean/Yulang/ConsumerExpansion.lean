import Yulang.ConsumerFork
import Yulang.ConsumerSelection

/-!
Select terminal arrows and any intervening input slots once per receiver.
Even if recursion forwards k to f, the first entry can select f. The
local expansion certificate then checks each alternative at every use,
not just the union of the permissions of the alternatives. The input
table describes the calls whose receivers have forwarding predecessors.
-/
namespace Yulang.ConsumerExpansion

open BoundaryCut (Rows row)
open ConsumerFork (Mask Call Branch)
open SchemeRow (Edge Path)

abbrev Search := Nat × List Nat × List Nat

structure Site where
  id : Nat
  receiver : Nat
  mask : Mask
  before : List Nat

structure Edit where
  shared : Nat
  after : List Nat
  call : Call
  moved : List Nat
  sharedCall : Call
  branches : List Branch

def traced (fw : Rows) (slots : List Nat) (r : Nat) (order targets : List Nat) : Bool :=
  ReachCertificate.check (row fw) [r] order &&
  decide (targets.Pairwise (· < ·)) &&
  decide (targets.Perm (order.filter fun i => !(fw.map Prod.fst).contains i || slots.contains i))

/-- A fully resolved choice uses the already installed argument
contracts. Only an open choice needs separate symbolic consumers. -/
def needsFork (slots targets : List Nat) : Bool :=
  decide (2 ≤ targets.length) && targets.any slots.contains

def localEdit (s : Site) (slots targets : List Nat) : Option Edit → Bool
  | none => !needsFork slots targets
  | some e => needsFork slots targets && e.sharedCall.isNone &&
    ConsumerFork.check s.id e.shared s.before targets s.mask e.after e.call e.moved e.branches

def check (fw : Rows) (slots : List Nat) (searches : List Search) (entries : List (Site × Option Edit)) : Bool :=
  decide (searches.map Prod.fst).Nodup &&
  decide (entries.map fun e => e.1.id).Nodup &&
  searches.all (fun (r, order, targets) => traced fw slots r order targets) &&
  entries.all fun (s, edit) => (searches.lookup s.receiver).any fun path =>
    localEdit s slots path.2 edit

variable {fw : Rows} {slots : List Nat} {searches : List Search} {entries : List (Site × Option Edit)}
  {s : Site} {edit : Option Edit} {order targets : List Nat} {r : Nat}

theorem terminals (h : traced fw slots r order targets = true) (i : Nat) :
    i ∈ targets ↔ Path (Edge fw) i r ∧ (ConsumerSelection.Endpoint fw i ∨ i ∈ slots) := by
  simp only [traced, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  rw [h.2.mem_iff, List.mem_filter, ReachCertificate.exact_of_check h.1.1]
  refine and_congr ?_ (by simp [ConsumerSelection.Endpoint])
  clear h
  constructor
  · intro found
    induction found with
    | seed mem => rw [List.mem_singleton.mp mem]; exact .refl _
    | step _ mem ih => exact .step mem ih
  · intro path
    induction path with
    | refl => exact .seed (by simp)
    | step e _ ih => exact .step ih e

theorem selected (h : check fw slots searches entries = true) (mem : (s,edit) ∈ entries) :
    ∃ order targets, searches.lookup s.receiver = some (order,targets) ∧
      traced fw slots s.receiver order targets = true ∧ localEdit s slots targets edit = true := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at h
  have ok := h.2 _ mem
  cases found : searches.lookup s.receiver with
  | none => simp [found] at ok
  | some pair =>
    obtain ⟨visit, ts⟩ := pair
    obtain ⟨pre, post, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨visit, ts, rfl, h.1.2 (s.receiver, visit, ts) (List.mem_iff_append.mpr ⟨pre, post, eq⟩),
      by simpa [found] using ok⟩

theorem unchanged (h : check fw slots searches entries = true) (mem : (s,edit) ∈ entries)
    (look : searches.lookup s.receiver = some (order, targets)) :
    edit = none ↔ targets.length < 2 ∨ ∀ t ∈ targets, t ∉ slots := by
  obtain ⟨_, _, same, _, ok⟩ := selected h mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans look))
  cases edit with
  | none =>
    simpa [localEdit, needsFork] using ok
  | some e =>
    have need := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    simp only [needsFork, Bool.and_eq_true_iff, decide_eq_true_eq, List.any_eq_true,
      List.contains_iff_mem] at need
    obtain ⟨ge,t,hit,slot⟩ := need
    exact iff_of_false (by simp) (not_or.mpr ⟨Nat.not_lt.mpr ge, fun no => no t hit slot⟩)

theorem branches {e : Edit} (h : check fw slots searches entries = true)
    (mem : (s, some e) ∈ entries) (t : Nat) :
    ([e.shared], some (t,s.mask)) ∈ e.branches ↔
      Path (Edge fw) t s.receiver ∧ (ConsumerSelection.Endpoint fw t ∨ t ∈ slots) := by
  obtain ⟨_, _, _, traced', ok⟩ := selected h mem
  obtain ⟨_, _, _, _, _, _, listed⟩ :=
    ConsumerFork.exact_of_check (Bool.and_eq_true_iff.mp ok).2
  rw [listed, ← terminals traced']
  simp

end Yulang.ConsumerExpansion
