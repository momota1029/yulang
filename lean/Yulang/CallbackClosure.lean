import Yulang.ExitTable

/-!
Graph::callback_boundaries, from the initial worklist to the arguments of
parameter_boundary. Each distinct (owner, q, result, declared) is numbered
by its first visit, starting at zero. The seeds and the first component of
each step contain these numbers. The second component lists every local
(f, owner) request, including repeats. Arrow triples are (input, output,
latent), with raw ids. The final list groups requests by arrow, with owners
in strictly increasing order. The order of the groups is not checked here.

The projection of states to numbers, the seeds, successors and local requests
are inputs. In particular, this does not infer them from the value graph.
-/
namespace Yulang.CallbackClosure

open ReachCertificate (Reaches)

abbrev Arrow := Nat × Nat × Nat
abbrev Step := List Nat × List (Arrow × Nat)
abbrev Cut := Arrow × List Nat

def next (steps : List Step) (i : Nat) := (steps[i]?.getD ([], [])).1

def Requested (seeds : List Nat) (steps : List Step) (f : Arrow) (owner : Nat) : Prop :=
  ∃ i, Reaches (next steps) seeds i ∧ (f, owner) ∈ (steps[i]?.getD ([], [])).2

def check (seeds : List Nat) (steps : List Step) (actual : List Cut) : Bool :=
  let requests := steps.flatMap Prod.snd
  ReachCertificate.check (next steps) seeds (List.range steps.length) &&
    decide (actual.map Prod.fst).Nodup &&
    (actual.all fun c =>
      !c.2.isEmpty && decide (c.2.Pairwise (· < ·)) &&
        c.2.all fun owner => requests.contains (c.1, owner)) &&
    requests.all fun q => ((actual.lookup q.1).getD []).contains q.2

variable {seeds : List Nat} {steps : List Step} {actual : List Cut}
    {f : Arrow} {owners : List Nat}

theorem visits_of_check (h : check seeds steps actual = true) (i : Nat) :
    i < steps.length ↔ Reaches (next steps) seeds i := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact List.mem_range.symm.trans (ReachCertificate.exact_of_check h.1.1.1 i)

theorem nodup_of_check (h : check seeds steps actual = true) : (actual.map Prod.fst).Nodup := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact h.1.1.2

private theorem lookup_of_mem (nd : (actual.map Prod.fst).Nodup) (mem : (f, owners) ∈ actual) :
    actual.lookup f = some owners := by
  obtain ⟨before, after, eq⟩ := List.mem_iff_append.mp mem
  rw [eq, List.map_append, List.map_cons, List.nodup_append] at nd
  refine List.lookup_eq_some_iff.mpr ⟨before, after, eq, ?_⟩
  intro c hc
  apply bne_iff_ne.mpr
  intro same
  exact nd.2.2 f (List.mem_map.mpr ⟨c, hc, same.symm⟩) f (by simp) rfl

private theorem requests_iff (h : check seeds steps actual = true) (owner : Nat) :
    (f, owner) ∈ steps.flatMap Prod.snd ↔ Requested seeds steps f owner := by
  simp only [Requested, ← visits_of_check h, List.mem_flatMap]
  constructor
  · rintro ⟨step, mem, req⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using req⟩
  · rintro ⟨i, hi, req⟩
    exact ⟨steps[i], List.getElem_mem hi, by simpa [List.getElem?_eq_getElem hi] using req⟩

theorem exact_of_check (h : check seeds steps actual = true) (f : Arrow) (owner : Nat) :
    (∃ os, (f, os) ∈ actual ∧ owner ∈ os) ↔ Requested seeds steps f owner := by
  rw [← requests_iff h]
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem] at h
  constructor
  · rintro ⟨os, mem, has⟩
    exact (h.1.2 _ mem).2 _ has
  · intro req
    have has := h.2 (f, owner) req
    change owner ∈ (actual.lookup f).getD [] at has
    cases found : actual.lookup f with
    | none => simp [found] at has
    | some os =>
      obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
      exact ⟨os, List.mem_iff_append.mpr ⟨before, after, eq⟩, by simpa [found] using has⟩

theorem owners_of_check (h : check seeds steps actual = true) (mem : (f, owners) ∈ actual) :
    owners ≠ [] ∧ owners.Pairwise (· < ·) ∧ owners.Nodup ∧
      ∀ owner, owner ∈ owners ↔ Requested seeds steps f owner := by
  have nd := nodup_of_check h
  have lookup := lookup_of_mem nd mem
  have shape : owners ≠ [] ∧ owners.Pairwise (· < ·) := by
    simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at h
    simpa using (h.1.2 _ mem).1
  refine ⟨shape.1, shape.2, List.nodup_iff_pairwise_ne.mpr (shape.2.imp Nat.ne_of_lt), ?_⟩
  intro owner
  rw [← exact_of_check h]
  refine ⟨fun has => ⟨owners, mem, has⟩, ?_⟩
  rintro ⟨os, other, has⟩
  exact Option.some.inj ((lookup_of_mem nd other).symm.trans lookup) ▸ has

theorem cuts_of_check (h : check seeds steps actual = true) (f : Arrow) :
    f ∈ actual.map Prod.fst ↔ ∃ owner, Requested seeds steps f owner := by
  constructor
  · rintro present
    obtain ⟨⟨_, os⟩, mem, rfl⟩ := List.mem_map.mp present
    cases os with
    | nil => exact False.elim ((owners_of_check h mem).1 rfl)
    | cons o os => exact ⟨o, (exact_of_check h _ _).mp ⟨_, mem, by simp⟩⟩
  · rintro ⟨owner, request⟩
    obtain ⟨os, mem, _⟩ := (exact_of_check h _ owner).mpr request
    exact List.mem_map.mpr ⟨_, mem, rfl⟩

/-- All owners requested for the same arrow participate in its grant test.
The nonempty group also sets the inner default for a missing declaration. -/
theorem permitted_of_check (h : check seeds steps actual = true) (mem : (f, owners) ∈ actual)
    (contracts : ExitTable.Contracts) (src parent : Nat) :
    ExitTable.Permitted contracts src parent owners ↔
      ExitTable.Allows contracts parent src True ∧
      ∀ owner, Requested seeds steps f owner → ExitTable.Allows contracts parent owner False := by
  obtain ⟨nonempty, _, _, exactOwners⟩ := owners_of_check h mem
  simp only [ExitTable.Permitted, exactOwners, eq_true nonempty]

/-- At an unhandled stamp whose last accepted exit carries this group's
owners, ordinary propagation requires a grant from every reachable request.
An earlier group may have been overwritten by a subsequent boundary. -/
theorem visible_of_checks {writes : List ExitTable.Write} {cells : List ExitTable.Cell}
    {contracts : ExitTable.Contracts} {src parent i : Nat} {targets normal : List Nat}
    {exit : Option ExitTable.Exit} {conversion : Option Nat} {table : List RowPropagation.Entry}
    {roots visible : List Nat} (stamp : Nat → Nat)
    (h : check seeds steps actual = true) (mem : (f, owners) ∈ actual)
    (last : ExitTable.Last writes src targets owners)
    (valid : ExitTable.check writes cells = true)
    (grants : ExitTable.checkGrant cells contracts src parent exit = true)
    (solved : RowPropagation.check table roots visible = true)
    (entry : table[i]? = some (false, exit.map (ExitTable.number stamp), normal, conversion)) :
    i ∈ visible ↔ ExitTable.Allows contracts parent src True ∧
      ∀ owner, Requested seeds steps f owner → ExitTable.Allows contracts parent owner False := by
  rw [← permitted_of_check h mem, (ExitTable.propagation_of_checks stamp valid grants solved entry).1]
  refine ⟨fun all => all targets owners last, ?_⟩
  intro allowed ts os other
  have same := ((ExitTable.lookup_of_check valid).mpr last).symm.trans
    ((ExitTable.lookup_of_check valid).mpr other)
  exact (Prod.mk.inj (Option.some.inj same)).2 ▸ allowed

end Yulang.CallbackClosure
