import Fresh.ScalarFacts

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval Fresh.Mono Yulang

abbrev Profiles := Index (List Signature)

/-- The four singleton queries are necessary conditions only.
    One common capture assignment is still checked in attempt. -/
def profile (x : Scc.Output) (i : Nat) :=
  signatures.filter (fun s => available x [(i,s)])

def survey (x : Scc.Output) (t : Profiles) : List Nat → Profiles
  | [] => t
  | i::is => match t.read i with
    | some _ => survey x t is
    | none => survey x (t.write i (profile x i)) is

def offered (t : Profiles) (i : Nat) := (t.read i).getD signatures

theorem survey_read (x : Scc.Output) (t : Profiles) (is : List Nat) (i) :
    (survey x t is).read i =
      (t.read i).or (if i ∈ is then some (profile x i) else none) := by
  induction is generalizing t with
  | nil => simp [survey]
  | cons j is ih =>
    rw [survey]
    cases hit : t.read j <;> simp only [ih,Index.read_write]
    · by_cases h : i = j
      · subst j; simp [hit]
      · simp [h]
    · by_cases h : i = j
      · subst j; simp [hit]
      · simp [h]

theorem offered_mem {g x} (run : Scc.Online.infer g = some x) {r : Route}
    (ok : available x r = true) {i s} (hit : (i,s) ∈ r) (is : List Nat) :
    s ∈ offered (survey x .empty is) i := by
  rw [offered,survey_read,Index.read_empty,Option.none_or]
  split
  · exact List.mem_filter.mpr ⟨exhaustive s,available_subset run
      (List.cons_subset.mpr ⟨hit,List.nil_subset _⟩) ok⟩
  · exact exhaustive s

/-- Trace one callee per invocation of profile. Hits, including hits
    on the empty list, do not issue any further singleton queries. -/
def traced (x : Scc.Output) (t : Profiles) : List Nat → Profiles × List Nat
  | [] => (t,[])
  | i::is => match t.read i with
    | some _ => traced x t is
    | none =>
      let more := traced x (t.write i (profile x i)) is
      (more.1,i::more.2)

theorem trace_exact (x : Scc.Output) (t : Profiles) (is : List Nat) :
    (traced x t is).1 = survey x t is ∧ (traced x t is).2.Nodup ∧
      ∀ i, i ∈ (traced x t is).2 ↔ i ∈ is ∧ t.read i = none := by
  induction is generalizing t with
  | nil => simp [traced,survey]
  | cons j is ih =>
    rw [traced,survey]
    cases hit : t.read j with
    | some p =>
      obtain ⟨eq,nd,mem⟩ := ih t
      refine ⟨eq,nd,fun i => ?_⟩
      by_cases h : i = j
      · subst i; simp [mem,hit]
      · simp [mem,h]
    | none =>
      obtain ⟨eq,nd,mem⟩ := ih (t.write j (profile x j))
      refine ⟨eq,List.nodup_cons.mpr ⟨by simp [mem],nd⟩,fun i => ?_⟩
      by_cases h : i = j
      · subst i; simp [hit]
      · simp [mem,h]

def queries (x : Scc.Output) (is : List Nat) :=
  (traced x .empty is).2.flatMap (fun i => signatures.map (fun s => [(i,s)]))

theorem key_count {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub (.head _))
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have smaller : xs ⊆ l ++ r := by
      intro a h
      rcases List.mem_append.mp (sub (.tail _ h)) with left | right
      · exact List.mem_append_left _ left
      rcases List.mem_cons.mp right with rfl | mem
      · contradiction
      · exact List.mem_append_right _ mem
    have bound := ih tail smaller
    simp only [List.length_append,List.length_cons] at bound ⊢
    omega

theorem queries_le (x : Scc.Output) (is keys : List Nat) (cover : is ⊆ keys) :
    (queries x is).length ≤ 4 * keys.length := by
  obtain ⟨_,nd,mem⟩ := trace_exact x .empty is
  have sub : (traced x .empty is).2 ⊆ keys := fun i h => cover ((mem i).mp h).1
  have bound := key_count nd sub
  have count (ns : List Nat) :
      (ns.flatMap fun i => signatures.map (fun s => [(i,s)])).length = 4 * ns.length := by
    induction ns with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
      rw [show signatures.length = 4 from rfl]
      omega
  rw [queries,count]
  exact Nat.mul_le_mul_left _ bound

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
