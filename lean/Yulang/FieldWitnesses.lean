import Std

/-!
# Two origins per field read

Fix one field and one visibility. Vertices and edges are restricted to
eligible ports, excluding both fixed and provided ports. An edge goes from
a read towards a predecessor of its value. A source must propagate even
when it does not count as an answer for itself.
-/
namespace Yulang.UnifiedInference.FieldWitnesses

variable {V : Type}

inductive Path (edge : V → V → Prop) (source : V) : V → Prop
  | refl : Path edge source source
  | step {i j} : Path edge source i → edge i j → Path edge source j

abbrev Table (V : Type) := V → List V

/-- A dropped origin is covered by two distinct retained origins. -/
def Covered (w : Table V) (i source : V) : Prop :=
  source ∈ w i ∨ ∃ a ∈ w i, ∃ b ∈ w i, a ≠ b

variable {edge : V → V → Prop} {read : V → Prop} {w : Table V} {i j source : V}

theorem Covered.other (h : Covered w i source) (avoid : V) (ne : source ≠ avoid) :
    ∃ a ∈ w i, a ≠ avoid := by
  rcases h with mem | ⟨a, ha, b, hb, ab⟩
  · exact ⟨source, mem, ne⟩
  · by_cases eq : a = avoid
    · exact ⟨b, hb, fun e => ab (eq.trans e.symm)⟩
    · exact ⟨a, ha, eq⟩

/-- A pair stays sufficient even if both of its members are dropped
at the next vertex. No choice of a common pair along a path is needed. -/
theorem Covered.step (h : Covered w i source)
    (sent : ∀ a ∈ w i, Covered w j a) : Covered w j source := by
  rcases h with mem | ⟨a, ha, b, hb, ab⟩
  · exact sent source mem
  · rcases sent a ha with keep | pair
    · obtain ⟨c, hc, ca⟩ := (sent b hb).other a ab.symm
      exact .inr ⟨c, hc, a, keep, ca⟩
    · exact .inr pair

theorem Path.covered (p : Path edge source j) (start : Covered w source source)
    (sent : ∀ a b, edge a b → ∀ s ∈ w a, Covered w b s) : Covered w j source := by
  induction p with
  | refl => exact start
  | step _ e ih => exact ih.step (sent _ _ e)

/-- The observation at every port is exactly the old per-source walk
excluding that port's own read, including in the presence of cycles. -/
theorem other_iff (valid : ∀ i s, s ∈ w i → read s ∧ Path edge s i)
    (seeds : ∀ s, read s → Covered w s s)
    (sent : ∀ a b, edge a b → ∀ s ∈ w a, Covered w b s) (i : V) :
    (∃ s ∈ w i, s ≠ i) ↔ ∃ s, read s ∧ Path edge s i ∧ s ≠ i := by
  constructor
  · rintro ⟨s, mem, ne⟩
    exact ⟨s, (valid i s mem).1, (valid i s mem).2, ne⟩
  · rintro ⟨s, hs, p, ne⟩
    exact (p.covered (seeds s hs) sent).other i ne

/-- A seed or one transmission from an accepted predecessor. -/
def Arrival (edge : V → V → Prop) (read : V → Prop) (w : Table V) (i s : V) : Prop :=
  (read s ∧ s = i) ∨ ∃ a, s ∈ w a ∧ edge a i

def Fresh (w : Table V) (i s : V) : Prop := s ∉ w i ∧ (w i).length < 2

/-- All pending arrivals have been considered. -/
def Done (edge : V → V → Prop) (read : V → Prop) (w : Table V) : Prop :=
  ∀ i s, Arrival edge read w i s → ¬Fresh w i s

variable [DecidableEq V]

/-- Only accepted arrivals enter the trace, in reverse order.
Each acceptance expands the outgoing edges of that vertex once. -/
inductive Run (edge : V → V → Prop) (read : V → Prop) :
    Table V → List (V × V) → Prop
  | empty : Run edge read (fun _ => []) []
  | accept {w events i s} (prev : Run edge read w events)
      (arrived : Arrival edge read w i s) (fresh : Fresh w i s) :
      Run edge read (fun j => if j = i then s :: w i else w j) ((i, s) :: events)

variable {events : List (V × V)}

theorem Run.valid (r : Run edge read w events) (i s : V) (mem : s ∈ w i) :
    read s ∧ Path edge s i := by
  induction r generalizing i s with
  | empty => simp at mem
  | @accept w events j t prev arrived fresh ih =>
    by_cases eq : i = j
    · subst i
      simp only [↓reduceIte, List.mem_cons] at mem
      rcases mem with rfl | old
      · rcases arrived with ⟨hs, rfl⟩ | ⟨a, ha, next⟩
        · exact ⟨hs, .refl⟩
        · obtain ⟨hs, p⟩ := ih _ _ ha
          exact ⟨hs, p.step next⟩
      · exact ih _ _ old
    · exact ih _ _ (by simpa [eq] using mem)

def sentFrom (events : List (V × V)) (i : V) : List V :=
  events.filterMap fun e => if i = e.1 then some e.2 else none

theorem Run.account (r : Run edge read w events) (i : V) :
    sentFrom events i = w i ∧ (w i).Nodup ∧ (w i).length ≤ 2 := by
  induction r with
  | empty => simp [sentFrom]
  | @accept w events j t prev arrived fresh ih =>
    rcases ih with ⟨eq, unique, bound⟩
    unfold sentFrom at eq ⊢
    by_cases h : i = j
    · subst j
      simp [eq, fresh.1, unique, Nat.succ_le_of_lt fresh.2]
    · simp [h, eq, unique, bound]

theorem Run.edge_expansions_le (r : Run edge read w events) (i : V) :
    (sentFrom events i).length ≤ 2 := by
  rw [(r.account i).1]
  exact (r.account i).2.2

theorem Run.covered (r : Run edge read w events) (done : Done edge read w)
    (arrived : Arrival edge read w i source) : Covered w i source := by
  by_cases mem : source ∈ w i
  · exact .inl mem
  · have full := fun h => done _ _ arrived ⟨mem, h⟩
    have unique := (r.account i).2.1
    right
    match h : w i with
    | [] => simp [h] at full
    | [_] => simp [h] at full
    | a :: b :: rest =>
      rw [h] at unique
      exact ⟨a, by simp, b, by simp, fun eq =>
        (List.nodup_cons.mp unique).1 (by simp [eq])⟩

theorem Run.exact (r : Run edge read w events) (done : Done edge read w) (i : V) :
    (∃ s ∈ w i, s ≠ i) ↔ ∃ s, read s ∧ Path edge s i ∧ s ≠ i :=
  other_iff r.valid (fun _ hs => r.covered done (.inl ⟨hs, rfl⟩))
    (fun a _ e _ mem => r.covered done (.inr ⟨a, mem, e⟩)) i

/-- Charge a scan of the outgoing adjacency list on each expansion.
Take `vertices` to list the graph once and `degree` to include repeated
edges. Rejected arrivals do not scan adjacency lists. -/
theorem Run.scans_le (r : Run edge read w events) (vertices : List V) (degree : V → Nat) :
    (vertices.map (fun i => (sentFrom events i).length * degree i)).sum ≤
      2 * (vertices.map degree).sum := by
  induction vertices with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (r.edge_expansions_le i)) ih

end Yulang.UnifiedInference.FieldWitnesses
