import Fresh.ScriptCallbackTransfer
import Fresh.ScriptTail

/-! A recursive back edge reads closures simultaneously. Each source tag
    selects a destination tag compiled for the destination's grant. -/
namespace Fresh.Effect.ScriptRows.CallbackState.Routing.Table
open Fresh.ScriptHandler Fresh.ScriptTail

def select (r : Cells Nat) (e : Edge) : Nat × Nat :=
  (e.dst, (e.choices.lookup (r e.src)).getD 0)

def moveAll (r : Cells Nat) (es : List Edge) : Cells Nat :=
  writes r (es.map (select r))

def execute : Cells Nat → List (List Edge) → Cells Nat
  | r, [] => r
  | r, es::rest => execute (moveAll r es) rest

/-- Track one callback through any sequence of simultaneous copies,
    permutations and rounds leaving that slot unchanged. -/
inductive Track (t : Table) : Nat → List (List Edge) → List Edge → Nat → Prop
  | done (i) : Track t i [] [] i
  | hold {i j es rest path} (keep : i ∉ es.map Edge.dst)
      (next : Track t i rest path j) : Track t i (es::rest) path j
  | step {j e es rest path} (unique : (es.map Edge.dst).Nodup)
      (edge : e ∈ es) (present : e ∈ t.edges) (next : Track t e.dst rest path j) :
      Track t e.src (es::rest) (e::path) j

variable {t : Table} {i j : Nat} {rounds : List (List Edge)} {path : List Edge}

theorem Track.replay (history : t.Track i rounds path j) (ok : t.check = true)
    (r : Cells Nat) (a : Entry) (member : r i ∈ t.tags i) (old : t.entry (r i) = some a) :
    t.Path i path j ∧ run (r i) path = some (execute r rounds j) := by
  induction history generalizing r a with
  | done i => exact ⟨.nil i, rfl⟩
  | @hold i j es rest path keep next ih =>
    have same : moveAll r es i = r i := by
      apply outside
      simpa [Function.comp_def, select] using keep
    obtain ⟨h, replay⟩ := ih (moveAll r es) a (same.symm ▸ member) (by rw [same, old])
    rw [same] at replay
    exact ⟨h, replay⟩
  | @step j e es rest path unique edge present next ih =>
    obtain ⟨u, b, choose, newMember, newEntry, _, _⟩ := t.step ok e present (r e.src) a member old
    have written : moveAll r es e.dst = u := by
      apply install
      · simpa [Function.comp_def, select] using unique
      · exact List.mem_map.mpr ⟨e, edge, by simp [select, choose]⟩
    obtain ⟨h, replay⟩ := ih (moveAll r es) b (by rw [written]; exact newMember)
      (by rw [written, newEntry])
    rw [written] at replay
    exact ⟨.cons present h, by simp [run, choose, replay, execute]⟩

/-- The selected code and environment are determined by origin.
    Its visibility to a newly installed handler is the intersection of
    the original permission and every grant on the transfer path. -/
theorem Track.dispatch (history : t.Track i rounds path j) (ok : t.check = true)
    (r : Cells Nat) (a : Entry) (member : r i ∈ t.tags i) (old : t.entry (r i) = some a) :
    ∃ b, execute r rounds j ∈ t.tags j ∧ t.entry (execute r rounds j) = some b ∧
      b.origin = a.origin ∧ ∀ k, b.mask.allows k = true ↔
        a.mask.allows k = true ∧ ∀ e ∈ path, e.grant.allows k = true := by
  obtain ⟨p, eq⟩ := history.replay ok r a member old
  obtain ⟨u, b, selected, mem, saved, origin, allow⟩ := t.dispatch ok p _ _ member old
  rw [eq] at selected
  cases selected
  exact ⟨b, mem, saved, origin, allow⟩

/-- Each destination receives at most one write. Sources may be copied
    to several destinations. Rounds can choose different edge sets. -/
def ValidRounds (t : Table) (rounds : List (List Edge)) : Prop :=
  ∀ es ∈ rounds, (es.map Edge.dst).Nodup ∧
    ∀ e ∈ es, e ∈ t.edges ∧ e.src ∈ t.ports.map Prod.fst

theorem history (valid : t.ValidRounds rounds) (output : j ∈ t.ports.map Prod.fst) :
    ∃ i path, i ∈ t.ports.map Prod.fst ∧ t.Track i rounds path j := by
  induction rounds with
  | nil => exact ⟨j, [], output, .done j⟩
  | cons es rest ih =>
    obtain ⟨i, path, mem, tail⟩ := ih (fun rs h => valid rs (List.mem_cons_of_mem _ h))
    by_cases h : i ∈ es.map Edge.dst
    · obtain ⟨e, used, rfl⟩ := List.mem_map.mp h
      obtain ⟨unique, known⟩ := valid es (by simp)
      obtain ⟨occ, src⟩ := known e used
      exact ⟨e.src, e :: path, src, .step unique used occ tail⟩
    · exact ⟨i, path, mem, .hold h tail⟩

/-- No history need be supplied. In particular the final slot can be
    tracked backwards through an arbitrary number of overwritten slots. -/
theorem all_slots (ok : t.check = true) (r : Cells Nat)
    (initial : ∀ i ∈ t.ports.map Prod.fst, r i ∈ t.tags i ∧ ∃ a, t.entry (r i) = some a)
    (valid : t.ValidRounds rounds) (output : j ∈ t.ports.map Prod.fst) :
    ∃ i path a b, t.Track i rounds path j ∧ t.entry (r i) = some a ∧
      execute r rounds j ∈ t.tags j ∧ t.entry (execute r rounds j) = some b ∧
      b.origin = a.origin ∧ ∀ k, b.mask.allows k = true ↔
        a.mask.allows k = true ∧ ∀ e ∈ path, e.grant.allows k = true := by
  obtain ⟨i, path, src, track⟩ := history valid output
  obtain ⟨member, a, old⟩ := initial i src
  obtain ⟨b, mem, saved, same, grants⟩ := track.dispatch ok r a member old
  exact ⟨i, path, a, b, track, old, mem, saved, same, grants⟩

end Fresh.Effect.ScriptRows.CallbackState.Routing.Table
