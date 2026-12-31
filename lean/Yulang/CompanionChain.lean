import Std

/-!
# Following a linear chain of deferred companion selections (§6.4)

A site identifies the source occurrence, including its lexical context.
The ordinary resolver scans the pending sites on each new graph. The fast
path has the links in dependency order and uses the closed output after
the supplied arguments. Zero denotes selection with just the receiver.
-/
namespace Yulang.CompanionChain

structure Site where
  id : Nat
  supplied : Nat
  deriving DecidableEq

structure Hit (Receiver Method : Type) where
  site : Site
  receiver : Receiver
  method : Method

structure Resolver (Graph Receiver Method : Type) where
  ordinary : Graph → Site → Option (Receiver × Method)
  install : Graph → Hit Receiver Method → Graph
  select : Site → Receiver → Option Method
  output : Method → Nat → Option Receiver

variable {G R M : Type} (p : Resolver G R M)

def ready (g : G) (s : Site) : Option (Hit R M) :=
  (p.ordinary g s).map fun (r, m) => ⟨s, r, m⟩

/-- One successful wave removes one site. Exhausting the pending list
takes at most its original length in waves. -/
def waves : Nat → G → List Site → Option (List (Hit R M))
  | 0, _, pending => if pending.isEmpty then some [] else none
  | n + 1, g, pending => do
    let hit ← pending.findSome? (ready p g)
    return hit :: (← waves n (p.install g hit) (pending.erase hit.site))

def follow (r : R) : List Site → Option (List (Hit R M))
  | [] => some []
  | s :: rest => do
    let m ← p.select s r
    let hit := Hit.mk s r m
    if rest.isEmpty then return [hit]
    let next ← p.output m s.supplied
    return hit :: (← follow next rest)

/-- Local obligations on each ordinary graph. A proposed selection at the
supplied receiver is stable. All later sites are blocked on this graph.
A closed result must establish these same conditions at the next site. -/
def Linear (g : G) (r : R) : List Site → Prop
  | [] => True
  | s :: rest =>
    (∀ m, p.select s r = some m → p.ordinary g s = some (r, m)) ∧
    (∀ t ∈ rest, p.ordinary g t = none) ∧
    ∀ m next, p.select s r = some m → p.output m s.supplied = some next →
      Linear (p.install g ⟨s, r, m⟩) next rest

private theorem first {A : Type} {f : Site → Option A} {x : A}
    {s : Site} {pending rest : List Site} (order : pending.Perm (s :: rest))
    (hit : f s = some x) (blocked : ∀ t ∈ rest, f t = none) :
    pending.findSome? f = some x := by
  cases e : pending.findSome? f with
  | none =>
    have miss := List.findSome?_eq_none_iff.mp e s (order.mem_iff.mpr (.head _))
    rw [hit] at miss
    contradiction
  | some y =>
    obtain ⟨before, t, after, eq, found, _⟩ := List.findSome?_eq_some_iff.mp e
    have mem : t ∈ pending := by rw [eq]; simp
    rcases List.mem_cons.mp (order.mem_iff.mp mem) with rfl | later
    · exact found.symm.trans hit
    · rw [blocked t later] at found
      contradiction

/-- Equality of the entire trace, including receiver types and method
identities, even when the pending list is in a different order. -/
theorem agree {g : G} {r : R} {pending sites : List Site} {hits : List (Hit R M)}
    (order : pending.Perm sites) (ok : Linear p g r sites)
    (run : follow p r sites = some hits) :
    waves p pending.length g pending = some hits := by
  induction sites generalizing g r pending hits with
  | nil => rw [order.eq_nil]; exact run
  | cons s rest ih =>
    obtain ⟨stable, blocked, link⟩ := ok
    rw [follow] at run
    obtain ⟨m, chosen, more⟩ := Option.bind_eq_some_iff.mp run
    have nextHit : pending.findSome? (ready p g) = some ⟨s, r, m⟩ :=
      first order (by simp [ready, stable _ chosen])
        (fun t mem => by simp [ready, blocked t mem])
    have smaller : (pending.erase s).Perm rest := by simpa using order.erase s
    rw [order.length_eq, List.length_cons, waves, nextHit]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases rest with
    | nil => rw [smaller.eq_nil]; exact more
    | cons t tail =>
      obtain ⟨a, output, cont⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨xs, following, result⟩ := Option.bind_eq_some_iff.mp cont
      have eq := ih smaller (link m a chosen output) following
      rw [smaller.length_eq] at eq
      rw [eq]
      exact result

/-- Validate the proposed trace on the final graph. Restart on the
original graph if the proposal is incomplete or validation fails. -/
def checked (g : G) (r : R) (pending sites : List Site)
    (accept : G → List (Hit R M) → Bool) : Option (List (Hit R M)) :=
  let fallback := fun () => waves p pending.length g pending
  match follow p r sites with
  | some hits => if accept (hits.foldl p.install g) hits then some hits else fallback ()
  | none => fallback ()

/-- Validation must imply the intermediate obligations. Checking that
implication for a concrete implementation remains a separate task. -/
theorem checked_eq (g : G) (r : R) {pending sites : List Site}
    (order : pending.Perm sites) (accept : G → List (Hit R M) → Bool)
    (sound : ∀ hits, follow p r sites = some hits →
      accept (hits.foldl p.install g) hits = true → Linear p g r sites) :
    checked p g r pending sites accept = waves p pending.length g pending := by
  unfold checked
  cases run : follow p r sites with
  | none => rfl
  | some hits =>
    by_cases ok : accept (hits.foldl p.install g) hits = true
    · simpa only [ok, ite_true] using (agree p order (sound hits run ok) run).symm
    · simp [ok]

end Yulang.CompanionChain
