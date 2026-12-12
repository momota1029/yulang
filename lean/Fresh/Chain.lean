import Fresh.Dispatch

namespace Fresh.Chain
open Flow Companion Qualified

/-- One lookup table for all positions. A producer can build nominal results.
    A structural method uses the more general Raw solver at the last dot. -/
inductive Member where
  | producer (body : Term 0)
  | structural (method : Method)

structure Library where
  scope : Scope
  member : Owner → String → Option Member

def advance (lib : Library) (k : String) : Result → Option Result
  | .nominal o v =>
    match lib.member o k with
    | some (.producer b) => some (plug v (result b))
    | _ => none
  | .field j v => if j = k then some v else none
  | .leaf _ => none

def follow (lib : Library) (s : Result) : List String → Option Result
  | [] => some s
  | k :: ks => (advance lib k s).bind fun t => follow lib t ks

/-- Reference judgment. Each method re-evaluates its body with the receiver's
    own payload, never the original argument unless they coincide. -/
inductive Path (lib : Library) : Tree Input → List String → Tree Input → Prop where
  | nil : Path lib t [] t
  | field : Path lib v ks t → Path lib (.field k v) (k :: ks) t
  | method : lib.member o k = some (.producer b) →
      Path lib (evaluate Fin.elim0 v b) ks t →
      Path lib (.nominal o v) (k :: ks) t

private theorem plug_result (v : Result) (b : Term 0) (x : Input) :
    plug (.leaf x) (plug v (result b)) = evaluate Fin.elim0 (plug (.leaf x) v) b := by
  rw [← result_exact]
  generalize result b = s
  induction s <;> simp_all [plug]

theorem follow_exact (lib : Library) (ks : List String) (s : Result) (x : Input)
    (t : Tree Input) :
    (follow lib s ks).map (plug (.leaf x)) = some t ↔ Path lib (plug (.leaf x) s) ks t := by
  induction ks generalizing s with
  | nil =>
    constructor
    · intro h; cases h; constructor
    · simp only [follow, Option.map_some, Option.some.injEq]
      generalize plug (.leaf x) s = a
      intro h; cases h; rfl
  | cons k ks ih =>
    cases s with
    | leaf =>
      constructor
      · intro h; contradiction
      · intro h; cases h
    | field j v =>
      constructor
      · intro h
        by_cases eq : j = k
        · subst j; exact .field ((ih v).mp (by simpa [follow, advance] using h))
        · simp [follow, advance, eq] at h
      · intro h
        cases h with
        | field hp => simpa [follow, advance] using (ih v).mpr hp
    | nominal o v =>
      constructor
      · intro h
        simp only [follow, advance] at h
        split at h
        · rename_i b hb
          apply Path.method hb
          rw [← plug_result]
          exact (ih _).mp h
        · contradiction
      · intro h
        cases h with
        | method hb hp =>
          rw [← plug_result] at hp
          simpa [follow, advance, hb] using (ih _).mpr hp

def Reaches (lib : Library) (e : Term 0) (ks : List String) (s : Result) :=
  ∀ x : Input, Path lib (evaluate Fin.elim0 (.leaf x) e) ks (plug (.leaf x) s)

theorem reaches_exact (lib e ks s) :
    follow lib (result e) ks = some s ↔ Reaches lib e ks s := by
  constructor
  · intro h x
    rw [← result_exact, ← follow_exact, h]
    rfl
  · intro h
    have hx := h .any
    rw [← result_exact, ← follow_exact] at hx
    obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hx
    rw [hv, plug_any_injective he]

/-- Embed a computed receiver into the single-dot solver. -/
def asTerm : Result → Term 0
  | .leaf _ => .var
  | .field k v => .record k (asTerm v)
  | .nominal o v => .construct o (asTerm v)

theorem result_asTerm (s : Result) : result (asTerm s) = s := by
  unfold result
  induction s <;> simp_all [asTerm, synthesize]

def Library.world (lib : Library) : World where
  scope := lib.scope
  member o k := match lib.member o k with
    | some (.structural m) => some m
    | _ => none

/-- A producer used at the last dot must have a representable structural result.
    An unsupported nominal result cannot fall through to a role. -/
def finish (lib : Library) (s : Result) (k : String) (cs : List Site) :
    Option (List Answer) :=
  match s with
  | .nominal o v =>
    match lib.member o k with
    | some (.producer b) => do
      let p ← payload (plug v (result b))
      return cs.map fun c => ⟨(p.fill c.arg).ty, none⟩
    | _ => dispatch lib.world (asTerm s) k cs
  | _ => dispatch lib.world (asTerm s) k cs

def inferChain (lib : Library) (e : Term 0) (ks : List String) (k : String)
    (cs : List Site) : Option (List Answer) := do
  let s ← follow lib (result e) ks
  finish lib s k cs

theorem chain_exact (lib e ks k cs as) :
    inferChain lib e ks k cs = some as ↔
      ∃ s, Reaches lib e ks s ∧ finish lib s k cs = some as := by
  simp only [inferChain, Option.bind_eq_bind, Option.bind_eq_some_iff, reaches_exact]

theorem chain_principal {lib : Library} {e ks o v k m p}
    (path : Reaches lib e ks (.nominal o v)) (shape : payload v = some p)
    (found : lib.member o k = some (.structural m)) (cs ts) :
    ((∃ x : Input, ∃ t, Typing [(p.fill x).ty] (bodyAt m (p.fill x)) t) ∧
      Checks m (cs.map (withPayload p)) ts) ↔
      ∃ as, inferChain lib e ks k cs = some as ∧ Fits as ts := by
  have ret : Returns (asTerm (.nominal o v)) o v :=
    (nominal_iff _ _ _).mp (result_asTerm _)
  have hit : lib.world.member o k = some m := by simp [Library.world, found]
  simpa [inferChain, (reaches_exact _ _ _ _).mpr path, finish, found] using
    dispatch_principal ret shape hit cs ts

theorem chain_unknown {lib : Library} {e ks}
    (path : Reaches lib e ks (.leaf ())) (k cs as) :
    inferChain lib e ks k cs = some as ↔ ∃ i, Picks lib.scope .var k i ∧
      Uses lib.scope .var k i (cs.map (Site.atOwner none)) as := by
  simpa [inferChain, (reaches_exact _ _ _ _).mpr path, finish, asTerm, Library.world] using
    dispatch_unknown lib.world .var (fun _ => rfl) k cs as

theorem chain_fallback {lib : Library} {e ks o v k p}
    (path : Reaches lib e ks (.nominal o v)) (shape : payload v = some p)
    (miss : lib.member o k = none) (cs as) :
    inferChain lib e ks k cs = some as ↔
      ∃ i, Only (lib.scope.roles k) i ∧ Uses lib.scope .var k (some i)
        ((cs.map (withPayload p)).map (Site.atOwner (some o))) as := by
  have ret : Returns (asTerm (.nominal o v)) o v :=
    (nominal_iff _ _ _).mp (result_asTerm _)
  have h : lib.world.member o k = none := by simp [Library.world, miss]
  simpa [inferChain, (reaches_exact _ _ _ _).mpr path, finish, miss, Library.world] using
    dispatch_fallback ret shape h cs as

theorem chain_producer {lib : Library} {e ks o v k b p}
    (path : Reaches lib e ks (.nominal o v)) (hit : lib.member o k = some (.producer b))
    (shape : payload (plug v (result b)) = some p) (cs) :
    inferChain lib e ks k cs = some (cs.map fun c => ⟨(p.fill c.arg).ty, none⟩) ∧
    ∀ x : Input, unpack (evaluate Fin.elim0 (plug (.leaf x) v) b) = some (p.fill x) := by
  constructor
  · simp [inferChain, (reaches_exact _ _ _ _).mpr path, finish, hit, shape]
  · intro x; rw [← plug_result]; exact payload_exact shape x

end Fresh.Chain
