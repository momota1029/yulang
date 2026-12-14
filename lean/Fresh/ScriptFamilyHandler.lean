import Fresh.ScriptFamilyRows

/-! §5.1b. A handler can retain the old state, replace it, or replay
    the same shallow continuation with both states. Each step reinstalls
    the handler. A client may decide what to do next from a read. -/
namespace Fresh.Interval.UnionFlow.FamilyRows.State

inductive Action (α β : Type) where
  | done (b : β)
  | get (k : α → Action α β)
  | put (x : α) (k : Action α β)

variable {α β : Type}

def Fits (write read : Ty α) (result : Ty β) : Action α β → Prop
  | .done b => result b
  | .get k => ∀ x, read x → Fits write read result (k x)
  | .put x k => write x ∧ Fits write read result k

def handle (shots : List Bool) (s : α) : Action α β → List β
  | .done b => [b]
  | .get k => handle shots s (k s)
  | .put x k => shots.flatMap fun update => handle shots (if update then x else s) k

def Handles (shots : List Bool) (initial write read : Ty α) :=
  ∀ (s : α), initial s → ∀ (β : Type) (result : Ty β) (a : Action α β),
    Fits write read result a → ∀ b ∈ handle shots s a, result b

theorem sufficient (shots : List Bool) (initial write read : Ty α)
    (start : Sub initial read) (update : true ∈ shots → Sub write read) :
    Handles shots initial write read := by
  intro s hs B result a fits
  have mem := start s hs
  clear hs
  induction a generalizing s with
  | done b =>
    simpa only [handle,List.mem_singleton,forall_eq] using (show result b from fits)
  | get k ih =>
    rw [handle]
    exact ih s s (fits s mem) mem
  | put x k ih =>
    rw [Fits] at fits
    intro b h
    obtain ⟨replace,m,p⟩ := List.mem_flatMap.mp h
    apply ih _ fits.2 _ b p
    split
    · rename_i h
      exact update (h ▸ m) x fits.1
    · exact mem

/-- Two clients witness necessity. A write cannot be observed when
    no execution can even start, or when every resumption ignores it. -/
theorem exact (shots : List Bool) (initial write read : Ty α) :
    Handles shots initial write read ↔
      Sub initial read ∧ ((∃ s, initial s) → true ∈ shots → Sub write read) := by
  constructor
  · intro h
    constructor
    · intro s hs
      exact h s hs α read (.get .done) (fun _ m => m) s (by simp [handle])
    · rintro ⟨s,hs⟩ v x hx
      apply h s hs α read (.put x (.get .done)) ⟨hx,fun _ m => m⟩ x
      exact List.mem_flatMap.mpr ⟨true,v,by simp [handle]⟩
  · rintro ⟨start,update⟩ s hs
    exact sufficient shots initial write read start (update ⟨s,hs⟩) s hs

def allows (write : Ty α) (n : Nat) : Ty α := fun x => n ≠ 0 ∧ write x

/-- A zero write count means no write is available in this interface.
    A positive count permits any number of writes in the client. -/
def interfaceCheck (r : Report) (shots : List Bool) (n : Nat) :=
  check r && agrees r.published
    (r.initial :: if n ≠ 0 ∧ true ∈ shots then [r.written] else [])

/-- Exact for all well-typed clients of this read/write interface,
    not a claim of minimality for one fixed sequence of requests. -/
theorem uniform (r : Report) (shots : List Bool) (n : Nat)
    (ok : interfaceCheck r shots n = true) (inputs : Env α) (read : Ty α)
    (start : ∃ s, inputs r.initial s) :
    Admits r inputs read ↔ Handles shots (inputs r.initial) (allows (inputs r.written) n) read := by
  simp only [interfaceCheck,Bool.and_eq_true,same] at ok
  rw [← scheme _ ok.1,exact]
  constructor
  · intro covers
    refine ⟨covers _ ((ok.2 _).mpr (List.mem_cons_self ..)),?_⟩
    rintro _ m x ⟨pos,hx⟩
    exact covers r.written ((ok.2 _).mpr (by simp [pos,m])) x hx
  · rintro ⟨base,update⟩ i m
    rcases List.mem_cons.mp ((ok.2 i).mp m) with h | h
    · exact h ▸ base
    · split at h
      · rename_i steps
        have eq := List.mem_singleton.mp h
        subst i
        exact fun x hx => update start steps.2 x ⟨steps.1,hx⟩
      · contradiction

def work (x : α) : Nat → Action α α
  | 0 => .get .done
  | n+1 => .put x (work x n)

theorem evaluate (shots : List Bool) (initial x : α) (n : Nat) :
    handle shots initial (work x n) = run shots initial x n := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih => simp only [work,handle,run,ih]

end Fresh.Interval.UnionFlow.FamilyRows.State
