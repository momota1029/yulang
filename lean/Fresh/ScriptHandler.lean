import Fresh.EffectStackDeck

/-! §5.2–5.5. Script control frames live above the scalar register VM.
    A shallow return address replaces the matching delimiter. Explicit
    reinstallation instead routes a normal return to the value arms. -/
namespace Fresh.ScriptHandler
open Effect.Branch.Machine.Seg

inductive Mode where
  | active | answering | shallow
  deriving DecidableEq, Repr

structure Frame where
  owner : Nat
  mode : Mode
  back : Nat
  deriving Repr

abbrev Accept := Nat → Bool

def accepts (test : Accept) (f : Frame) := decide (f.mode = .active) && test f.owner

structure Cut where
  inner : List Frame
  handler : Frame
  outer : List Frame

def search (test : Accept) : List Frame → Option Cut
  | [] => none
  | f::fs =>
    if accepts test f then some ⟨[],f,fs⟩
    else (search test fs).map fun c => { c with inner := f::c.inner }

theorem first (test : Accept) (stack : List Frame) (c : Cut) :
    search test stack = some c ↔ stack = c.inner ++ c.handler :: c.outer ∧
      (∀ f ∈ c.inner, accepts test f = false) ∧ accepts test c.handler = true := by
  induction stack generalizing c with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases c with | mk xs f fs => cases xs <;> cases h
  | cons f fs ih =>
    rcases c with ⟨xs,g,gs⟩
    cases e : accepts test f with
    | true =>
      cases xs with
      | nil => simp [search,e]; rintro rfl rfl; exact e
      | cons x xs => simp [search,e]; rintro rfl; simp [e]
    | false =>
      simp only [search,e,Bool.false_eq_true,ite_false,Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨ys,k,ks⟩,h,he⟩
        cases he
        obtain ⟨eq,m,yes⟩ := (ih _).mp h
        exact ⟨congrArg (List.cons f) eq,fun y hy => (List.mem_cons.mp hy).elim
          (fun h => h.symm ▸ e) (m y),yes⟩
      · rintro ⟨eq,m,yes⟩
        cases xs with
        | nil =>
          cases List.cons.inj eq
          simp_all
        | cons x xs =>
          obtain ⟨rfl,tail⟩ := List.cons.inj eq
          exact ⟨⟨xs,g,gs⟩,(ih _).mpr ⟨tail,fun y hy => m y (List.mem_cons_of_mem _ hy),yes⟩,rfl⟩

def entry (owner back : Nat) (wrap : Bool) : Frame :=
  ⟨owner,if wrap then .active else .shallow,back⟩

def resume (k : Saved Frame) (caller : Deck Frame) (owner back : Nat) (wrap : Bool) :=
  (caller.push (entry owner back wrap)).restore k

theorem stack (k : Saved Frame) (caller : Deck Frame) (owner back : Nat) (wrap : Bool) :
    (resume k caller owner back wrap).view =
      (saved k).reverse ++ entry owner back wrap :: caller.view := by
  rw [resume,Deck.restore_view,Deck.push_view]

theorem shallow (k : Saved Frame) (caller : Deck Frame) (owner back : Nat) (test : Accept)
    (skip : ∀ f ∈ (saved k).reverse, accepts test f = false) (c : Cut)
    (hit : search test caller.view = some c) :
    search test (resume k caller owner back false).view =
      some { c with inner := (saved k).reverse ++ entry owner back false :: c.inner } := by
  obtain ⟨eq,miss,yes⟩ := (first ..).mp hit
  rw [first,stack,eq]
  refine ⟨by simp,?_,yes⟩
  intro f m
  rcases List.mem_append.mp m with h | h
  · exact skip f h
  · rcases List.mem_cons.mp h with rfl|h
    · rfl
    · exact miss f h

theorem wrapped (k : Saved Frame) (caller : Deck Frame) (owner back : Nat) (test : Accept)
    (skip : ∀ f ∈ (saved k).reverse, accepts test f = false) (hit : test owner = true) :
    search test (resume k caller owner back true).view =
      some ⟨(saved k).reverse,entry owner back true,caller.view⟩ := by
  rw [first,stack]
  exact ⟨rfl,skip,by simp [accepts,entry,hit]⟩

theorem windows (k : Saved Frame) (caller : Deck Frame) (owner back : Nat) (wrap : Bool) :
    (resume k caller owner back wrap).old.length =
        k.length + (caller.push (entry owner back wrap)).freeze.length ∧
    (resume k caller owner back wrap).fresh = #[] := Deck.restore_count ..

variable {α : Type}
abbrev Cells (α : Type) := Nat → α

def restart (owns : Nat → Bool) (frozen live : Cells α) (reply : Nat) (value : α) :
    Cells α := fun i => if i = reply then value else if owns i then frozen i else live i

/-- The second invocation reads the first invocation's external writes
    but no update to the private segment or previous reply can leak. -/
theorem multishot (owns : Nat → Bool) (frozen live : Cells α) (reply : Nat)
    (firstValue secondValue : α) (run : Cells α → Cells α) :
    let after := run (restart owns frozen live reply firstValue)
    let again := restart owns frozen after reply secondValue
    again reply = secondValue ∧
      (∀ i, i ≠ reply → owns i = true → again i = frozen i) ∧
      (∀ i, i ≠ reply → owns i = false → again i = after i) := by
  exact ⟨by simp [restart],fun i ne h => by simp [restart,ne,h],
    fun i ne h => by simp [restart,ne,h]⟩
/-- A straight-line arm performs a sequence of writes before it
    transfers control. Observation of external writes is preserved. -/
def writes (cells : Cells α) : List (Nat × α) → Cells α
  | [] => cells
  | (i,x) :: tail => writes (fun j => if j = i then x else cells j) tail

theorem unchanged (owns : Nat → Bool) (before : Cells α) (ws : List (Nat × α))
    (outside : ∀ w ∈ ws, owns w.1 = false) (i : Nat) (localCell : owns i = true) :
    writes before ws i = before i := by
  induction ws generalizing before with
  | nil => rfl
  | cons w tail ih =>
    obtain ⟨j,x⟩ := w
    have ne : i ≠ j := by
      rintro rfl
      exact Bool.false_ne_true ((outside (i,x) (by simp)).symm.trans localCell)
    rw [writes,ih _ (fun w h => outside w (by simp [h]))]
    simp [ne]

/-- The one transfer in a tail arm needs no local copy. This only
    covers writes up to the transfer, not later uses of a continuation. -/
theorem elide (owns : Nat → Bool) (before : Cells α) (ws : List (Nat × α))
    (outside : ∀ w ∈ ws, owns w.1 = false) (reply : Nat) (v : α) :
    restart owns before (writes before ws) reply v =
      restart (fun _ => false) before (writes before ws) reply v := by
  funext i
  by_cases h : owns i = true
  · simp [restart,h,unchanged owns before ws outside i h]
  · simp [restart,h]

end Fresh.ScriptHandler
