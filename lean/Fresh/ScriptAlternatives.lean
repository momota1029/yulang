import Fresh.ScriptShared

/-! §7.3. Branches keep separate computation rows through activation.
    Identical display names need only preserve unions at observed sites. -/
namespace Fresh.Effect.ScriptRows.Shared
open CollectorCheck
variable {n : Nat}

/-- Ports with the same display name need not carry the same marks.
    Taking their union for display is exact at every observation if
    and only if no observation distinguishes them. -/
theorem cooccurrence {ι κ σ : Type} (name : ι → κ) (uses : σ → ι → Prop) :
    (∀ i j, name i = name j → ∀ s, uses s i → uses s j) ↔
    ∀ (rows : ι → Row n) s x,
      (∃ i, uses s i ∧ ∃ j, name i = name j ∧ rows j x) ↔
      ∃ i, uses s i ∧ rows i x := by
  constructor
  · intro same rows s x
    constructor
    · rintro ⟨i,hi,j,eq,hit⟩
      exact ⟨j,same i j eq s hi,hit⟩
    · rintro ⟨i,hi,hit⟩
      exact ⟨i,hi,i,rfl,hit⟩
  · intro exactRows i j eq s hi
    obtain ⟨p,hp,hit⟩ := (exactRows (fun k _ => k = j) s (raw ⟨0,0⟩)).mp
      ⟨i,hi,j,eq,rfl⟩
    exact hit ▸ hp

structure Input where
  src : Nat
  allowed : List Nat
  excluded : List Pair

structure Branches where
  result : Nat
  edges : List (Nat × Nat × List Pair)
  first : Input
  rest : List Input

namespace Branches

variable (b : Branches)

def path (i : Input) : Shared.Path :=
  ⟨⟨[],b.edges.map fun (s,t,ks) => ⟨s,t,ks.map key⟩⟩,.only i.allowed,i.src,b.result⟩

def check := (b.first :: b.rest).all fun i =>
  let p := b.path i
  decide (p.dst ∈ p.graph.routes (.formal 0) p.src) &&
    CollectorCheck.Report.agrees (i.excluded.map key) p.cut

/-- As in Scheme.activate, test each permission separately before
    accumulating the resulting marks of this stage. -/
def activate (x : Mark n) :=
  ∃ i ∈ b.first :: b.rest, ∀ k ∈ i.excluded.map key, x ≠ raw k

theorem exact (ok : b.check = true) (x : Mark n) :
    b.activate x ↔ ∀ k ∈ Path.common (b.path b.first) (b.rest.map b.path), x ≠ raw k := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    CollectorCheck.Report.agrees_iff] at ok
  have live : ∀ p ∈ b.path b.first :: b.rest.map b.path, p.live := by
    rw [← List.map_cons]
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact (ok i hi).1
  rw [Path.residual _ _ live,← List.map_cons]
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨b.path i,List.mem_map.mpr ⟨i,hi,rfl⟩,(Filtered.route_exact ..).mpr ⟨(ok i hi).1,?_⟩⟩
    exact fun k hk => h k (((ok i hi).2 k).mpr hk)
  · rintro ⟨p,hp,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨i,hi,fun k hk => ((Filtered.route_exact ..).mp h).2 k (((ok i hi).2 k).mp hk)⟩

/-- Each alternative has one computation parameter. No requests are
    introduced by the arms independently of this parameter. -/
def report (i : Input) : StateRows.Report :=
  ⟨i.src, [], b.result, b.edges, [], i.allowed, i.excluded, []⟩

theorem checked (ok : b.check = true) {i : Input} (hi : i ∈ b.first :: b.rest) :
    (b.report i).check = true := by
  have h := List.all_eq_true.mp ok i hi
  simp only [StateRows.Report.check,report,List.all_nil,Bool.true_and,Bool.and_true,
    StateRows.Report.localKeys,List.filter_nil,List.map_nil,List.isEmpty_nil,
    CollectorCheck.Report.agrees]
  exact h

open StateRows

/-- Only the selected handler's own grant is installed. The result is
    safe for the joint row for every valid arm, including multi-shot
    reinstallation and bare resumption when the row admits it. -/
theorem execution (ok : b.check = true) {i : Input} (hi : i ∈ b.first :: b.rest)
    {w : Nat} {V A B : Type} (p : Program w V A B) (valid : p.Valid (b.report i))
    (base : Nat) (cells : ScriptHandler.Cells V) (input : Row n) (t : Trace n A)
    (h : safe input t) :
    safe (fun x => input x ∧ b.activate x) (p.execute (b.report i) base cells t) := by
  have graph := b.checked ok hi
  have run := p.execution _ graph valid input base cells t h
  rw [StateRows.Report.exact _ graph] at run
  refine Trace.Fits.mono run ?_ (fun _ => id)
  rintro x (⟨hx,pass⟩ | ⟨_,bad,_⟩)
  · exact ⟨hx,i,hi,pass⟩
  · contradiction

/-- The handler answers each listed operation, reinstalls itself and
    returns normal values unchanged. -/
def reinstall (i : Input) (reply : Key → Nat) : Program 0 Nat Nat Nat where
  matchesOp k _ _ := decide (k ∈ i.excluded.map key)
  value v _ := v
  arm k _ s := .again (reply k) s .done

/-- For independently selectable handlers of this form the joint row is
    also necessary. A surviving occurrence is witnessed by choosing its
    branch and giving it a computation consisting of one request. -/
theorem correspondence (ok : b.check = true) (reply : Input → Key → Nat)
    (input target : Row n) :
    (∀ x, input x → b.activate x → target x) ↔
    ∀ i ∈ b.first :: b.rest, ∀ t : Trace n Nat, safe input t →
      safe target ((reinstall i (reply i)).execute (b.report i) 0 (fun _ => 0) t) := by
  constructor
  · intro upper i hi t ht
    have valid : (reinstall i (reply i)).Valid (b.report i) :=
      ⟨fun _ hit _ _ => decide_eq_true hit, fun _ _ _ _ _ => True.intro⟩
    exact Trace.Fits.mono (b.execution ok hi _ valid 0 (fun _ => 0) input t ht)
      (fun x hx => upper x hx.1 hx.2) (fun _ => id)
  · rintro all x hx ⟨i,hi,pass⟩
    let p := reinstall i (reply i)
    let r := b.report i
    have miss : (p.handler (n+1)).accepts (admit r.mask x) 0
        (ScriptHandlerState.load 0 (fun _ => 0)) ≠ true := by
      intro hit
      obtain ⟨rawEq,mem⟩ := Bool.and_eq_true_iff.mp hit
      exact pass _ (of_decide_eq_true mem) ((admit_raw ..).mp (of_decide_eq_true rawEq)).1
    have out := all i hi (.ask x 0 .ret) ⟨hx,fun _ => True.intro⟩
    change safe target (p.execute r 0 (fun _ => 0) (.ask x 0 .ret)) at out
    rw [Program.execute,ScriptHandlerState.compile,Collect.moveMarks,ScriptHandlerState.run,
      ite_eq_right miss,Collect.moveMarks] at out
    simpa only [release_admit] using out.1

end Branches
end Fresh.Effect.ScriptRows.Shared
