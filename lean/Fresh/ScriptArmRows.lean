import Fresh.ScriptStored

/-! §5.3–5.5. A fixed source arm may itself send requests. Its static
    row accounts for them even at an instantiation which cannot enter
    the arm. Characterize the least operational bound separately. -/
namespace Fresh.Effect.ScriptRows.StateRows.Source
open CollectorCheck ScriptHandlerState

variable {n : Nat}

namespace Expr

def sends : Expr → List Key
  | .send op => [key op]
  | .add a b => a.sends ++ b.sends
  | _ => []

def bypass : Expr → Bool
  | .bare _ => true
  | .add a b => a.bypass || b.bypass
  | _ => false

/-- Traces in this calculus are well founded. Every sequential operand
    can reach its successor for some sequence of answers. -/
private theorem split_safe {a : Trace n Nat} {f : Nat → Trace n Nat} {q : Row n}
    (h : safe q (a.bind f)) : safe q a ∧ ∃ x, safe q (f x) := by
  induction a with
  | ret x => exact ⟨True.intro,x,h⟩
  | ask _ _ _ ih =>
    exact ⟨⟨h.1,fun i => (ih i (h.2 i)).1⟩,(ih 0 (h.2 0)).2⟩

theorem exposes (e : Expr) (s : Nat) (k : Nat → Trace n Nat)
    (inst : Nat → Args 1 Nat → Trace n Nat) (q : Row n)
    (h : safe q (e.eval s k inst)) :
    (∀ op ∈ e.sends, q (raw op)) ∧ (e.bypass = true → ∃ i, safe q (k i)) := by
  induction e with
  | send op =>
    exact ⟨fun j m => (List.mem_singleton.mp m).symm ▸ h.1, fun bad => by contradiction⟩
  | bare a => exact ⟨fun _ m => by contradiction,fun _ => ⟨_,h⟩⟩
  | add a b ia ib =>
    rw [eval] at h
    obtain ⟨ha,_,hb⟩ := split_safe h
    have left := ia ha
    have right := ib (split_safe hb).1
    exact ⟨fun j m => (List.mem_append.mp m).elim (left.1 j) (right.1 j),
      fun yes => (Bool.or_eq_true_iff.mp yes).elim left.2 right.2⟩
  | _ => simp [sends,bypass]

end Expr

namespace Decl
variable (d : Decl) (r : Report)

/-- In addition to the safety check, require that the graph does not
    invent local keys or leave an unnecessary path around a total catch. -/
def precise : Bool :=
  d.check r && CollectorCheck.Report.agrees (r.emitted.map key) d.arm.sends &&
    (!r.mask.allows (key d.op) || d.arm.bypass || decide (key d.op ∈ r.excluded.map key))

def enabled (input : Row n) : Prop :=
  input (raw (key d.op)) ∧ r.mask.allows (key d.op) = true

def live (input : Row n) : Row n := fun x =>
  (input x ∧ ∀ k ∈ r.excluded.map key, x ≠ raw k) ∨
  (d.enabled r input ∧ ∃ k ∈ r.emitted.map key, x = raw k)

theorem upper (graph : r.check = true) (input : Row n) (x : Mark n) :
    d.live r input x → r.forced r.result input x := by
  rw [r.exact graph]
  exact fun h => h.imp_right And.right

theorem active (graph : r.check = true) (input : Row n) (yes : d.enabled r input) :
    d.live r input = r.forced r.result input := by
  rw [r.exact graph]
  funext x
  simp only [live,yes,true_and,Report.projected]

theorem mono {input upper : Row n} (le : ∀ x, input x → upper x) :
    ∀ x, d.live r input x → d.live r upper x := by
  rintro x (⟨hx,pass⟩ | ⟨⟨hx,allow⟩,sent⟩)
  · exact .inl ⟨le _ hx,pass⟩
  · exact .inr ⟨⟨le _ hx,allow⟩,sent⟩

/-- Aliases share one input. A local send needs an actual route into
    the arm at some use. This also handles the empty family of uses. -/
theorem shared_live {ι : Type} (rows : ι → Row n) :
    d.live r (shared rows) = shared (fun i => d.live r (rows i)) := by
  funext x
  apply propext
  constructor
  · rintro (⟨⟨i,hx⟩,pass⟩ | ⟨⟨⟨i,hx⟩,allow⟩,sent⟩)
    · exact ⟨i,.inl ⟨hx,pass⟩⟩
    · exact ⟨i,.inr ⟨⟨hx,allow⟩,sent⟩⟩
  · rintro ⟨i,h⟩
    exact d.mono r (input := rows i) (fun _ h => ⟨i,h⟩) x h

private theorem hit (x : Mark n) (i s : Nat) :
    (d.handler (n+1)).accepts (admit r.mask x) i (fun _ => s) = true ↔
      x = raw (key d.op) ∧ r.mask.allows (key d.op) = true := by
  rw [← admit_raw]
  simp only [handler,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨a,b⟩ => a.trans (congrArg raw b),
    fun e => ⟨by rw [e]; rfl,congrArg Mark.key e⟩⟩

theorem safe_live (graph : r.check = true) (ok : d.check r = true)
    (input : Row n) (s : Nat) (t : Trace n Nat) (h : safe input t) :
    safe (d.live r input) (d.interpret r s t) := by
  induction t with
  | ret => exact True.intro
  | ask x i k ih =>
    have regular := d.execution r graph ok input s (.ask x i k) h
    have keep : ∀ j ∈ r.excluded.map key, j = key d.op :=
      fun _ m => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ m)
    by_cases yes : (d.handler (n+1)).accepts (admit r.mask x) i (fun _ => s) = true
    · obtain ⟨eq,allow⟩ := (d.hit r x i s).mp yes
      rw [d.active r graph input ⟨eq ▸ h.1,allow⟩]
      exact regular
    · rw [interpret,Collect.moveMarks,run,ite_eq_right yes,Collect.moveMarks,release_admit]
      refine ⟨.inl ⟨h.1,?_⟩,fun j => ih j (h.2 j)⟩
      intro j m eq
      have caught := (CollectorCheck.Report.agrees_iff ..).mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp graph).1).2 j |>.mp m
      have allow := (Bool.and_eq_true_iff.mp (List.mem_filter.mp caught).2).1
      rw [keep j m] at allow eq
      exact yes ((d.hit r x i s).mpr ⟨eq,allow⟩)

private theorem lift_safe (t : Trace (n+1) Nat) (target : Row n)
    (h : safe target (Collect.moveMarks release t)) : safe (fun y => target (release y)) t := by
  induction t with
  | ret => exact True.intro
  | ask _ _ _ ih => exact ⟨h.1,fun j => ih j (h.2 j)⟩

def twice (x : Mark n) (tail : Nat → Nat → Trace n Nat) : Trace n Nat :=
  .ask x 0 (fun i => .ask x 0 (tail i))

/-- Two copies suffice even for a bare resumption. Its first request
    enters the arm, the second one can then escape through the suffix. -/
theorem necessary (ok : d.precise r = true) (input target : Row n) (s : Nat)
    (probes : ∀ x, input x → ∃ tail, safe target (d.interpret r s (twice x tail))) :
    ∀ x, d.live r input x → target x := by
  simp only [precise,Bool.and_eq_true,CollectorCheck.Report.agrees_iff,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  have entered (x : Mark n) (hx : input x)
      (hit : x = raw (key d.op) ∧ r.mask.allows (key d.op) = true) :
      (∀ j ∈ d.arm.sends, target (raw j)) ∧ (d.arm.bypass = true → target x) := by
    obtain ⟨tail,ht⟩ := probes x hx
    rw [interpret,twice,Collect.moveMarks,run,ite_eq_left ((d.hit r x 0 s).mpr hit)] at ht
    have safeArm := lift_safe _ _ ht
    rw [handler] at safeArm
    obtain ⟨localKeys,escapes⟩ := Expr.exposes _ _ _ _ _ safeArm
    refine ⟨localKeys,fun bare => ?_⟩
    obtain ⟨i,hi⟩ := escapes bare
    have head : target (release (admit r.mask x)) := hi.1
    rwa [release_admit] at head
  rintro x (⟨hx,pass⟩ | ⟨⟨hx,allow⟩,j,m,rfl⟩)
  · obtain ⟨tail,ht⟩ := probes x hx
    rw [interpret,twice,Collect.moveMarks,run] at ht
    split at ht
    · rename_i hit
      have yes := (d.hit r x 0 s).mp hit
      apply (entered x hx yes).2
      exact (ok.2.resolve_right fun mem => pass _ mem yes.1).resolve_left (by simp [yes.2])
    · rw [Collect.moveMarks,release_admit] at ht
      exact ht.1
  · exact (entered _ hx ⟨rfl,allow⟩).1 _ ((ok.1.2 j).mp m)

theorem least (graph : r.check = true) (ok : d.precise r = true)
    (input target : Row n) (s : Nat) :
    (∀ x, d.live r input x → target x) ↔
      ∀ t, safe input t → safe target (d.interpret r s t) := by
  constructor
  · intro upper t h
    have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact (d.safe_live r graph valid input s t h).mono upper (fun _ => id)
  · intro all
    exact d.necessary r ok input target s fun _ hx =>
      ⟨fun _ => .ret,all _ ⟨hx,fun _ => ⟨hx,fun _ => True.intro⟩⟩⟩

end Decl
end Fresh.Effect.ScriptRows.StateRows.Source
