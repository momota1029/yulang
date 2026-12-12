import Fresh.IntervalProbeRename

/-! Resolve a dot whose receiver is a variable directly in the caller's
    shared view. No fresh expression or auxiliary receiver is required. -/
namespace Fresh.Interval.Probe
open Refine (I)
open Scc Method LetPoly

def shiftSlot := weave outer (inner ∘ inner) ∘ weave (outer ∘ Nat.succ) inner
def restore (i : Nat) := weave (push (outer i) outer) (inner ∘ fun j => j/2)

theorem shift_outer (i) : shiftSlot (outer i) = outer (i+1) := by
  simp [shiftSlot]

theorem restore_shift (i j) : restore i (shiftSlot j) = j := by
  have h : restore i ∘ shiftSlot = id := by
    apply slots
    · intro x; simp [restore,shift_outer,push]
    · intro x; simp [restore,shiftSlot]; unfold inner; omega
  exact congrFun h j

def alias (i : Nat) (cs : Constraints) : Constraints :=
  (.hole (outer (i+1)),.hole 0) :: (.hole 0,.hole (outer (i+1))) :: edges shiftSlot cs

theorem alias_exact (i cs k) :
    Block.lower (saturate (alias i cs)) 0 k ↔ Block.lower (saturate cs) (outer i) k := by
  constructor
  · intro h
    change Block.lower (saturate cs) (restore i 0) k
    apply head_map (restore i) _ h
    intro a b e
    rcases List.mem_cons.mp e with eq | more
    · cases eq; left; simp [relabel,restore,push,outer,weave]
    rcases List.mem_cons.mp more with eq | rest
    · cases eq; left; simp [relabel,restore,push,outer,weave]
    obtain ⟨⟨u,v⟩,mem,eq⟩ := List.mem_map.mp rest
    cases eq
    rw [undo (restore_shift i),undo (restore_shift i)]
    exact .inr (.given mem)
  · intro h
    have included (a b) (e : (a,b) ∈ cs) :
        Related (alias i cs) (relabel shiftSlot a) (relabel shiftSlot b) :=
      .inr (.given (.tail _ (.tail _ (List.mem_map.mpr ⟨(a,b),e,rfl⟩))))
    obtain ⟨t,m⟩ := head_map shiftSlot included h
    rw [shift_outer] at m
    exact ⟨t,(saturated _).trans m (kept _ (.head _))⟩

variable (p : Program) (todo : List Dot) (a : Cache) (d : Dot) (ms : List Member)

def shared (i : Nat) := saturate (Center.compile p.variance (p.view todo a i).clauses)

theorem shared_eq {i j} (h : j ∈ p.members i) : shared p todo a j = shared p todo a i := by
  simp only [shared,Program.view,Program.visible,Program.same_members h]

theorem seed_eq {i} (h : d.receiver = .var i) :
    (p.probe todo a d ms).seed =
      alias i (Center.compile p.variance (p.view todo a d.site.caller).clauses) := by
  let cs := (p.view todo a d.site.caller).clauses
  let f := weave outer (inner ∘ inner)
  let g := weave (outer ∘ Nat.succ) inner
  have eq : Center.compile p.variance ((cs.map (move g)).map (move f)) =
      edges shiftSlot (Center.compile p.variance cs) := by
    rw [compile_move,compile_move]
    simp only [edges,List.map_map,Function.comp_def]
    have comp (t) : relabel f (relabel g t) = relabel shiftSlot t := by
      induction t <;> simp_all only [relabel]
      rfl
    simp only [comp]
  simp only [Method.Block.seed,Method.Block.initial,Program.probe,Program.receiver,h,
    List.map_nil,List.append_nil,Formula.both,Formula.free,Formula.pull]
  rw [alias,← eq]
  simp only [List.map_cons,List.map_nil,move,rename,weave_outer]
  rfl

theorem lower_exact {i} (h : d.receiver = .var i)
    (cov : ∀ k, p.variance k ≠ .invariant) (k) :
    (p.probe todo a d ms).Head 0 k ↔ Block.lower (shared p todo a d.site.caller) (outer i) k := by
  let b := p.probe todo a d ms
  have cl : b.Closed (saturate b.seed) :=
    ⟨kept _,Policy.close_sat _,fun {_ k _ _} inv => False.elim (cov k inv),
      fun _ h => by cases h⟩
  rw [shared,← alias_exact,← seed_eq p todo a d ms h]
  exact ⟨fun head => head _ cl,fun ⟨t,m⟩ g done =>
    ⟨t,Policy.least_sat done.graph done.source m⟩⟩

def pick (graph : Constraints) (slot : Nat) (key : String) (registry : List Member) :=
  Block.unique (registry.filter fun m =>
    decide (m.key = key) && Block.sees graph (outer slot) m.owner).eraseDups

theorem pick_eq {i} (h : d.receiver = .var i) (cov : ∀ k, p.variance k ≠ .invariant) :
    pick (shared p todo a d.site.caller) i d.site.key ms = Online.pick p todo ms a d := by
  unfold pick Online.pick Method.Block.pick Method.Block.possible
  congr 2
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Block.sees_exact,Block.head_exact,Online.key,
    lower_exact p todo a d ms h cov]
  rfl

end Fresh.Interval.Probe
