import Fresh.IntervalReceiver

/-!
All outstanding sites in a round see the same information. A site
advances iff its own instantiated receiver has one distinct provider.
The old site number names the producer, but the probe reads slot zero.
-/
namespace Fresh.Interval.Scc.Online
open Method (Member Block)

def key (d : Dot) : Method.Site := {d.site with recv := 0}

def Choice (p : Program) (todo : List Dot) (ms : List Member) (d : Dot) (m : Member) :=
  ∃ a, p.Ready todo a ∧ (p.probe todo a d ms).Picks (key d) m

def pick (p : Program) (todo : List Dot) (ms : List Member) (a : Cache) (d : Dot) :=
  (p.probe todo a d ms).pick (key d)

variable {p : Program} {todo ds : List Dot} {ms : List Member} {a : Cache}
  {d : Dot} {m : Member}

theorem pick_exact (ok : p.Closed) (ready : p.Ready todo a) (d m) :
    pick p todo ms a d = some m ↔ Choice p todo ms d m := by
  rw [pick,Block.pick_exact]
  constructor
  · exact fun h => ⟨a,ready,h⟩
  · rintro ⟨b,h,chosen⟩
    have eq : p.probe todo a d ms = p.probe todo b d ms := by
      simp only [Program.probe,Program.receiver,ready.same_view ok h]
    rw [eq]; exact chosen

theorem Choice.sound (ok : p.Closed) (ch : Choice p todo ms d m) {σ}
    (valid : p.Preview todo d.site.caller σ) :
    Named.eval σ d.receiver = .any ∨ ∃ x, Named.eval σ d.receiver = .app m.owner x := by
  obtain ⟨a,h,chosen⟩ := ch
  exact Program.head_sound ok h (d := d) chosen.1.2.2 valid

structure Batch where
  chosen : Plan
  pending : List Dot
  deriving Repr

def Batch.add (r : Batch) (d : Dot) (m : Member) : Batch :=
  ⟨(d,m) :: r.chosen,r.pending⟩

def Batch.keep (r : Batch) (d : Dot) : Batch := ⟨r.chosen,d :: r.pending⟩

inductive Round (p : Program) (todo : List Dot) (ms : List Member) :
    List Dot → Batch → Prop where
  | nil : Round p todo ms [] ⟨[],[]⟩
  | take {d m ds r} : Choice p todo ms d m → Round p todo ms ds r →
      Round p todo ms (d :: ds) (r.add d m)
  | wait {d ds r} : (∀ m, ¬ Choice p todo ms d m) → Round p todo ms ds r →
      Round p todo ms (d :: ds) (r.keep d)

def scan (f : Dot → Option Member) : List Dot → Batch
  | [] => ⟨[],[]⟩
  | d :: ds =>
    let r := scan f ds
    match f d with
    | some m => r.add d m
    | none => r.keep d

theorem scan_count (f) (ds) :
    (scan f ds).chosen.length + (scan f ds).pending.length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases e : f d <;> simp only [scan,e,Batch.add,Batch.keep,List.length_cons] <;> omega

theorem progress {f ds} (h : (scan f ds).chosen ≠ []) :
    (scan f ds).pending.length < ds.length := by
  have pos := List.length_pos_iff.mpr h
  have eq := scan_count f ds
  omega

theorem scan_exact (ok : p.Closed) (ready : p.Ready todo a) (ds r) :
    scan (pick p todo ms a) ds = r ↔ Round p todo ms ds r := by
  induction ds generalizing r with
  | nil =>
    constructor
    · intro h; subst r; exact .nil
    · intro h; cases h; rfl
  | cons d ds ih =>
    constructor
    · rintro rfl
      have tail := (ih _).mp rfl
      rw [scan]
      cases e : pick p todo ms a d with
      | none =>
        apply Round.wait _ tail
        intro m ch
        rw [(pick_exact ok ready d m).mpr ch] at e; contradiction
      | some m => exact .take ((pick_exact ok ready _ _).mp e) tail
    · intro h
      rw [scan]
      cases h with
      | take ch tail => simp only [(ih _).mpr tail,(pick_exact ok ready _ _).mpr ch]
      | wait no tail =>
        have absent : pick p todo ms a d = none := by
          cases e : pick p todo ms a d with
          | none => rfl
          | some m => exact False.elim (no m ((pick_exact ok ready _ _).mp e))
        simp only [(ih _).mpr tail,absent]

variable {r : Batch}

theorem Round.partition (h : Round p todo ms ds r) :
    (r.chosen.map Prod.fst ++ r.pending).Perm ds := by
  induction h with
  | nil => exact .refl _
  | take _ _ ih => exact .cons _ ih
  | wait _ _ ih =>
    exact (List.perm_middle).trans (.cons _ ih)

theorem Round.selected (h : Round p todo ms ds r) (mem : (d,m) ∈ r.chosen) :
    Choice p todo ms d m := by
  induction h with
  | nil => contradiction
  | take ch _ ih =>
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; exact ch
    · exact ih old
  | wait _ _ ih => exact ih mem

theorem Round.waiting (h : Round p todo ms ds r) (mem : d ∈ r.pending) :
    ∀ m, ¬ Choice p todo ms d m := by
  induction h with
  | nil => contradiction
  | take _ _ ih => exact ih mem
  | wait no _ ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact no
    · exact ih old

end Fresh.Interval.Scc.Online
