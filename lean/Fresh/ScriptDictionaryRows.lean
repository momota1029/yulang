import Fresh.ScriptShared
import Fresh.ScriptArmRows
import Fresh.ScriptMethodBody

/-! §5.5 and §6.3. Several calls use one associated row. Each occurrence
    has its own path to the observation. A single model realizes the
    least upper bound of the whole graph, even in the presence of cycles. -/
namespace Fresh.Effect.ScriptRows.DictionaryRows
open CollectorCheck
open StateRows (safe)
open Index.Report (Sub)

structure Use where
  src : Nat
  removed : List Pair

structure Report where
  result : Nat
  edges : List (Nat × Nat × List Pair)
  first : Use
  rest : List Use

variable {n : Nat}

def keep (ks : List Key) (x : Mark n) := ∀ k ∈ ks, x ≠ raw k

def Use.passes (c : Use) (x : Mark n) := keep (c.removed.map key) x

namespace Report
variable (r : DictionaryRows.Report)

def calls := r.first :: r.rest

def graph : Filtered :=
  ⟨r.calls.map fun c => (c.src,.formal 0),
    r.edges.map fun (s,t,ks) => ⟨s,t,ks.map key⟩⟩

def path (c : Use) : Shared.Path := ⟨r.graph,.glob,c.src,r.result⟩

def check := r.calls.all fun c =>
  decide (r.result ∈ r.graph.routes (.formal 0) c.src) &&
    CollectorCheck.Report.agrees (c.removed.map key) (r.path c).cut

def output (input : Row n) : Row n := fun x =>
  input x ∧ ∃ c ∈ r.calls, c.passes x

def Models (input : Row n) :=
  r.graph.Admissible (fun _ => .glob) (fun _ => input)

theorem projection (ok : r.check = true) (input : Row n) (x : Mark n) :
    r.output input x ↔ ∃ y, r.graph.trace (fun _ => .glob) (fun _ => input) r.result y ∧ release y = x := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    CollectorCheck.Report.agrees_iff] at ok
  constructor
  · rintro ⟨mem,c,hc,pass⟩
    refine ⟨_,⟨(c.src,.formal 0),List.mem_map.mpr ⟨c,hc,rfl⟩,x,mem,rfl,?_⟩,release_admit ..⟩
    exact (Filtered.route_exact ..).mpr ⟨(ok c hc).1,fun k hk => pass k (((ok c hc).2 k).mpr hk)⟩
  · rintro ⟨_,⟨s,h,y,mem,rfl,route⟩,rfl⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    rw [release_admit]
    exact ⟨mem,c,hc,fun k hk => ((Filtered.route_exact ..).mp route).2 k (((ok c hc).2 k).mp hk)⟩

theorem principal (ok : r.check = true) (input target : Row n) :
    Sub (r.output input) target ↔
    ∃ m, r.Models input m ∧ ∀ y, m r.result y → target (release y) := by
  constructor
  · intro cover
    exact ⟨_,r.graph.admissible _ _,fun y h =>
      cover _ ((r.projection ok input _).mpr ⟨y,h,rfl⟩)⟩
  · intro sol x h
    obtain ⟨m,adm,cover⟩ := sol
    obtain ⟨y,hit,rfl⟩ := (r.projection ok input x).mp h
    exact cover y (r.graph.minimal _ _ adm _ _ hit)

def common := Shared.Path.common (r.path r.first) (r.rest.map r.path)

theorem shared (ok : r.check = true) (input : Row n) (x : Mark n) :
    r.output input x ↔ input x ∧ keep r.common x := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    CollectorCheck.Report.agrees_iff] at ok
  have live : ∀ p ∈ r.path r.first :: r.rest.map r.path, p.live := by
    rw [← List.map_cons]
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact (ok c hc).1
  unfold output keep common
  rw [Shared.Path.residual _ _ live,← List.map_cons]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c,hc,pass⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(Filtered.route_exact ..).mpr
      ⟨(ok c hc).1,fun k hk => pass k (((ok c hc).2 k).mpr hk)⟩⟩
  · rintro ⟨p,hp,yes⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact ⟨c,hc,fun k hk => ((Filtered.route_exact ..).mp yes).2 k (((ok c hc).2 k).mp hk)⟩

private theorem raw_keep (ks : List Key) (k : Key) : keep ks (raw (n := 0) k) ↔ k ∉ ks :=
  ⟨fun h m => h k m rfl,fun h j m eq => h ((show k = j from congrArg Mark.key eq).symm ▸ m)⟩

/-- Even a row specialized later to a single request can distinguish
    two proposed subtractions. Thus the common subtraction is unique. -/
theorem compression_iff (ok : r.check = true) (ks : List Key) :
    (∀ (m : Nat) (input : Row m) x, r.output input x ↔ input x ∧ keep ks x) ↔
      ∀ k, k ∈ ks ↔ k ∈ r.common := by
  constructor
  · intro h k
    have eq := (h 0 (fun _ => True) (raw k)).symm.trans (r.shared ok _ _)
    simp only [true_and,raw_keep] at eq
    exact ⟨fun a => Decidable.byContradiction fun no => eq.mpr no a,
      fun a => Decidable.byContradiction fun no => eq.mp no a⟩
  · intro same m input x
    simp only [r.shared ok,keep,same]

end Report

/-- A total catch returning a constant abandons the continuation.
    An unmatched event escapes with its continuation still under the catch. -/
def stop (c : Use) (fallback : Nat) : Trace n Nat → Trace n Nat
  | .ret v => .ret v
  | .ask x a k => if x ∈ (c.removed.map key).map raw then .ret fallback
      else .ask x a (fun i => stop c fallback (k i))

private theorem pass_iff (c : Use) (x : Mark n) :
    c.passes x ↔ x ∉ (c.removed.map key).map raw := by
  constructor
  · intro pass mem
    obtain ⟨k,h,eq⟩ := List.mem_map.mp mem
    exact pass k h eq.symm
  · exact fun no k h eq => no (List.mem_map.mpr ⟨k,h,eq.symm⟩)

theorem stop_safe {input target : Row n} (c : Use) (v : Nat)
    (upper : ∀ x, input x → c.passes x → target x)
    (t : Trace n Nat) (valid : safe input t) : safe target (stop c v t) := by
  induction t with
  | ret => exact True.intro
  | ask x a k ih =>
    rw [stop]
    split
    · exact True.intro
    · rename_i miss
      exact ⟨upper x valid.1 ((pass_iff c x).mpr miss),fun i => ih i (valid.2 i)⟩

/-- All calls run in sequence. They may use distinct method bodies and
    return different answers even though the registered row is shared. -/
def batch (fallback : Use → Nat) (body : Use → Trace n Nat) :
    List Use → Trace n (List Nat)
  | [] => .ret []
  | c :: cs => (stop c (fallback c) (body c)).bind fun x =>
      (batch fallback body cs).bind fun xs => .ret (x :: xs)

private theorem observed (fallback : Use → Nat) (target : Row n)
    (x : Mark n) (cs : List Use)
    (visible : ∃ c ∈ cs, c.passes x)
    (safeAll : safe target (batch fallback (fun _ => .ask x 0 .ret) cs)) : target x := by
  induction cs with
  | nil => simp at visible
  | cons c cs ih =>
    rw [batch,stop] at safeAll
    split at safeAll
    · rename_i hit
      obtain ⟨i,mem,pass⟩ := visible
      rcases List.mem_cons.mp mem with rfl | tail
      · exact False.elim (((pass_iff _ _).mp pass) hit)
      · apply ih ⟨i,tail,pass⟩
        simp only [Trace.bind] at safeAll
        generalize batch fallback (fun _ => Trace.ask x 0 .ret) cs = t at *
        clear ih
        induction t with
        | ret => exact True.intro
        | ask _ _ _ later => exact ⟨safeAll.1,fun j => later j (safeAll.2 j)⟩
    · exact safeAll.1

/-- There is one solution covering every result mark iff every batch
    of computations bounded by the dictionary is safe. No branch choice
    hypothesis is needed. The same one-request witness works at every call. -/
theorem Report.execution (r : DictionaryRows.Report) (ok : r.check = true)
    (fallback : Use → Nat) (input target : Row n) :
    (∃ m, r.Models input m ∧ ∀ y, m r.result y → target (release y)) ↔
    ∀ body, (∀ c ∈ r.calls, safe input (body c)) → safe target (batch fallback body r.calls) := by
  rw [← r.principal ok]
  constructor
  · intro upper body valid
    suffices ∀ cs, (∀ c ∈ cs, c ∈ r.calls) → safe target (batch fallback body cs) from
      this _ (fun _ => id)
    intro cs
    induction cs with
    | nil => exact fun _ => True.intro
    | cons c cs ih =>
      intro incl
      have mem := incl c (.head _)
      rw [batch]
      apply StateRows.sequence (stop_safe c _ (fun x hx pass => upper x ⟨hx,c,mem,pass⟩) _ (valid c mem))
      intro _
      exact StateRows.sequence (ih (fun j h => incl _ (.tail _ h))) fun _ => True.intro
  · rintro all x ⟨hx,visible⟩
    exact observed fallback target x r.calls visible
      (all (fun _ => .ask x 0 .ret) fun _ _ => ⟨hx,fun _ => True.intro⟩)


namespace Report
open StateRows
variable (r : DictionaryRows.Report)

/-- Only tested parents need a permission bit. Every other key travels
    along ordinary inclusion edges. -/
def stage (c : Use) : StateRows.Report :=
  ⟨c.src,[],r.result,r.edges,[],r.graph.tests.map Key.parent,c.removed,[]⟩

theorem checked (ok : r.check = true) {c : Use} (mem : c ∈ r.calls) :
    (r.stage c).check = true := by
  have tests : (r.path c).cut = (r.stage c).graph.removed (r.stage c).mask c.src r.result := by
    change r.graph.tests.filter _ = r.graph.tests.filter _
    apply List.filter_congr
    intro k hk
    have yes : (r.stage c).mask.allows k = true :=
      decide_eq_true (List.mem_map.mpr ⟨k,hk,rfl⟩)
    rw [yes]
    rfl
  have h := List.all_eq_true.mp ok c mem
  rw [tests] at h
  simp only [StateRows.Report.check,stage,List.all_nil,Bool.true_and,Bool.and_true,
    StateRows.Report.localKeys,List.filter_nil,List.map_nil,List.isEmpty_nil,
    CollectorCheck.Report.agrees]
  exact h

variable {w : Nat} {V A B : Type}

def drive (p : Use → Program w V A B) (base : Nat) (cells : ScriptHandler.Cells V)
    (body : Use → Trace n A) : List Use → Trace n (List B)
  | [] => .ret []
  | c :: cs => ((p c).execute (r.stage c) base cells (body c)).bind fun x =>
      (drive p base cells body cs).bind fun xs => .ret (x :: xs)

/-- Bare shots may escape, installed shots may change state on every
    resumption. The program validity check accounts for both. -/
theorem drive_safe (ok : r.check = true) (p : Use → Program w V A B)
    (valid : ∀ c ∈ r.calls, (p c).Valid (r.stage c)) (base : Nat)
    (cells : ScriptHandler.Cells V) (input : Row n) (body : Use → Trace n A)
    (fits : ∀ c ∈ r.calls, safe input (body c)) :
    safe (r.output input) (r.drive p base cells body r.calls) := by
  suffices ∀ cs, (∀ c ∈ cs, c ∈ r.calls) →
      safe (r.output input) (r.drive p base cells body cs) from this _ (fun _ => id)
  intro cs
  induction cs with
  | nil => exact fun _ => True.intro
  | cons c cs ih =>
    intro incl
    have mem := incl c (.head _)
    have checked := r.checked ok mem
    have h := (p c).execution _ checked (valid c mem) input base cells _ (fits c mem)
    rw [StateRows.Report.exact _ checked] at h
    have first : safe (r.output input) ((p c).execute (r.stage c) base cells (body c)) := by
      apply h.mono _ (fun _ => id)
      rintro x (⟨hx,pass⟩ | ⟨_,bad,_⟩)
      · exact ⟨hx,c,mem,pass⟩
      · contradiction
    rw [drive]
    exact StateRows.sequence first fun _ =>
      StateRows.sequence (ih (fun _ e => incl _ (.tail _ e))) fun _ => True.intro

private def witness (c : Use) : Program 0 Nat Nat Nat where
  matchesOp k _ _ := decide (k ∈ c.removed.map key)
  value x _ := x
  arm _ _ _ := .done 0

private theorem witness_valid (c : Use) : (witness c).Valid (r.stage c) :=
  ⟨fun _ m _ _ => decide_eq_true m,fun _ _ _ _ => True.intro⟩

private theorem doubled (x : Mark n) (cs : List Use) (visible : ∃ c ∈ cs, c.passes x) :
    ∃ f : Nat → Nat → Trace n (List Nat),
      r.drive witness 0 (fun _ => 0) (fun _ => Source.Decl.twice x (fun _ => .ret)) cs =
        .ask x 0 (fun i => .ask x 0 (f i)) := by
  induction cs with
  | nil => simp at visible
  | cons c cs ih =>
    rw [drive,Program.execute]
    unfold Source.Decl.twice
    rw [Collect.moveMarks,ScriptHandlerState.execute]
    split
    · rename_i hit
      obtain ⟨rawEq,covered⟩ := Bool.and_eq_true_iff.mp hit
      obtain ⟨i,mem,pass⟩ := visible
      rcases List.mem_cons.mp mem with rfl | tail
      · exact False.elim (pass _ (of_decide_eq_true covered)
          ((admit_raw ..).mp (of_decide_eq_true rawEq)).1)
      obtain ⟨f,eq⟩ := ih ⟨i,tail,pass⟩
      unfold Source.Decl.twice at eq
      rw [eq]
      exact ⟨_,rfl⟩
    · rename_i miss
      simp only [Collect.moveMarks,ScriptHandlerState.execute,ite_eq_right miss,release_admit,
        Trace.bind]
      exact ⟨_,rfl⟩

/-- Exact for all valid programs taken together. A specific program
    can of course be quieter. Arms in this fragment create no fresh sends. -/
theorem handlers (ok : r.check = true) (input target : Row n) :
    (∃ m, r.Models input m ∧ ∀ y, m r.result y → target (release y)) ↔
    ∀ (w : Nat) (p : Use → Program w Nat Nat Nat),
      (∀ c ∈ r.calls, (p c).Valid (r.stage c)) →
      ∀ base cells body, (∀ c ∈ r.calls, safe input (body c)) →
        safe target (r.drive p base cells body r.calls) := by
  rw [← r.principal ok]
  constructor
  · intro upper w p valid base cells body fits
    exact (r.drive_safe ok p valid base cells input body fits).mono upper (fun _ => id)
  · rintro all x ⟨hx,visible⟩
    have h := all 0 witness (fun c _ => r.witness_valid c) 0 (fun _ => 0)
      (fun _ => Source.Decl.twice x (fun _ => .ret)) (fun _ _ => ⟨hx,fun _ => ⟨hx,fun _ => True.intro⟩⟩)
    obtain ⟨_,eq⟩ := r.doubled x r.calls visible
    rw [eq] at h
    exact h.1

/-- One fixed outer source handler consumes the sequence. It can send
    new requests, resume directly, or reinstall itself on any shot.
    The intermediate row is the least projection of the dictionary graph. -/
theorem handled (ok : r.check = true) (d : StateRows.Source.Decl) (g : StateRows.Report)
    (graph : g.check = true) (arms : d.precise g = true)
    (input target : Row n) (s : Nat) (finish : List Nat → Nat) :
    Sub (d.live g (r.output input)) target ↔
    ∀ (w : Nat) (p : Use → Program w Nat Nat Nat),
      (∀ c ∈ r.calls, (p c).Valid (r.stage c)) →
      ∀ base cells body, (∀ c ∈ r.calls, safe input (body c)) →
        safe target (d.interpret g s
          ((r.drive p base cells body r.calls).bind fun xs => .ret (finish xs))) := by
  constructor
  · intro upper w p valid base cells body fits
    apply (d.least g graph arms _ _ s).mp upper
    exact StateRows.sequence (r.drive_safe ok p valid base cells input body fits)
      fun _ => True.intro
  · intro all
    refine d.necessary g arms (r.output input) target s ?_
    rintro x ⟨hx,visible⟩
    have h := all 0 witness (fun c _ => r.witness_valid c) 0 (fun _ => 0)
      (fun _ => Source.Decl.twice x (fun _ => .ret)) (fun _ _ => ⟨hx,fun _ => ⟨hx,fun _ => True.intro⟩⟩)
    obtain ⟨_,eq⟩ := r.doubled x r.calls visible
    rw [eq] at h
    exact ⟨_,h⟩

/-- One intermediate solution suffices for all the calls and all
    resumptions of the fixed outer arm. -/
theorem joint (ok : r.check = true) (d : StateRows.Source.Decl) (g : StateRows.Report)
    (graph : g.check = true) (arms : d.precise g = true)
    (input target : Row n) (s : Nat) (finish : List Nat → Nat) :
    (∃ m, r.Models input m ∧
      Sub (d.live g (fun x => ∃ y, m r.result y ∧ release y = x)) target) ↔
    ∀ (w : Nat) (p : Use → Program w Nat Nat Nat),
      (∀ c ∈ r.calls, (p c).Valid (r.stage c)) →
      ∀ base cells body, (∀ c ∈ r.calls, safe input (body c)) →
        safe target (d.interpret g s
          ((r.drive p base cells body r.calls).bind fun xs => .ret (finish xs))) := by
  rw [← r.handled ok d g graph arms input target s finish]
  constructor
  · rintro ⟨m,adm,cover⟩ x h
    refine cover x (d.mono g (input := r.output input) ?_ x h)
    intro y hy
    obtain ⟨z,hit,rfl⟩ := (r.projection ok input y).mp hy
    exact ⟨z,r.graph.minimal _ _ adm _ _ hit,rfl⟩
  · intro upper
    exact ⟨_,r.graph.admissible _ _,fun x h =>
      upper x (d.mono g (fun y => (r.projection ok input y).mpr) x h)⟩

end Report

end Fresh.Effect.ScriptRows.DictionaryRows
