import Fresh.UnionCapturedList

/-! At a call to a reader, the source sees a list of already computed
    values. The packed interpreter accesses at most one cell. -/
namespace Fresh.Interval.UnionFlow.Captured
open Specialize Capture
open Fresh.Mono (Index)

def cell (h : Cells) (j : Nat) := h.read (addr j)

def reference (h : Cells) (r : ListSpan) (v : Value) :=
  match r.slots.mapM (cell h) with
  | some xs => ListSpan.reference xs v
  | none => Outcome.stuck

def direct (h : Cells) (r : ListSpan) : Value → Outcome
  | .num i => match r.get id i with
    | some j => ((cell h j).map Outcome.ok).getD .stuck
    | none => .abort (r.message i)
  | _ => .stuck

def count (h : Cells) (r : ListSpan) (i : Int) :=
  match r.get id i with
  | some j => h.readCost (addr j)
  | none => 0

theorem read_bound (h r i) :
    count h r i ≤ Index.height (addr (r.start + i.toNat)) := by
  cases i with
  | negSucc => exact Nat.zero_le _
  | ofNat i =>
    unfold count
    rw [ListSpan.get]
    by_cases hit : i < r.count
    · rw [ite_eq_left hit]; exact Index.readCost_le ..
    · rw [ite_eq_right hit]; exact Nat.zero_le _

def Filled (h : Cells) (r : ListSpan) (t : Ty Base) :=
  ∀ j ∈ r.slots, ∃ x, cell h j = some x ∧ t x.kind

variable {h : Cells} {r : ListSpan} {t : Ty Base}
private def values (h : Cells) (i : Nat) := (cell h i).getD (.bit false)

theorem element (filled : Filled h r t) (j) (mem : j ∈ r.slots) :
    cell h j = some (values h j) ∧ t (values h j).kind := by
  obtain ⟨x,eq,ok⟩ := filled j mem
  simpa [values,eq] using ok

theorem list_read (filled : Filled h r t) (v : Value) (int : atom .int v.kind) :
    Match (reference h r v) (direct h r v) t := by
  have full (xs : List Nat) (incl : xs ⊆ r.slots) :
      xs.mapM (cell h) = some (xs.map (values h)) := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      obtain ⟨mem,tail⟩ := List.cons_subset.mp incl
      simp [List.mapM_cons,(element filled _ mem).1,ih tail]
  rw [reference,full _ (List.Subset.refl _)]
  simp only [← ListSpan.read_equiv]
  refine ⟨?_,ListSpan.safe (fun j m => (element filled j m).2) int⟩
  cases v with
  | num i =>
    rw [direct,ListSpan.read]
    have eq : r.get (values h) i = (r.get id i).map (values h) := by
      cases i with
      | negSucc => rfl
      | ofNat j => simp [ListSpan.get]
    rw [eq]
    cases hit : r.get id i with
    | none => rfl
    | some j =>
      obtain ⟨k,mem,rfl⟩ := ListSpan.obtains hit
      simp [(element filled k mem).1]
  | _ => contradiction
def via (p : Layout) (h : Cells) (f : Runner) : Runner := fun i v =>
  match p.lookup i with
  | some span => reference h span v
  | none => fetch p.jobs h f i v

def select (p : Layout) (h : Cells) (f : Runner) : Runner := fun pc v =>
  match p.lookup (pc / 4) with
  | some span => direct h span v
  | none => intercept h f pc v

def original (p : Layout) (d : Defs) (h : Cells) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v => eval (via p h (original p d h n)) (fun _ => v) (d i).body

def machine (p : Layout) (table : Specialize.Table) (h : Cells) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun pc v =>
    match table.read pc with
    | none => .stuck
    | some e => exec (Specialize.invoke (select p h (machine p table h n))) (fun _ => v) e.code []

variable {p : Layout} {d : Defs} {b : Bank} {pending : List Nat} {i : Nat}

theorem owner (i a) : key i a / 4 = i := by cases a <;> simp only [key,Specialize.tag] <;> omega

theorem ready_child {m : Module} (closed : m.Closed)
    (decl : i ∈ m.names) (ready : Ready m i pending) {j}
    (mem : j ∈ (m.defs i).body.targets) :
    j ∈ m.names ∧ j ∉ pending ∧ Ready m j pending := by
  have dj := closed i decl j mem
  exact ⟨dj,fun h => ready j mem j h .refl,fun a arg k later path =>
    ready j mem k later ((Components.Path.next .refl (Capture.edge dj arg)).trans path)⟩

theorem list_route (wf : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (sol : (p.expand d).Solution (read b)) (valid : Capture.Valid b h)
    (stored : Stored p.jobs pending h)
    (decl : i ∈ (p.expand d).names) (ready : Ready (p.expand d) i pending)
    (found : p.lookup i = some r) (f g) :
    Route b (via p h f) (select p h g) i := by
  intro q hit v out arg
  have offered : read b i (atom v.kind) (den out) :=
    ⟨q,hit,(entry_exact ..).mp ⟨out,arg,fun _ => id⟩⟩
  obtain ⟨int,calls⟩ := (reader_exact wf order found decl sol ..).mp offered
  obtain ⟨subset,eq⟩ := mapped (d := d) wf found
  simp only [Ready,Calls.targets] at ready
  rw [eq,targets] at ready
  simp only [via,select,owner,found]
  apply list_read _ v (int _ rfl)
  intro j mem
  obtain ⟨value,ok⟩ := stored j (subset mem) (fun later => ready j mem j later .refl)
  obtain ⟨scheme,entry,call⟩ := calls j mem
  obtain ⟨ty,ok',limit⟩ := (entry_exact ..).mpr call
  exact ⟨value,ok,limit _ (valid j scheme entry _ ty ok' value ok)⟩

theorem transfer {f g} (valid : Capture.Valid b h) (stored : Stored p.jobs pending h)
    (past : i ∉ pending) (miss : p.lookup i = none) (calls : Route b f g i) :
    Route b (via p h f) (select p h g) i := by
  intro q hit v out arg
  simp only [via,select,owner,miss,Capture.fetch,intercept]
  cases eq : h.read (key i v.kind) with
  | some x => exact ⟨rfl,valid _ _ hit _ _ arg _ eq⟩
  | none =>
    have absent : ¬ (i ∈ p.jobs ∧ v.kind = .bool) := by
      rintro ⟨mem,k⟩
      obtain ⟨value,hx⟩ := stored i mem past
      rw [k] at eq
      exact absurd (eq.symm.trans hx) (by simp)
    simp only [ite_eq_right absent]
    exact calls q hit v out arg

theorem route (wf : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (ok : analyze (p.expand d) = some b)
    (valid : Capture.Valid b h) (stored : Stored p.jobs pending h)
    (decl : i ∈ (p.expand d).names) (ready : Ready (p.expand d) i pending)
    (miss : p.lookup i = none) (n) :
    Route b (original p d h n) (machine p (load (build (p.physical d) b)) h n) i := by
  induction n generalizing i with
  | zero => intro _ _ _ _ _; exact ⟨rfl,trivial⟩
  | succ n ih =>
    let f := via p h (original p d h n)
    let g := select p h (machine p (load (build (p.physical d) b)) h n)
    have deps : ∀ j ∈ ((p.expand d).defs i).body.targets, Route b f g j := by
      intro j mem
      obtain ⟨dj,past,next⟩ := ready_child (import_ok ok).1 decl ready mem
      cases found : p.lookup j with
      | some r => exact list_route wf order (import_ok ok).2.2 valid stored dj next found _ _
      | none => exact transfer valid stored past found (ih dj next found)
    intro q hit v out arg
    have step := route_step ok deps q hit v out arg
    have mem : i ∈ (p.physical d).names := List.mem_range.mpr (ordinary decl miss)
    have eq : (p.expand d).defs i = d i := by simp [Layout.expand,miss]
    have same : (load (build (p.expand d) b)).read (key i v.kind) =
        (load (build (p.physical d) b)).read (key i v.kind) := by
      simp only [Specialize.lookup_entry,decl,mem,↓reduceIte,Specialize.instanceOf,eq]
      rfl
    dsimp only at step
    rw [same,eq] at step
    exact step

def sourceStep (p : Layout) (d : Defs) (n : Nat) : Step :=
  fun h i => original p d h n i (.bit false)

def packedStep (p : Layout) (table : Specialize.Table) (n : Nat) : Step :=
  fun h i => machine p table h n (addr i) (.bit false)

theorem startup (wf : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (ok : analyze (p.expand d) = some b) (n)
    (valid : Capture.Valid b h) (stored : Stored p.jobs pending h)
    (subset : pending ⊆ p.jobs) (later : Capture.Ordered (p.expand d) pending)
    (has : Present (load (build (p.expand d) b)) pending) {entry}
    (main : (load (build (p.expand d) b)).read (addr 0) = some entry) :
    Match (startUp (sourceStep p d n) 0 h pending)
      (startUp (packedStep p (load (build (p.physical d) b)) n) 0 h pending)
      (fun k => k ∈ entry.returns) := by
  induction pending generalizing h with
  | nil =>
    obtain ⟨q,out,hit,input,ret⟩ := access main
    have ready : Ready (p.expand d) 0 [] := by simp [Ready]
    have zero : 0 < p.limit := Nat.lt_of_lt_of_le wf.1 (Nat.le_add_right ..)
    have good := route wf order ok valid stored (declared ok hit) ready (before zero) n
      q hit (.bit false) out input
    rw [ret]
    exact good.sub (fun k hk => List.mem_filter.mpr ⟨all k,hk⟩)
  | cons i is ih =>
    obtain ⟨_,ready,rest⟩ := later
    obtain ⟨e,found⟩ := has i (.head _)
    obtain ⟨q,out,hit,input,_⟩ := access found
    obtain ⟨first,tail⟩ := List.cons_subset.mp subset
    have miss := before ((p.job _).mp first).2
    rw [startUp,startUp]
    apply (route wf order ok valid stored (declared ok hit) ready miss n
      q hit (.bit false) out input).step
    intro v hv
    exact ih (valid.write hit input hv) (stored.write v) tail rest (fun j hj => has j (.tail i hj))

end Fresh.Interval.UnionFlow.Captured
