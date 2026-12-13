import Fresh.UnionPrecision

/-! Select precisions and infer in dependency order. The final bank
    directly generates the image. No repeated inference pass is needed. -/
namespace Fresh.Interval.UnionFlow.Precision

def update (d : Defs) (ids : List Nat) (s : Assignment) : Defs := fun i =>
  if i ∈ ids then ⟨(d i).param,rewrite s (d i).body⟩ else d i

@[simp] theorem updated_size (d ids s i) :
    ((update d ids s i).body).nodes = (d i).body.nodes := by
  unfold update
  split <;> simp

@[simp] theorem updated_targets (d ids s i) :
    ((update d ids s i).body).targets = (d i).body.targets := by
  unfold update
  split <;> simp

/-- At each group a solution must be least among all assignments
    satisfying the precision inequalities for the current imports. -/
def Selected (d : Defs) (prev : Bank) : Groups → Defs → Bank → Prop
  | [], out, b => out = d ∧ b = prev
  | ids :: rest, out, b => ∃ s next, Least (graph d ids prev) s ∧
      inferGroup (update d ids s) prev ids = some next ∧
      Selected (update d ids s) next rest out b

abbrev Result := Option (Defs × Bank) × Nat

def process (d : Defs) (prev : Bank) : Groups → Result
  | [] => (some (d,prev),0)
  | ids :: rest =>
    let t := scan (graph d ids prev)
    let e := update d ids (get t)
    let (next,n) := checkGroup e prev ids
    let later := match next with
      | none => (none,0)
      | some b => process e b rest
    (later.1,pops t.sets + n + later.2)

def limit (d : Defs) (gs : Groups) :=
  (gs.map fun ids => 28 * volume d ids + allowance d ids).sum

theorem exact_selection (d prev gs out b) :
    (process d prev gs).1 = some (out,b) ↔ Selected d prev gs out b := by
  induction gs generalizing d prev with
  | nil => simp [process,Selected,eq_comm]
  | cons ids rest ih =>
    let g := graph d ids prev
    let e := update d ids (solve g)
    have next : (process d prev (ids::rest)).1 =
        (inferGroup e prev ids).bind fun u => (process e u rest).1 := by
      dsimp only [e,g,solve,process,inferGroup]
      split <;> rename_i h <;> rw [h] <;> rfl
    rw [next,Option.bind_eq_some_iff,Selected]
    constructor
    · rintro ⟨u,h,h'⟩
      exact ⟨_,u,least g,h,(ih e u).mp h'⟩
    · rintro ⟨s,u,ls,h,h'⟩
      cases unique (least g) ls
      exact ⟨u,h,(ih e u).mpr h'⟩

theorem bounded (d prev gs) : (process d prev gs).2 ≤ limit d gs := by
  induction gs generalizing d prev with
  | nil => exact Nat.le_refl _
  | cons ids rest ih =>
    let e := update d ids (solve (graph d ids prev))
    have here : (checkGroup e prev ids).2 ≤ allowance d ids := by
      have h : (checkGroup e prev ids).2 ≤ allowance e ids := per_group ..
      simpa only [allowance,volume,e,updated_size] using h
    have later (u) : (process e u rest).2 ≤ limit d rest := by
      simpa only [limit,allowance,volume,e,updated_size] using ih e u
    rw [show limit d (ids::rest) =
      28 * volume d ids + allowance d ids + limit d rest from List.sum_cons]
    rw [process]
    apply Nat.add_le_add (Nat.add_le_add (work ..) here)
    change (match (checkGroup e prev ids).1 with
      | none => (none,0)
      | some b => process e b rest).2 ≤ limit d rest
    split
    · exact Nat.zero_le _
    · exact later _

def Once (gs : Groups) := ∀ i, (gs.filter fun xs => decide (i ∈ xs)).length ≤ 1

theorem once (m : Module) (ok : m.Closed) : Once m.groups := by
  intro i
  by_cases mem : i ∈ m.names
  · exact Nat.le_of_eq (m.once ok mem)
  · have h := (Scc.Program.scheduled ((Scc.Program.closed_exact _).mp (m.closed.mpr ok))).1
    have nil : (m.groups.filter fun xs => decide (i ∈ xs)) = [] := by
      cases eq : (m.groups.filter fun xs => decide (i ∈ xs)) with
      | nil => rfl
      | cons xs rest =>
        exfalso
        have hit : xs ∈ m.groups.filter (fun ys => decide (i ∈ ys)) := eq.symm ▸ List.Mem.head _
        obtain ⟨a,b⟩ := List.mem_filter.mp hit
        rw [m.groups_eq,List.mem_reverse,ids,List.mem_map] at a
        obtain ⟨f,e,rfl⟩ := a
        exact mem (h.whole e (of_decide_eq_true b)).2
    rw [nil]
    decide

theorem Once.tail {ids rest} (h : Once (ids::rest)) : Once rest := by
  intro i
  have := h i
  simp only [List.filter_cons] at this
  split at this <;> simp_all only [List.length_cons] <;> omega

theorem Once.fresh {ids rest} (h : Once (ids::rest)) {i} (m : i ∈ ids) :
    ∀ xs ∈ rest, i ∉ xs := by
  intro xs mem present
  have bound := h i
  simp only [List.filter_cons,m,decide_true,↓reduceIte,List.length_cons] at bound
  have hit : xs ∈ rest.filter (fun ys => decide (i ∈ ys)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true present⟩
  have := List.length_pos_of_mem hit
  omega

theorem Selected.frame {d prev gs out b} (h : Selected d prev gs out b) (i) :
    (out i).body.targets = (d i).body.targets ∧ (out i).body.nodes = (d i).body.nodes ∧
    ((∀ xs ∈ gs, i ∉ xs) → out i = d i) := by
  induction gs generalizing d prev with
  | nil => rw [Selected] at h; rw [h.1]; simp
  | cons ids rest ih =>
    obtain ⟨s,u,_,_,tail⟩ := h
    obtain ⟨eq,sz,keep⟩ := ih tail
    refine ⟨eq.trans (updated_targets ..),sz.trans (updated_size ..),fun absent => ?_⟩
    rw [keep (fun xs m => absent xs (List.mem_cons_of_mem _ m))]
    simp only [update,absent ids (.head _),↓reduceIte]

theorem agrees {d e : Defs} {ids : List Nat} (h : ∀ i ∈ ids, d i = e i) (prev) :
    inferGroup d prev ids = inferGroup e prev ids := by
  have t : resolve d ids prev = resolve e ids prev := by
    funext i
    unfold resolve
    split
    · rename_i m; rw [h i m]
    · rfl
  have same (xs : List Nat) (mem : ∀ i ∈ xs, i ∈ ids) (u) :
      collect d u xs = collect e u xs := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      rw [collect,collect,h i (mem _ (.head _)),ih (fun _ m => mem _ (.tail _ m))]
  have graphEq : system d ids prev = system e ids prev := by
    rw [system,system,t,same ids (fun _ => id)]
  have args : ids.map (fun i => (d i).param) = ids.map (fun i => (e i).param) :=
    List.map_congr_left fun i m => congrArg Def.param (h i m)
  simp only [inferGroup,checkGroup,graphEq,args]
  split
  · congr 1
    funext i
    split
    · rename_i m; rw [h i m]
    · rfl
  · rfl

theorem Selected.reuse {d prev gs out b} (h : Selected d prev gs out b) (ok : Once gs) :
    infer out prev gs = some b := by
  induction gs generalizing d prev with
  | nil => exact congrArg some h.2.symm
  | cons ids rest ih =>
    obtain ⟨s,u,_,step,tail⟩ := h
    have agree : ∀ i ∈ ids, out i = update d ids s i :=
      fun i m => (tail.frame i).2.2 (ok.fresh m)
    rw [infer,agrees agree,step]
    exact ih tail ok.tail

open Specialize (Image key load)

def compile (m : Module) : Option Image × Nat :=
  if m.deps.closed then
    let (result,n) := process m.defs empty m.groups
    (result.map (fun p => Specialize.build ⟨m.names,p.1⟩ p.2),n)
  else (none,0)

def Accepts (m : Module) (d : Defs) :=
  m.Closed ∧ ∃ b, Selected m.defs empty m.groups d b

theorem deterministic {m d e} (a : Accepts m d) (b : Accepts m e) : d = e := by
  obtain ⟨_,u,lu⟩ := a
  obtain ⟨_,v,lv⟩ := b
  exact (Prod.mk.inj (Option.some.inj (((exact_selection ..).mpr lu).symm.trans
    ((exact_selection ..).mpr lv)))).1

theorem compiled {m d} (h : Accepts m d) :
    (compile m).1 = Specialize.compile ⟨m.names,d⟩ := by
  obtain ⟨ok,b,sel⟩ := h
  have de : (Module.mk m.names d).deps = m.deps := by
    simp only [Module.deps,fun i => (sel.frame i).1]
  have gs : (Module.mk m.names d).groups = m.groups := by rw [Module.groups,de]; rfl
  have chosen := (exact_selection ..).mpr sel
  simp only [compile,Specialize.compile,Specialize.analyze,de,gs,m.closed.mpr ok,↓reduceIte,
    chosen,sel.reuse (once m ok)]
  rfl

theorem emitted (m : Module) (file) : (compile m).1 = some file ↔
    ∃ d, Accepts m d ∧ Specialize.compile ⟨m.names,d⟩ = some file := by
  constructor
  · intro ok
    have h := ok
    unfold compile at h
    split at h
    next closed =>
      obtain ⟨⟨d,b⟩,sel,_⟩ := Option.map_eq_some_iff.mp h
      have accepted : Accepts m d := ⟨m.closed.mp closed,b,(exact_selection ..).mp sel⟩
      exact ⟨d,accepted,(compiled accepted).symm.trans ok⟩
    next => contradiction
  · rintro ⟨d,h,ok⟩
    exact (compiled h).trans ok

def Supports (m : Module) (i a r) :=
  ∃ d, Accepts m d ∧ (Module.mk m.names d).Supports i a r

structure Verified (m : Module) (out : Option Image × Nat) : Prop where
  bounded : out.2 ≤ limit m.defs m.groups
  selection : (∃ file, out.1 = some file) ↔ ∃ d, Accepts m d
  unique : ∀ d e, Accepts m d → Accepts m e → d = e
  complete : ∀ i a r, Supports m i a r ↔ ∃ file e, out.1 = some file ∧
    (load file).read (key i a) = some e ∧ ∀ k ∈ e.returns, r k
  size : ∀ file, out.1 = some file → (file.map Prod.fst).Nodup ∧
    file.length ≤ atoms.length * m.names.length ∧
    Specialize.count file ≤ (atoms.length * 3) * volume m.defs m.names + atoms.length * m.names.length
  execution : ∀ d, Accepts m d → ∀ file, out.1 = some file →
    ∀ i a e, (load file).read (key i a) = some e →
    ∀ n (v : Value), v.kind = a →
      Specialize.drive (load file) n (key i a) v = run d n i v ∧
      (Specialize.drive (load file) n (key i a) v).Safe (fun k => k ∈ e.returns)

theorem end_to_end (m : Module) : Verified m (compile m) where
  bounded := by
    unfold compile
    split
    · exact bounded ..
    · exact Nat.zero_le _
  selection := by
    constructor
    · rintro ⟨file,h⟩
      obtain ⟨d,s,_⟩ := (emitted ..).mp h
      exact ⟨d,s⟩
    · rintro ⟨d,ok,b,h⟩
      simp only [compile,m.closed.mpr ok,↓reduceIte,(exact_selection ..).mpr h,Option.map_some]
      exact ⟨_,rfl⟩
  unique := fun _ _ => deterministic
  complete := by
    intro i a r
    constructor
    · rintro ⟨d,h,s⟩
      obtain ⟨file,e,ok,hit⟩ := (Specialize.complete ..).mpr ⟨r,s⟩
      exact ⟨file,e,(compiled h).trans ok,hit,(Specialize.principal ok hit r).mp s⟩
    · rintro ⟨file,e,ok,hit,le⟩
      obtain ⟨d,h,built⟩ := (emitted ..).mp ok
      exact ⟨d,h,(Specialize.principal built hit r).mpr le⟩
  size := by
    intro file ok
    obtain ⟨d,⟨_,b,sel⟩,built⟩ := (emitted ..).mp ok
    simpa only [volume,fun i => (sel.frame i).2.1] using Specialize.finite built
  execution := fun _ h _ ok _ _ _ hit => Specialize.compiled ((compiled h).symm.trans ok) hit

end Fresh.Interval.UnionFlow.Precision
