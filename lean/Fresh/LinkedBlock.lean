import Fresh.LinkedStep
import Fresh.LinkedSolver

/-!
Reconstruct concrete external types for the existing single-component
solver. One choice per imported ID suffices for a given specialization
of the root, even though the source rule allows fresh choices per site.
-/
namespace Fresh.BodySource.Program
open Components Deferred Fresh.Union RecBlock

def imported (r : Report) (root : Nat) (x : Input) (j : Nat) :=
  (form r j).specialize (specialize r root x j).out

def link (p : Program) (r : Report) (root : Nat) (x : Input) : Block :=
  ⟨p.registry,p.group,tabulate (targets r root) fun j => .ground (imported r root x j).ty⟩

private def chosen (r : Report) (root : Nat) (x : Input) (σ : Assumptions) (j : Nat) :=
  if same r.graph root j then σ j else imported r root x j

private theorem imported_le (r root x j) :
    Below (imported r root x j).ty (specialize r root x j).ty := by
  unfold imported specialize model
  cases form r j
  · exact .refl _
  · exact (arrow_order _ _ _ _).mpr ⟨Small.sub_any _,.refl _⟩

private theorem apply_signature (s : Signature) (a t) :
    Applies (some s.ty) a t ↔ Below a s.arg.ty ∧ Below s.out.ty t := by
  simp only [Applies,Option.some.injEq,exists_eq_left',Signature.ty]
  constructor
  · intro ok
    refine ⟨(input_exact _ _).mp ?_,?_⟩
    · have h := ok .any (any_ok _)
      simpa [accepts,any_ok] using h
    · intro d hd
      exact (Bool.and_eq_true_iff.mp (by simpa only [accepts] using ok d hd :
        (accepts a s.arg.test && accepts s.out.ty d) = true)).2
  · rintro ⟨arg,out⟩ d hd
    simp [accepts,(input_exact _ _).mpr arg,out d hd]

variable {p : Program} {r : Report} {root i j : Nat} {x : Input} {σ : Assumptions}
  {ρ : Assignment} {lookup : Lookup} {b : Body}

private theorem fixed {γ : Assumptions} {arg t}
    (eq : ∀ j, Ref p.registry p.group b j → lookup j = some (γ j).ty) :
    Yields p.registry p.group lookup arg b t ↔
      p.BodyOK (fun j s => s = γ j) arg b t := by
  induction b with
  | value => rfl
  | call j =>
    simp only [Yields,BodyOK,Use,eq j rfl,apply_signature,exists_eq_left]
  | select j k =>
    simp only [Yields,BodyOK,Use,exists_eq_left]
    apply exists_congr
    intro o
    apply exists_congr
    intro m
    apply exists_congr
    intro u
    exact and_congr_right fun pick => by
      rw [eq j (.inl rfl),eq m (.inr ⟨o,pick⟩),apply_signature,apply_signature]
  | branch a b ia ib =>
    exact and_congr (ia (fun j h => eq j (.inl h))) (ib (fun j h => eq j (.inr h)))

private theorem scope_exists (h : p.resolve = some r) (root x ρ σ) :
    ∃ lookup, (p.link r root x).Scope root ρ σ lookup := by
  let block := p.link r root x
  refine ⟨fun j => if p.block.declared j && same r.graph root j then some (σ j).ty
    else (block.imports.lookup j).map (Symbolic.eval ρ),?_⟩
  intro j
  have eq : (p.block.declared j && same r.graph root j) = true ↔ p.block.Inside root j := by
    rw [Bool.and_eq_true,Block.declared_exact]
    exact ⟨fun ⟨d,c⟩ => (same_inside h d).mp c,fun hj => ⟨hj.1,(same_inside h hj.1).mpr hj⟩⟩
  exact ⟨fun inside => ite_eq_left (eq.mpr inside),
    fun outside => ite_eq_right (mt eq.mp outside)⟩

private theorem at_ref (h : p.resolve = some r)
    (scope : (p.link r root x).Scope root ρ σ lookup)
    (mem : (i,b) ∈ p.group) (inside : p.block.Inside root i)
    (ref : Ref p.registry p.group b j) :
    lookup j = some (chosen r root x σ j).ty := by
  have dec := ((p.resolve_exact _).mp h).2.2 i b mem j ref
  unfold chosen
  split
  · rename_i eq
    exact (scope j).1 ((same_inside h dec).mp eq)
  · rename_i no
    have outside := mt (same_inside h dec).mpr no
    have target := (targets_exact h _ _).mpr ⟨outside,i,b,mem,inside,ref⟩
    rw [(scope j).2 outside]
    have found : (p.link r root x).imports.lookup j = some (.ground (imported r root x j).ty) :=
      (tabulate_exact _ _ _ _).mpr ⟨target,rfl⟩
    rw [found]
    rfl

theorem link_types (h : p.resolve = some r) (root x ρ σ) :
    (p.link r root x).Types root ρ σ ↔
      ∀ i b, (i,b) ∈ p.group → p.block.Inside root i →
        p.BodyOK (fun j s => s = chosen r root x σ j) (σ i).arg b (σ i).out.ty := by
  constructor
  · rintro ⟨l,scope,ok⟩ i b mem inside
    exact (fixed (p := p) (fun _ => at_ref h scope mem inside)).mp (ok i b mem inside)
  · intro ok
    obtain ⟨l,scope⟩ := scope_exists h root x ρ σ
    exact ⟨l,scope,fun i b mem inside =>
      (fixed (p := p) (fun _ => at_ref h scope mem inside)).mpr (ok i b mem inside)⟩

theorem link_witness (h : p.resolve = some r) (root x ρ) :
    (p.link r root x).Types root ρ (specialize r root x) := by
  apply (link_types h _ _ _ _).mpr
  intro i b mem _
  apply (specialize_global h root x i b mem).map
  rintro j _ s rfl
  refine ⟨_,rfl,?_⟩
  unfold chosen
  split
  · exact .refl _
  · exact imported_le _ _ _ _

theorem link_sound (h : p.resolve = some r) (dec : p.block.Declared root)
    (ok : (p.link r root x).Types root ρ σ) : p.Instance root (σ root) := by
  refine (component_exact h _ _).mpr ⟨dec,σ,rfl,?_⟩
  intro i b mem inside
  apply ((link_types h _ _ _ _).mp ok i b mem inside).map
  rintro j ref s rfl
  have target := ((p.resolve_exact _).mp h).2.2 i b mem j ref
  refine ⟨_,?_,.refl _⟩
  unfold chosen
  split
  · rename_i eq
    exact .inl ⟨(same_inside h target).mp eq,rfl⟩
  · rename_i no
    have out := mt (same_inside h target).mpr no
    have ext := (targets_exact h _ _).mpr ⟨out,i,b,mem,inside,ref⟩
    exact .inr ⟨out,(imports_exact h dec _ _).mpr ⟨ext,
      (p.binds_exact _ _ _).mpr ⟨target,_,rfl⟩⟩⟩

/-- Replay one request through the original structural SCC solver.
    The import selection is total after resolution. Acceptance is left
    to Block.answer, independently of Exports.instantiate. -/
def viaBlock (p : Program) (q : Request) : Option (List Ty) := do
  let r ← p.resolve
  let x := (form r q.1).parameter q.2
  (p.link r q.1 x).answer q.1 (fun _ => .any) [q]

private theorem link_direct (h : p.resolve = some r) (dec : p.block.Declared root)
    (ρ : Assignment) {t : Ty} (sub : Below ((form r root).specialize x).ty t) :
    (p.link r root x).Direct root ρ [(root,t)] := by
  have ok := link_witness h root x ρ
  refine ⟨⟨_,ok⟩,?_⟩
  rw [List.forall_mem_singleton]
  exact ⟨⟨dec,.refl,.refl⟩,_,ok,by simpa only [specialize_self]⟩

/-- Even for arbitrary Ty goals, the old solver's schemes with generated
    imports cover exactly the source offers at the requested member. -/
theorem link_principal (h : p.resolve = some r) (root ρ t) :
    (∃ x scheme, (p.link r root x).inferScc root ρ = some scheme ∧
      scheme.Admits ρ [(root,t)]) ↔ p.Offers root t := by
  simp only [Block.principal]
  constructor
  · rintro ⟨x,_,dec,_,uses⟩
    obtain ⟨_,σ,ok,le⟩ := uses (root,t) (by simp)
    exact ⟨_,link_sound h dec ok,le⟩
  · intro offer
    obtain ⟨dec,x,le⟩ := (offers_exact h _ _).mp offer
    exact ⟨x,((p.resolve_exact _).mp h).2.1,dec,link_direct h dec ρ le⟩

theorem via_block_exact (p : Program) (q : Request) :
    (∃ ts, p.viaBlock q = some ts) ↔ p.Direct [goal q] := by
  constructor
  · rintro ⟨ts,run⟩
    obtain ⟨r,h,ok⟩ := Option.bind_eq_some_iff.mp run
    let x := (form r q.1).parameter q.2
    have d := (p.closed_exact).mp ((p.resolve_exact _).mp h).2
    obtain ⟨_,dec,_,uses⟩ := ((p.link r q.1 x).answer_exact q.1 (fun _ => .any) [q]).mp ⟨ts,ok⟩
    obtain ⟨_,σ,check,sub⟩ := uses (goal q) (by simp)
    refine ⟨d.1,d.2.1,?_⟩
    rw [List.forall_mem_singleton]
    exact ⟨_,link_sound h dec check,sub⟩
  · intro d
    obtain ⟨r,h⟩ := d.closed.resolved
    obtain ⟨dec,x,le⟩ := (offers_exact h q.1 q.2.ty).mp (d.2.2 (goal q) (by simp))
    rw [viaBlock,h]
    exact ((p.link r q.1 ((form r q.1).parameter q.2)).answer_exact
      q.1 (fun _ => .any) [q]).mpr ⟨d.1,dec,link_direct h dec _ (Form.parameter_complete le)⟩

theorem via_block_agrees (p : Program) (q : Request) :
    (p.viaBlock q).isSome = (p.answer [q]).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isSome_iff_exists,Option.isSome_iff_exists,via_block_exact,answer_exact]
  rfl

end Fresh.BodySource.Program
