import Fresh.IntervalQualifiedBuild

/-!
Validation quantifies over a common ambient assignment even for
unused declarations. Evidence is supplied only at a demand, and can
differ between two demands on the same exported function.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (Term eval)
open LetPoly (Formula)

structure Request where
  name : Nat
  ty : Term
  catalog : Catalog

structure Output where
  selection : Selection
  variance : Center.Declarations
  required : Formula
  get : Library

def publish (g : Group) (s : Selection) : Output :=
  let p := s.program g
  ⟨s,p.variance,p.compile.required,assemble p s.guards p.schedule⟩

private def finish (g : Group) (s : Selection) : Option Output :=
  let p := s.program g
  if p.closed then
    let a := p.schedule
    (p.publish a).validate.map fun x =>
      ⟨s,p.variance,x.required,assemble p s.guards a⟩
  else none

private theorem finish_eq (g s) :
    finish g s = (s.program g).infer.map fun _ => publish g s := by
  simp only [finish,Program.infer,Program.compile,Exports.validate,publish]
  split
  · split <;> rename_i h <;> simp [h]
  · rfl

def infer (g : Group) (sc : Scopes) := (select g sc).bind (finish g)

def Output.query (x : Output) (qs : List Request) :=
  Family.both [x.required] (Family.all (qs.map fun q =>
    Family.use (Scheme.instantiate x.variance (some q.catalog) (x.get q.name)) q.ty))

def solve (g : Group) (sc : Scopes) (qs : List Request) :=
  (infer g sc).bind fun x => Family.solve x.variance (x.query qs)

def Meets (g : Group) (sc : Scopes) (qs : List Request) (ρ : Named.Env) :=
  ∃ s, Resolves g sc {} g.dots s ∧ (s.program g).Valid ρ ∧
    ∀ q ∈ qs, ∃ t, Instance (s.program g) s.guards (some q.catalog) q.name ρ t ∧
      Center.Le (s.program g).variance t (eval ρ q.ty)

variable {g : Group} {sc : Scopes} {x : Output} {s : Selection} {ρ : Named.Env}
  {qs : List Request}

theorem Resolves.accept (steps : Resolves g sc {} g.dots s) (valid : (s.program g).Valid ρ) :
    infer g sc = some (publish g s) := by
  rw [infer,(select_exact _ _ _).mpr steps,Option.bind_some,finish_eq,
    (Program.infer_exact _ _).mpr ⟨⟨ρ,valid⟩,rfl⟩]
  rfl

theorem infer_exact (g sc x) :
    infer g sc = some x ↔ Resolves g sc {} g.dots x.selection ∧
      (∃ ρ, (x.selection.program g).Valid ρ) ∧ x = publish g x.selection := by
  constructor
  · intro h
    obtain ⟨s,chosen,exported⟩ := Option.bind_eq_some_iff.mp h
    rw [finish_eq] at exported
    obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp exported
    exact ⟨(select_exact _ _ _).mp chosen,((Program.infer_exact _ _).mp ok).1,rfl⟩
  · rintro ⟨steps,⟨_,v⟩,eq⟩
    exact (steps.accept v).trans (congrArg some eq.symm)

theorem rejection (g sc) :
    infer g sc = none ↔ ¬ ∃ s ρ, Resolves g sc {} g.dots s ∧ (s.program g).Valid ρ := by
  constructor
  · rintro no ⟨_,_,steps,v⟩
    rw [steps.accept v] at no; contradiction
  · intro no
    cases e : infer g sc with
    | none => rfl
    | some out =>
      obtain ⟨steps,⟨_,v⟩,_⟩ := (infer_exact _ _ _).mp e
      exact False.elim (no ⟨_,_,steps,v⟩)

theorem instance_exact (run : infer g sc = some x) (i mode ρ t) :
    (x.get i).Offers x.variance mode ρ t ↔
      Instance (x.selection.program g) x.selection.guards mode i ρ t := by
  obtain ⟨steps,_,eq⟩ := (infer_exact _ _ _).mp run
  conv => lhs; rw [eq]
  exact scheme_exact steps.closed _ _ _ _ _

theorem erasure (run : infer g sc = some x) (i ρ t) :
    (x.get i).Offers x.variance none ρ t ↔ (x.selection.program g).Instance i ρ t := by
  rw [instance_exact run,abstract_exact]

theorem admits_exact (run : infer g sc = some x) (i cat ρ t) :
    (x.get i).admits x.variance cat ρ t = true ↔
      Instance (x.selection.program g) x.selection.guards (some cat) i ρ t := by
  rw [Scheme.admits_exact,instance_exact run]

theorem query_exact (run : infer g sc = some x) (qs ρ) :
    Family.Sat (x.query qs) x.variance ρ ↔ Meets g sc qs ρ := by
  obtain ⟨steps,_,eq⟩ := (infer_exact _ _ _).mp run
  have req : x.required.Sat x.variance ρ ↔ (x.selection.program g).Valid ρ := by
    conv => lhs; rw [eq]
    exact Program.required_exact steps.closed _
  have variance : x.variance = (x.selection.program g).variance := by
    conv => lhs; rw [eq]
    rfl
  have use := instance_exact run
  unfold Scheme.Offers at use
  simp only [Output.query,Family.both_exact,Family.one,req,Family.all_exact,
    List.forall_mem_map,Family.use_exact,use]
  rw [variance]
  constructor
  · exact fun h => ⟨_,steps,h⟩
  · rintro ⟨s,other,valid,uses⟩
    rw [steps.unique other]
    exact ⟨valid,uses⟩

theorem principal (g sc qs ρ) :
    (∃ x, infer g sc = some x ∧ Family.Sat (x.query qs) x.variance ρ) ↔
      Meets g sc qs ρ := by
  constructor
  · rintro ⟨_,run,h⟩; exact (query_exact run _ _).mp h
  · rintro ⟨s,steps,v,h⟩
    have run := steps.accept v
    exact ⟨_,run,(query_exact run _ _).mpr ⟨s,steps,v,h⟩⟩

theorem solve_sound (h : solve g sc qs = some ρ) : Meets g sc qs ρ := by
  obtain ⟨x,run,s⟩ := Option.bind_eq_some_iff.mp h
  exact (query_exact run _ _).mp (Family.solve_sound s)

theorem solve_exact (g sc qs) :
    (∃ ρ, solve g sc qs = some ρ) ↔ ∃ ρ, Meets g sc qs ρ := by
  constructor
  · rintro ⟨_,h⟩; exact ⟨_,solve_sound h⟩
  · rintro ⟨ρ,m⟩
    obtain ⟨x,run,sat⟩ := (principal _ _ _ _).mpr m
    rw [solve,run,Option.bind_some]
    exact (Family.solve_exact _ _).mpr ⟨_,sat⟩

theorem solve_rejection (g sc qs) :
    solve g sc qs = none ↔ ¬ ∃ ρ, Meets g sc qs ρ := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists,solve_exact]

end Fresh.Interval.Scc.Constrained
