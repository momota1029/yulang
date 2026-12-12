import Fresh.IntervalFamilyLet

/-!
A following expression can use the entire library under a single
catalog. Generalize all satisfiable branches and reject exactly when
there are none.
-/
namespace Fresh.Interval.Scc.Constrained
open LetPoly (Formula Offers)

def Family.generalize (v : Center.Declarations) (ps : Family) : Option Family :=
  let xs := ps.filterMap (LetPoly.generalize v)
  if xs.isEmpty then none else some xs

theorem Family.generalize_exact (v ps ρ t) :
    (∃ xs, Family.generalize v ps = some xs ∧ Family.Gives xs v ρ t) ↔
      Family.Gives ps v ρ t := by
  unfold Family.generalize
  dsimp only
  constructor
  · rintro ⟨xs,h,_,m,o⟩
    split at h
    · contradiction
    · cases h
      obtain ⟨p,e,ok⟩ := List.mem_filterMap.mp m
      exact ⟨_,e,(exists_congr fun _ => LetPoly.generalize_exact ok _).mp o⟩
  · rintro ⟨p,m,o⟩
    cases eq : LetPoly.generalize v p with
    | none =>
      obtain ⟨_,sat⟩ := o
      exact False.elim ((LetPoly.generalize_rejection _ _).mp eq ⟨_,sat⟩)
    | some q =>
      have mem : q ∈ ps.filterMap (LetPoly.generalize v) :=
        List.mem_filterMap.mpr ⟨_,m,eq⟩
      rw [ite_eq_right (mt List.isEmpty_iff.mp (List.ne_nil_of_mem mem))]
      exact ⟨_,rfl,_,mem,(exists_congr fun _ => LetPoly.generalize_exact eq _).mpr o⟩

theorem Family.witness {v ps xs} (h : Family.generalize v ps = some xs) :
    ∃ ρ t, Family.Gives xs v ρ t := by
  unfold Family.generalize at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i nonempty
    cases h
    obtain ⟨q,m⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr nonempty)
    obtain ⟨p,_,ok⟩ := List.mem_filterMap.mp m
    obtain ⟨out,run,_⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨ρ,t,o⟩ := (LetPoly.split_sat _ _).mp ((Center.infer_exact _ _).mp ⟨out,run⟩)
    exact ⟨_,_,_,m,(exists_congr fun _ => LetPoly.generalize_exact ok _).mpr o⟩

def Output.body (x : Output) (ids : List Nat) (cat : Catalog) (e : LetPoly.Expr) :=
  let Δ := ids.map fun i => Scheme.instantiate x.variance (some cat) (x.get i)
  Family.both [x.required.pull Nat.succ] (Family.generate x.variance Δ e)

def Typable (g : Group) (sc : Scopes) (cat : Catalog) (e : LetPoly.Expr)
    (ρ : Named.Env) (t : Named.Value) :=
  ∃ s, Resolves g sc {} g.dots s ∧ (s.program g).Valid ρ ∧
    LetPoly.Typing g.variance
      (g.names.map fun i => Instance (s.program g) s.guards (some cat) i ρ) e t

def inferBody (g : Group) (sc : Scopes) (cat : Catalog) (e : LetPoly.Expr) :=
  (infer g sc).bind fun x => Family.generalize g.variance (x.body g.names cat e)

theorem expression_exact {g sc x} (run : infer g sc = some x) (cat e ρ t) :
    Family.Gives (x.body g.names cat e) g.variance ρ t ↔ Typable g sc cat e ρ t := by
  obtain ⟨steps,_,eq⟩ := (infer_exact _ _ _).mp run
  have req : x.required.Sat g.variance ρ ↔ (x.selection.program g).Valid ρ := by
    conv => lhs; rw [eq]
    exact Program.required_exact steps.closed _
  have v : x.variance = g.variance := by rw [eq]; rfl
  have ctx : Family.interpret g.variance
      (g.names.map fun i => Scheme.instantiate x.variance (some cat) (x.get i)) ρ =
      g.names.map (fun i => Instance (x.selection.program g) x.selection.guards (some cat) i ρ) := by
    simp only [Family.interpret,List.map_map,← v]
    apply List.map_congr_left
    intro i _
    funext u
    exact propext (instance_exact run _ _ _ _)
  change Family.Sat _ _ (LetPoly.push t ρ) ↔ _
  rw [Output.body,Family.both_exact,Family.one,Formula.pull_exact]
  change x.required.Sat g.variance ρ ∧ Family.Gives (Family.generate x.variance _ e)
    g.variance ρ t ↔ _
  rw [v] at ctx
  rw [req,v,Family.generate_exact]
  rw [ctx]
  constructor
  · exact fun h => ⟨_,steps,h⟩
  · rintro ⟨s,other,valid,ty⟩
    rw [steps.unique other]
    exact ⟨valid,ty⟩

theorem body_principal (g sc cat e ρ t) :
    (∃ xs, inferBody g sc cat e = some xs ∧ Family.Gives xs g.variance ρ t) ↔
      Typable g sc cat e ρ t := by
  constructor
  · rintro ⟨xs,h,o⟩
    obtain ⟨_,run,gen⟩ := Option.bind_eq_some_iff.mp h
    exact (expression_exact run _ _ _ _).mp ((Family.generalize_exact _ _ _ _).mp ⟨_,gen,o⟩)
  · rintro ⟨s,steps,valid,ty⟩
    have run := steps.accept valid
    rw [inferBody,run,Option.bind_some,Family.generalize_exact,expression_exact run]
    exact ⟨s,steps,valid,ty⟩

theorem body_rejection (g sc cat e) :
    inferBody g sc cat e = none ↔ ¬ ∃ ρ t, Typable g sc cat e ρ t := by
  constructor
  · rintro no ⟨ρ,t,h⟩
    obtain ⟨_,run,_⟩ := (body_principal _ _ _ _ _ _).mpr h
    rw [no] at run; contradiction
  · intro no
    cases h : inferBody g sc cat e with
    | none => rfl
    | some xs =>
      obtain ⟨_,_,gen⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ρ,t,o⟩ := Family.witness gen
      exact False.elim (no ⟨ρ,t,(body_principal _ _ _ _ _ _).mp ⟨_,h,o⟩⟩)

end Fresh.Interval.Scc.Constrained
