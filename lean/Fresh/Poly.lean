import Fresh.Parameter

namespace Fresh.Poly
open Fresh.Union Associated Deferred Components

/-- A function value f x = (root x).k₁ ... .last. The prefix may involve a
    recursive group. The suffix is bound once at the definition site. -/
structure Definition where
  registry : Registry
  catalog : Catalog
  group : Group
  query : Query

namespace Definition

def rules (f : Definition) := (constraints f.group).map encode
def table (f : Definition) := liftRegistry f.registry
def start (f : Definition) := initial f.rules
def finalGraph (f : Definition) := regroup f.table f.rules

def generalizeAt (f : Definition) (g : Graph) : Option Schema :=
  if canClose f.table f.rules g f.query.slot then
    let xs := headsAt (roundFacts f.table f.rules g) f.query.slot
    if Qualified.unique xs = some (tag none) then
      generalizePath f.catalog.decls f.query.last f.query.keys
    else none
  else none

def inferAt (f : Definition) (g : Graph) (cs : List CallSite) : Option (List Evidence) :=
  (f.generalizeAt g).bind fun b => execute f.catalog cs (.qualified b)

/-- The original return expressions must derive exactly the parameter.
    A cycle with no seed cannot establish the forward witness. -/
def Parametric (f : Definition) :=
  ∀ o, Returns f.registry (constraints f.group) f.query.slot o ↔ o = none

def Exports (f : Definition) (g : Graph) (b : Schema) :=
  Ready f.table f.rules g f.query.slot ∧ f.Parametric ∧
    Binds f.catalog.decls f.query.last f.query.keys b

private theorem parameter_iff {f : Definition} {g : Graph} (base : f.start ⊆ g)
    (ok : Ready f.table f.rules g f.query.slot) :
    Qualified.unique (headsAt (roundFacts f.table f.rules g) f.query.slot) =
      some (tag none) ↔ f.Parametric := by
  have mem (o) : tag o ∈ headsAt (roundFacts f.table f.rules g) f.query.slot ↔
      Returns f.registry (constraints f.group) f.query.slot o := by
    rw [head_mem, bounds_fixed base ok .refl, bounds_exact]
    exact parameter_exact _ _ _ _
  rw [Qualified.unique_exact]
  constructor
  · rintro ⟨found, only⟩ o
    rw [← mem]
    constructor
    · intro m
      simpa using congrArg untag (only _ m)
    · rintro rfl; exact found
  · intro h
    refine ⟨(mem _).mpr ((h _).mpr rfl), ?_⟩
    intro n hn
    have e := (h (untag n)).mp ((mem _).mp (by simpa using hn))
    simpa using congrArg tag e

theorem generalize_exact {f : Definition} {g : Graph} (base : f.start ⊆ g) (b) :
    f.generalizeAt g = some b ↔ f.Exports g b := by
  unfold generalizeAt Exports
  cases h : canClose f.table f.rules g f.query.slot with
  | false =>
    have hn : ¬Ready f.table f.rules g f.query.slot := by rw [← canClose_exact, h]; simp
    simp [hn]
  | true =>
    have ok := (canClose_exact _ _ _ _).mp h
    simp only [↓reduceIte, ok, true_and]
    rw [← parameter_iff base ok, ← binds_exact]
    split <;> simp_all

theorem uses_exact {f : Definition} {g : Graph} (base : f.start ⊆ g) (cs es) :
    f.inferAt g cs = some es ↔
      ∃ b, f.Exports g b ∧ Calls f.catalog f.query.last b cs es := by
  simp only [inferAt, Option.bind_eq_some_iff, generalize_exact base]
  apply exists_congr
  intro b
  exact and_congr_right fun h => execute_qualified_exact h.2.2 cs es

/-- Once exported, no new edges in this run can change the schema, the SCC
    or any call's inferred type and evidence (including failure). -/
theorem stable_export {f : Definition} {g h : Graph} {b}
    (base : f.start ⊆ g) (published : f.generalizeAt g = some b)
    (grow : g ⊆ h) (limit : h ⊆ f.finalGraph) :
    f.generalizeAt h = some b ∧
    (∀ i, same h f.query.slot i = same g f.query.slot i) ∧
    (∀ cs, f.inferAt h cs = f.inferAt g cs) := by
  obtain ⟨ok, param, bound⟩ := (generalize_exact base b).mp published
  have later : f.generalizeAt h = some b :=
    (generalize_exact (f := f) (fun _ m => grow (base m)) b).mpr
      ⟨stays_ready base ok grow limit, param, bound⟩
  exact ⟨later, component_fixed base ok grow limit, fun cs => by
    simp only [inferAt, later, published]⟩

/-- Early generalization is sound and complete for arbitrary lists of later
    instantiations against the original definition's frozen constraints. -/
theorem early_let_exact {f : Definition} {g : Graph} {b}
    (base : f.start ⊆ g) (published : f.generalizeAt g = some b)
    (limit : g ⊆ f.finalGraph) (cs es) :
    f.inferAt f.finalGraph cs = some es ↔ Calls f.catalog f.query.last b cs es := by
  have later := (stable_export base published limit (fun _ h => h)).1
  have bound := ((generalize_exact base b).mp published).2.2
  simp only [inferAt, later]
  exact execute_qualified_exact bound cs es

/-- Re-evaluate the recursive return rules at every actual argument.
    The same input is used on recursive edges within a single call. -/
theorem concrete_let_exact {f : Definition} {g : Graph} {b}
    (base : f.start ⊆ g) (published : f.generalizeAt g = some b)
    (limit : g ⊆ f.finalGraph) (cs es) :
    f.inferAt f.finalGraph cs = some es ↔
      (∀ c ∈ cs, ∀ o, ReturnsWith c.site.arg f.registry (constraints f.group)
        f.query.slot o ↔ o = none) ∧ Calls f.catalog f.query.last b cs es := by
  rw [early_let_exact base published limit]
  have param := ((generalize_exact base b).mp published).2.1
  exact ⟨fun h => ⟨fun c _ o => (substitution c.site.arg _ _ _ o).trans (param o), h⟩,
    And.right⟩

/-- Appending more uses does not change the solutions chosen at earlier
    sites. No type variable or dictionary is shared across uses. -/
theorem separate_calls {f : Definition} {g : Graph} {b}
    (published : f.generalizeAt g = some b) (xs ys : List CallSite) :
    f.inferAt g (xs ++ ys) = (do
      let a ← f.inferAt g xs
      let b ← f.inferAt g ys
      return a ++ b) := by
  simp only [inferAt, published, execute, List.mapM_append]
  rfl

end Definition
end Fresh.Poly
