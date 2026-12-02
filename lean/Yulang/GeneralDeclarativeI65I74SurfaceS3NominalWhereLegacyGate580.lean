import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereReadySeed580

/-! A conditional interface to the old nullary compiler at an actual
checked position. No new mode, typed snapshot, or election is supplied. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.LegacyGate580
open Checker408 (Problem)
open PreparedDeclarations463 (CheckedTable HeadAddress PrecheckedHead readPrecheckedHead
  each_prechecked_head_position_replays)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralNominalCenteredHeadMatExpressions (Expr application)
open AuthoredInspectQuery456 (compileQuery compileQueries compileApply legacyApply)

theorem old_nullary_query_exact_condition (core : GeneralDeclarativeI65.State) (k : Nat) :
    compileQuery core (.app k []) = some (Expr.nominal k []) ↔
      ∃ d, (authoredRegistry core.current).constructors k = some d ∧
        d.name = k ∧ d.parameters = [] ∧
        (interpretation core.current.environment.source.snapshot).primitives k = none ∧
        (interpretation core.current.environment.source.snapshot).invariantNominal k = true := by
  let interp := interpretation core.current.environment.source.snapshot
  have plain : compileQuery core (.app k []) = legacyApply core k [] := by
    simp only [compileQuery,compileQueries]
    change compileApply core k [] = _
    unfold compileApply
    cases legacyApply core k [] <;> rfl
  rw [plain]
  unfold legacyApply application
  change ((authoredRegistry core.current).constructors k).bind
    (fun d => if d.parameters.length = ([] : List Expr).length then
      match interp.primitives k with
      | some p => if d.parameters = p.parameters then some (Expr.primitive p []) else none
      | none => if interp.invariantNominal k = true ∧
        d.parameters = List.replicate ([ ] : List Expr).length .type then some (Expr.nominal d.name []) else none
       else none) = some (Expr.nominal k []) ↔ _
  cases ct : (authoredRegistry core.current).constructors k with
  | none => simp
  | some d =>
    cases prm : interp.primitives k with
    | none =>
      cases inv : interp.invariantNominal k <;> simp_all [and_comm]
    | some pp =>
      by_cases len : d.parameters = []
      · by_cases shape : [] = pp.parameters <;> simp_all
      · simp_all

/-- If a real location, a checked declaration and its point have already
been proved, it is exactly the typed nullary constructor conditions,
not a different syntactic position, that create the old head. -/
theorem checked_nullary_head_at_the_same_address_iff_typed_metadata
    {p : Problem} (tab : CheckedTable p.state.core.current)
    (addr : HeadAddress) (d : Declaration) (capture : Capture) (k : Nat)
    (visible : (GeneralDeclarativeI65.visible p.state.core p.root)[addr.visibleOrdinal]? = some d)
    (pattern : d.head[addr.headArgument]? = some (.app k []))
    (incoming : p.root.demand.arguments[addr.headArgument]? = some capture)
    (gd : d ∈ tab.rows)
    (point : capture.lower = capture.center ∧ capture.center = capture.upper) :
    (∃ x : PrecheckedHead (p := p) tab,
      x.orig.location = addr ∧ x.orig.code = .nominal k [] ∧
        readPrecheckedHead (p := p) tab addr = some x) ↔
      ∃ decl, (authoredRegistry p.state.core.current).constructors k = some decl ∧
        decl.name = k ∧ decl.parameters = [] ∧
        (interpretation p.state.core.current.environment.source.snapshot).primitives k = none ∧
        (interpretation p.state.core.current.environment.source.snapshot).invariantNominal k = true := by
  rw [←old_nullary_query_exact_condition p.state.core k]
  constructor
  · rintro ⟨x,loc,code,_⟩
    have vh := x.orig.actualVisible
    rw [loc,visible] at vh
    have same : d = x.orig.declaration := Option.some.inj vh
    have hh := x.orig.actualHead
    rw [loc,←same,pattern] at hh
    have sh : GeneralDeclarationPatterns.Pattern.app k [] = x.orig.original := Option.some.inj hh
    have old := (AuthoredInspectQuery456.compile_query_exact _ _ _).mpr x.orig.compiled
    rw [←sh,code] at old
    exact old
  · intro compiled
    have read := (AuthoredInspectQuery456.compile_query_exact _ _ _).mp compiled
    let x : PrecheckedHead (p := p) tab :=
      ⟨⟨addr,d,.app k [],capture,.nominal k [],visible,pattern,incoming,read⟩,gd,point⟩
    exact ⟨x,rfl,rfl,each_prechecked_head_position_replays tab x⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.LegacyGate580
