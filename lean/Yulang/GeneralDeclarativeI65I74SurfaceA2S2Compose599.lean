import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Erasure598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Unique598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Isolation598

/-! Compose C598's unchanged source-only S2 promise on the same prefix.
This is neither a candidate decision nor a post-write state. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)
open S1 S1.File596 S1.Frame597

theorem exact_original_prefix_from_one_lexical_transfer
    {b : ByteArray} {t : LexicalTransfer} {q : Nat} {c : Call} {s : Located Stmt}
    (lex : recoverLexicalTransfer b = some t)
    (loc : t.file.rows[q]? = some s) (tag : s.value = .call c) :
    ExactPrefix t.file q c (makePrefix t q s c) := by
  have call : CallAt t.file q c := by simp [CallAt,atStmt,loc,tag]
  have lowered : lowerOriginal b q = some (makePrefix t q s c) :=
    lowerOriginal_iff_exact_original_ingress.mpr ⟨t,s,c,lex,loc,tag,rfl⟩
  have wire := original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps lowered
  have reservations : (makePrefix t q s c).reservations = sourceReservations t.file := by
    change t.children.filterMap (reservationOf t.file) = _
    rw [(recoverLexicalTransfer_iff_original_reference.mp lex).2.2,
      reservations_match_reference_in_full_source_order]
  refine ⟨rfl,⟨s,loc,tag,ordinary_origins_implement_independent_original_order t q s c⟩,
    logical_equations_implement_independent_original_order t q s c,
    interval_edges_implement_independent_full_original_order t q s c call,
    ordinary_edges_match_written_one_way_recursion_and_item_aliases t q s c,
    wire.2.1,wire.2.2.1,wire.2.2.2,reservations,?_,?_⟩
  · intro r h
    rw [reservations] at h
    exact reference_reservations_never_use_old_input_and_match_written_site call h
  · intro x hx y hy eq
    rw [reservations] at hx hy
    exact reference_reservations_separate_actual_source_keys hx hy eq

/-- This is the proposition frozen in C598, not an altered conclusion or
a version that asks the caller for tables, models or selection evidence. -/
theorem unchanged_scoped_s2_ordinary_source_lowering_holds :
    ScopedS2OrdinarySourceLowering598 := by
  intro b f q c auth call
  obtain ⟨t,s,tf,lex,loc,tag,hit⟩ :=
    original_call_alone_produces_the_prewriting_prefix auth call
  exact ⟨makePrefix t q s c,hit,tf ▸ exact_original_prefix_from_one_lexical_transfer lex loc tag⟩

theorem exact_prefix_determines_every_field {f : File} {q : Nat} {c : Call}
    {x y : Prefix} (hx : ExactPrefix f q c x) (hy : ExactPrefix f q c y) : x = y := by
  obtain ⟨xo,⟨s,xloc,_,xr⟩,xe,xi,_,xa,xb,xp,xv,_,_⟩ := hx
  obtain ⟨yo,⟨t,yloc,_,yr⟩,ye,yi,_,ya,yb,yp,yv,_,_⟩ := hy
  have loc : s = t := Option.some.inj (xloc.symm.trans yloc)
  have owners : x.callOwner = y.callOwner := xo.trans yo.symm
  have rows : x.rows = y.rows := xr.trans (by rw [loc,yr])
  have edges : x.edges = y.edges := xi.trans yi.symm
  have eqs : x.equations = y.equations := xe.trans ye.symm
  have a : x.eqAddresses = y.eqAddresses := xa.trans (by rw [eqs,ya])
  have b : x.edgeAddresses = y.edgeAddresses := xb.trans (by rw [edges,yb])
  have pre : x.preSteps = y.preSteps := xp.trans yp.symm
  have slots : x.reservations = y.reservations := xv.trans yv.symm
  cases x; cases y
  simp only [Prefix.mk.injEq]
  exact ⟨owners,rows,edges,a,b,pre,slots⟩

theorem original_lowering_iff_independent_exact_prefix
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prefix}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    lowerOriginal b q = some p ↔ ExactPrefix f q c p := by
  obtain ⟨x,hit,exactX⟩ := unchanged_scoped_s2_ordinary_source_lowering_holds b f q c auth call
  constructor
  · intro hp
    exact (Option.some.inj (hit.symm.trans hp)) ▸ exactX
  · intro exactP
    rw [←exact_prefix_determines_every_field exactX exactP]
    exact hit

theorem original_check_iff_independent_exact_prefix
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prefix}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    checkPrefix b q p = true ↔ ExactPrefix f q c p :=
  checkPrefix_iff_output_of_the_same_original_bytes.trans
    (original_lowering_iff_independent_exact_prefix auth call)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
