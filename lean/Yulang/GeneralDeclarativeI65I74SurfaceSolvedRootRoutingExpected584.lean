import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingStatic584
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereParentLink584

/-! Forced outcomes of the frozen relation on actual written rows.
The route is hypothetical here; these are nonvacuity/precision checks
on the frozen statement, not proofs of its executable totality. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open SolvedWhere583 S3 SurfaceA1Goal570.Positive Keep575 Third575

private theorem lookup_impl_deterministic {f : File} {i x y : Nat} {d e : Impl}
    (hx : LookupImpl f i x d) (hy : LookupImpl f i y e) : d = e := by
  unfold LookupImpl at hx hy
  exact (Prod.mk.inj (Option.some.inj (hx.symm.trans hy))).1

private theorem flag_of_actual_row_is_mem {st : Stage} {r : RegistryReceipt} {i root : Nat}
    (row : st.registry[i]? = some r) (role : r.declaration.role = key root) :
    (i,r.source,r.certified,r.whereClause.isSome) ∈ rootFlags st root := by
  unfold rootFlags
  exact List.mem_filterMap.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr row,by simp [role]⟩

private theorem flag_on_exact_tape {f : File} {q root : Nat} {t : Tape} {st : Stage}
    {ls : List (Nat × Nat × Bool × Bool)}
    (emit : Emit574.emit f q = some t) (low : Lower578.lower t = some st)
    (observe : (Replay578.viaTape f q).map (fun s => rootFlags s root) = some ls) :
    rootFlags st root = ls := by
  simpa [Replay578.viaTape,emit,low] using observe

private theorem addresses_are_the_projection_of_root_flags (root : Nat) (st : Stage) :
    registryAddresses root st = (rootFlags st root).map (fun r => (r.1,r.2.1)) := by
  unfold registryAddresses rootFlags
  rw [List.map_filterMap]
  congr 1
  funext x
  obtain ⟨rg,j⟩ := x
  by_cases h : rg.declaration.role = key root <;> simp [h]

private theorem mark_of_checked_where_parent
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {st : Stage}
    {a : ValueComponent} {s : Scheme} {x : Row} {d : Impl} {v : String} {cl : Located Clause}
    (row : OriginalRow f q c root p st a s x)
    (written : LookupImpl f x.ordinal x.source d)
    (headed : d.head = .list v) (whereWasWritten : d.prereq = some cl)
    (flags : ∀ z ∈ rootFlags st root, z.2.2.1 = true) :
    ∃ b, x.mark = .reachedK2 b ∧ b.receipt.parent.registryOrdinal = x.ordinal := by
  obtain ⟨r,e,atRow,has,_,role,_,_,_,mark⟩ := row
  have identity := lookup_impl_deterministic has written
  subst e
  have sure := flags _ (flag_of_actual_row_is_mem atRow role)
  change r.certified = true at sure
  cases h : x.mark with
  | unconfirmed =>
    rw [h] at mark
    change r.certified = false at mark
    rw [sure] at mark
    contradiction
  | namedMismatch =>
    rw [h] at mark
    obtain ⟨_,n,hasNamed⟩ := mark
    rw [headed] at hasNamed
    contradiction
  | captureReady =>
    rw [h] at mark
    obtain ⟨_,_,noneWhere,_⟩ := mark
    rw [whereWasWritten] at noneWhere
    contradiction
  | reachedK2 b =>
    rw [h] at mark
    exact ⟨b,rfl,mark.2.2.2.2.1⟩

private theorem mark_of_checked_where_free_parent
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {st : Stage}
    {a : ValueComponent} {s : Scheme} {x : Row} {d : Impl} {v : String}
    (row : OriginalRow f q c root p st a s x)
    (written : LookupImpl f x.ordinal x.source d)
    (headed : d.head = .list v) (nowhere : d.prereq = none)
    (flags : ∀ z ∈ rootFlags st root, z.2.2.1 = true) :
    x.mark = .captureReady := by
  obtain ⟨r,e,atRow,has,_,role,_,_,_,mark⟩ := row
  have identity := lookup_impl_deterministic has written
  subst e
  have sure := flags _ (flag_of_actual_row_is_mem atRow role)
  change r.certified = true at sure
  cases h : x.mark with
  | unconfirmed =>
    rw [h] at mark
    change r.certified = false at mark
    rw [sure] at mark
    contradiction
  | namedMismatch =>
    rw [h] at mark
    obtain ⟨_,n,hasNamed⟩ := mark
    rw [headed] at hasNamed
    contradiction
  | captureReady => rfl
  | reachedK2 b =>
    rw [h] at mark
    obtain ⟨_,_,_,orig,parent,owner,_,_⟩ := mark
    obtain ⟨d',cl,hl,prereq,_,_,_,_⟩ := orig.1.1
    rw [parent,owner] at hl
    have wrong := lookup_impl_deterministic hl written
    subst d'
    rw [nowhere] at prereq
    contradiction

private theorem outcome_is_forced_where_free (out : Routing) (x : Row)
    (rows : out.rows = [x]) (m : x.mark = .captureReady) (fits : OutcomeFits out.outcome out.rows) :
    out.outcome = .uniqueWhereFree x.ordinal := by
  cases x with
  | mk idx src role recv point mark =>
    simp only at m
    subst mark
    cases h : out.outcome with
    | reachedK2 ps =>
      have empty : out.rows.filterMap reached = [] := by rw [rows]; rfl
      simp only [h,OutcomeFits,empty] at fits
      exact False.elim (fits.2 fits.1)
    | uniqueWhereFree k =>
      have e : idx = k := by simpa [h,OutcomeFits,rows,reached,ready,confirmed] using fits
      exact congrArg Outcome.uniqueWhereFree e.symm
    | noPositiveVerdict => simp [h,OutcomeFits,rows,reached,ready,confirmed] at fits

private theorem outcome_is_forced_nonempty_reached (out : Routing) (seen : List Probe)
    (sites : out.rows.filterMap reached = seen) (nonempty : seen ≠ [])
    (fits : OutcomeFits out.outcome out.rows) : out.outcome = .reachedK2 seen := by
  cases ho : out.outcome with
  | reachedK2 ps =>
    simp only [OutcomeFits,ho,sites] at fits
    have e : ps = seen := fits.1
    subst ps
    rfl
  | uniqueWhereFree i =>
    simp only [OutcomeFits,ho,sites] at fits
    have empty : seen = [] := fits.1
    exact False.elim (nonempty empty)
  | noPositiveVerdict =>
    simp only [OutcomeFits,ho,sites] at fits
    have empty : seen = [] := fits.1
    exact False.elim (nonempty empty)

theorem actual_keep_would_route_to_the_real_where_free_candidate
    (target : SurfaceSolvedRootRoutingGoal584) :
    ∃ (route : Tape → Option Routing) (out : Routing),
      route (Emit574.emittedTape captureFile 10) = some out ∧
      out.outcome = .uniqueWhereFree 3 := by
  obtain ⟨route,all⟩ := target
  obtain ⟨sc,ca,em,raw⟩ := actual_keep_supplies_all_regular_input_premises
  have root : RootRole captureFile captureCall 7 "Keep" := rfl
  obtain ⟨a,s,st,_,out,ran,_,stR,_,_,_,_,addresses,allRows,fits⟩ :=
    all _ _ _ _ _ _ _ _ sc ca em root raw
  have flags := flag_on_exact_tape em stR actual_keep_static_parent_is_certified
  have table := addresses.trans ((addresses_are_the_projection_of_root_flags 7 st).trans
    (congrArg (List.map (fun r : Nat × Nat × Bool × Bool => (r.1,r.2.1))) flags))
  obtain ⟨x,one,addr⟩ := List.map_eq_singleton_iff.mp table
  have ax : x.ordinal = 3 := congrArg Prod.fst addr
  have sx : x.source = 8 := congrArg Prod.snd addr
  have old : LookupImpl captureFile x.ordinal x.source captureImpl3 := by
    rw [ax,sx]
    rfl
  have hx : x ∈ out.rows := by rw [one]; exact List.mem_cons_self
  have mark := mark_of_checked_where_free_parent (allRows x hx) old
    (show captureImpl3.head = .list "a" by rfl) (show captureImpl3.prereq = none by rfl)
    (fun z hz => by rw [flags] at hz; cases List.mem_singleton.mp hz; rfl)
  exact ⟨route,out,ran,(outcome_is_forced_where_free out x one mark fits).trans (congrArg Outcome.uniqueWhereFree ax)⟩

theorem actual_showpack_would_report_its_real_reached_child
    (target : SurfaceSolvedRootRoutingGoal584) :
    ∃ (route : Tape → Option Routing) (out : Routing) (b : Probe),
      route (Emit574.emittedTape thirdFile 10) = some out ∧
      out.outcome = .reachedK2 [b] ∧ b.receipt.parent.registryOrdinal = 2 := by
  obtain ⟨route,all⟩ := target
  obtain ⟨sc,ca,em,raw⟩ := actual_show_pack_supplies_all_regular_input_premises
  have root : RootRole thirdFile thirdCall 5 "ShowPack" := rfl
  obtain ⟨a,s,st,_,out,ran,_,stR,_,_,_,_,addresses,allRows,fits⟩ :=
    all _ _ _ _ _ _ _ _ sc ca em root raw
  have flags := flag_on_exact_tape em stR actual_showpack_static_parent_is_certified
  have table := addresses.trans ((addresses_are_the_projection_of_root_flags 5 st).trans
    (congrArg (List.map (fun r : Nat × Nat × Bool × Bool => (r.1,r.2.1))) flags))
  obtain ⟨x,one,addr⟩ := List.map_eq_singleton_iff.mp table
  have ax : x.ordinal = 2 := congrArg Prod.fst addr
  have sx : x.source = 6 := congrArg Prod.snd addr
  have old : LookupImpl thirdFile x.ordinal x.source captureImpl2 := by
    rw [ax,sx]
    rfl
  have hx : x ∈ out.rows := by rw [one]; exact List.mem_cons_self
  obtain ⟨b,mark,fromOrd⟩ := mark_of_checked_where_parent (allRows x hx) old
    (show captureImpl2.head = .list "a" by rfl) (show captureImpl2.prereq = some _ by rfl)
    (fun z hz => by rw [flags] at hz; cases List.mem_singleton.mp hz; rfl)
  have site : out.rows.filterMap reached = [b] := by
    rw [one]
    cases x
    cases mark
    rfl
  exact ⟨route,out,b,ran,outcome_is_forced_nonempty_reached out [b] site (by simp) fits,fromOrd.trans ax⟩

def literalSafeRival : Impl :=
  ⟨"ShowPack",.list "b",none,"show_pack","xs","u",⟨⟨460,468⟩,"shadow"⟩⟩

theorem actual_safe_rival_cannot_mask_the_reached_where_in_the_frozen_spec
    (target : SurfaceSolvedRootRoutingGoal584) :
    ∃ (route : Tape → Option Routing) (out : Routing) (b : Probe),
      route (Emit574.emittedTape mixedRivalFile 11) = some out ∧
      out.outcome = .reachedK2 [b] ∧ b.receipt.parent.registryOrdinal = 2 ∧
      out.rows.filterMap ready = [4] := by
  obtain ⟨sc,ca,root⟩ := actual_where_parent_and_safe_rival_are_in_scope
  let t := Emit574.emittedTape mixedRivalFile 11
  have ht := Emit574.executable_tape_has_every_original_field sc ca
  have op : mixedRivalCall.item.value = .recCall "loop" 0 := rfl
  obtain ⟨p,r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload sc ca ht op
  obtain ⟨route,all⟩ := target
  have em : Emit574.emit mixedRivalFile 11 = some t := rfl
  obtain ⟨a,s,st,_,out,ran,_,stR,_,_,_,_,addresses,allRows,fits⟩ :=
    all _ _ _ _ _ _ _ _ sc ca em root raw
  have flags := flag_on_exact_tape em stR actual_where_and_safe_rival_static_parents_are_both_certified
  have table := addresses.trans ((addresses_are_the_projection_of_root_flags 5 st).trans
    (congrArg (List.map (fun r : Nat × Nat × Bool × Bool => (r.1,r.2.1))) flags))
  obtain ⟨x,xs,one,ax,other⟩ := List.map_eq_cons_iff.mp table
  obtain ⟨y,rest,ay⟩ := List.map_eq_singleton_iff.mp other
  have two : out.rows = [x,y] := by rw [one,rest]
  have ix : x.ordinal = 2 := congrArg Prod.fst ax
  have iy : y.ordinal = 4 := congrArg Prod.fst ay
  have kx : x.source = 6 := congrArg Prod.snd ax
  have ky : y.source = 9 := congrArg Prod.snd ay
  have locX : LookupImpl mixedRivalFile x.ordinal x.source captureImpl2 := by
    rw [ix,kx]; rfl
  have locY : LookupImpl mixedRivalFile y.ordinal y.source literalSafeRival := by
    rw [iy,ky]; rfl
  have cert : ∀ z ∈ rootFlags st 5, z.2.2.1 = true := by
    intro z hz
    rw [flags] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> rfl
  have xmem : x ∈ out.rows := by rw [two]; exact List.mem_cons_self
  have ymem : y ∈ out.rows := by rw [two]; exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨b,mx,fromOrd⟩ := mark_of_checked_where_parent (allRows x xmem) locX
    (show captureImpl2.head = .list "a" by rfl) (show captureImpl2.prereq = some _ by rfl) cert
  have my := mark_of_checked_where_free_parent (allRows y ymem) locY
    (show literalSafeRival.head = .list "b" by rfl) (show literalSafeRival.prereq = none by rfl) cert
  have k2s : out.rows.filterMap reached = [b] := by
    rw [two]
    cases x; cases y; cases mx; cases my
    rfl
  have rs : out.rows.filterMap ready = [y.ordinal] := by
    rw [two]
    cases x; cases y; cases mx; cases my
    rfl
  exact ⟨route,out,b,ran,outcome_is_forced_nonempty_reached out [b] k2s (by simp) fits,
    fromOrd.trans ix,rs.trans (congrArg (fun a => [a]) iy)⟩

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
