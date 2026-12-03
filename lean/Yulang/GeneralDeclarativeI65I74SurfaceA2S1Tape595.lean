import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Raw595

/-! Whole-file S1 receipt check. The expected key sequence comes from
the original roles and impls; it doesn't inspect the decoded byte
records. A check of each row alone cannot enforce order or coverage. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)

def requiredSites : Stmt → List Site
  | .role d => if d.out.isSome then [.roleField] else []
  | .impl d =>
      (if d.whereClause.isSome then [.whereClause,.whereTail,.whereArg,.whereRhs] else []) ++
        (if d.output.isSome then [.implField,.implRhs] else [])
  | _ => []

def Mark.key (m : Mark) : Nat × Site := (m.owner,m.site)

def keyOrder (f : File) : List (Nat × Site) :=
  f.rows.zipIdx.flatMap fun (r,i) => (requiredSites r.value).map (i,·)

theorem parts_sites_are_required (r : Stmt) :
    (parts r).map Part.site = requiredSites r := by
  cases r with
  | role d => cases h : d.out <;> simp [parts,requiredSites,h]
  | impl d =>
    cases h : d.whereClause <;> cases ho : d.output <;>
      simp [parts,requiredSites,h,ho,partsOfWhere,partsOfOutput]
  | enum _ _ => rfl
  | recursive _ => rfl
  | call _ => rfl

theorem emitted_keys_match_original_order (f : File) :
    (emitOrigins f).map Mark.key = keyOrder f := by
  simp only [emitOrigins,keyOrder,List.map_flatMap,List.map_map]
  congr 1
  funext pair
  obtain ⟨r,i⟩ := pair
  have h := congrArg (List.map (fun j : Site => (i,j))) (parts_sites_are_required r.value)
  change (parts r.value).map (fun x => (i,x.site)) =
    (requiredSites r.value).map (fun x => (i,x))
  simpa only [List.map_map,Function.comp_def] using h

theorem source_records_determined_by_ordered_keys (f : File) {xs ys : List Mark}
    (hx : ∀ r ∈ xs, SourceOrigin f r) (hy : ∀ r ∈ ys, SourceOrigin f r)
    (same : xs.map Mark.key = ys.map Mark.key) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons r rest => simp at same
  | cons a as ih =>
    cases ys with
    | nil => simp at same
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at same
      have heads : a = b := origins_unique_at_owner_and_site
        (hx _ (List.mem_cons_self ..)) (hy _ (List.mem_cons_self ..))
        (congrArg Prod.fst same.1) (congrArg Prod.snd same.1)
      have rest : as = bs := ih (fun r h => hx r (List.mem_cons_of_mem _ h))
        (fun r h => hy r (List.mem_cons_of_mem _ h)) same.2
      rw [heads,rest]

def checkTape (f : File) (rows : List Mark) : Bool :=
  decide (rows.map Mark.key = keyOrder f) && rows.all (checkOrigin f)

theorem whole_tape_check_iff_exact_order {f : File} {rows : List Mark} (sc : SyntaxScope f) :
    checkTape f rows = true ↔ rows = emitOrigins f := by
  simp only [checkTape,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨order,correct⟩
    apply source_records_determined_by_ordered_keys f
    · exact fun r hr => (check_origin_iff_source_when_scoped sc).mp (correct r hr)
    · exact fun r hr => (emit_origins_membership_iff f r).mp hr
    · exact order.trans (emitted_keys_match_original_order f).symm
  · rintro rfl
    refine ⟨emitted_keys_match_original_order f,?_⟩
    intro r hr
    exact (check_origin_iff_source_when_scoped sc).mpr ((emit_origins_membership_iff f r).mp hr)

def expectedRawOrder (f : File) : List (Mark × Span) :=
  (emitOrigins f).map fun m => (m,rawSpanFor m)

def checkRawTape (f : File) (rows : List (Mark × Span)) : Bool :=
  checkTape f (rows.map Prod.fst) && rows.all (fun p => decide (p.2 = rawSpanFor p.1))

private theorem map_with_raw_slot {rs : List (Mark × Span)}
    (given : ∀ r ∈ rs, r.2 = rawSpanFor r.1) :
    rs = (rs.map Prod.fst).map (fun m => (m,rawSpanFor m)) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons,List.cons.injEq]
    exact ⟨Prod.ext rfl (given r (List.mem_cons_self ..)),ih (fun p h => given p (List.mem_cons_of_mem _ h))⟩

theorem raw_tape_check_iff_exact_value_and_order {f : File} {rows : List (Mark × Span)}
    (sc : SyntaxScope f) : checkRawTape f rows = true ↔ rows = expectedRawOrder f := by
  simp only [checkRawTape,Bool.and_eq_true_iff,whole_tape_check_iff_exact_order sc,
    List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨eq,raws⟩
    exact (map_with_raw_slot raws).trans (by rw [eq]; rfl)
  · rintro rfl
    constructor
    · simp [expectedRawOrder,List.map_map,Function.comp_def]
    · intro r h
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
      rfl

/-- The standalone syntax gate checks the original whole file, the
complete ordered receipts and their raw ranges. No inference Packet or
solver evidence can enter. Its inputs are canonical File values only. -/
def checkS1Original (f : File) (rows : List (Mark × Span)) : Bool :=
  scopeCheck f && checkRawTape f rows

theorem s1_original_file_gate_iff {f : File} {rows : List (Mark × Span)} :
    checkS1Original f rows = true ↔ SyntaxScope f ∧ rows = expectedRawOrder f := by
  rw [checkS1Original,Bool.and_eq_true_iff]
  exact ⟨fun ⟨h,r⟩ => ⟨h,(raw_tape_check_iff_exact_value_and_order h).mp r⟩,
    fun ⟨h,r⟩ => ⟨h,(raw_tape_check_iff_exact_value_and_order h).mpr r⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1
