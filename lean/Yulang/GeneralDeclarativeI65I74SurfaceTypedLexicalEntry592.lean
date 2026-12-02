import Yulang.GeneralDeclarativeI65I74SurfaceLexicalOrdering592
import Yulang.GeneralDeclarativeI65I74SurfaceS2Lower576

/-! Exact source positions for the whole ordered method frontier and
the typed receiver origin. The role and item fibers are not output slots. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592
open S2

theorem method_roster_membership_is_written_role {f : File} {c : Call} {i : Nat} {n : String} :
    (i,n) ∈ methodRoles f c ↔ RoleAt f i n c.method := by
  constructor
  · intro m
    obtain ⟨s,b,r,sig,atRow,tag⟩ := Items576.methodRole_written_row m
    exact ⟨b,r,sig,by simp [atStmt,atRow,tag]⟩
  · rintro ⟨b,r,sig,h⟩
    obtain ⟨s,loc,tag⟩ := Raw576.original_get_row h
    have atRow : (i,n,c.method) ∈ RoleRows f := by
      exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr loc,by simp [tag]⟩
    exact List.mem_filterMap.mpr ⟨(i,n,c.method),atRow,by simp⟩

theorem written_method_owners_are_strictly_ordered (f : File) (c : Call) :
    ((methodRoles f c).map Prod.fst).Pairwise (· < ·) := by
  have rows : (RoleRows f).Pairwise (fun a b => a.1 < b.1) := by
    unfold RoleRows
    apply (Emit574.zip_original_ordinal_order f.statements).filterMap
    rintro ⟨a,i⟩ ⟨b,j⟩ hi x hx y hy
    cases ea : a.value <;> simp [ea] at hx
    case role =>
      cases eb : b.value <;> simp [eb] at hy
      case role =>
        subst x
        subst y
        exact hi
  apply List.pairwise_map.mpr
  unfold methodRoles
  apply rows.filterMap
  rintro ⟨i,n,m⟩ ⟨j,n',m'⟩ h x hx y hy
  by_cases e : m = c.method <;> by_cases e' : m' = c.method <;> simp [e,e'] at hx hy
  obtain rfl := hx
  obtain rfl := hy
  exact h

theorem ordered_method_fiber_is_full_written_candidate_frontier
    {f : File} {t : Tape} {q : Nat} {c : Call} (tape : ExactTape f q c t) (ca : CallAt f q c) :
    linksTo t q .methodRole = (methodRoles f c).map Prod.fst := by
  have ha := lexical_targets_are_strictly_ordered tape q .methodRole
  have hb := written_method_owners_are_strictly_ordered f c
  have mem (i : Nat) : i ∈ linksTo t q .methodRole ↔ i ∈ (methodRoles f c).map Prod.fst := by
    rw [call_method_fiber_iff tape ca]
    constructor
    · rintro ⟨n,role⟩
      exact List.mem_map.mpr ⟨(i,n),method_roster_membership_is_written_role.mpr role,rfl⟩
    · rintro h
      obtain ⟨⟨j,n⟩,hm,e⟩ := List.mem_map.mp h
      change j = i at e
      subst j
      exact ⟨n,method_roster_membership_is_written_role.mp hm⟩
  have p := (List.perm_ext_iff_of_nodup (ha.imp Nat.ne_of_lt) (hb.imp Nat.ne_of_lt)).mpr mem
  exact p.eq_of_pairwise (fun a b _ _ ab ba => (Nat.lt_asymm ab ba).elim) ha hb

def ownerOf : ItemOrigin → Nat
  | .writtenEnum i _ _ => i
  | .earlierReturn i _ _ _ => i

def taggedOwnerOf : ItemOrigin → Nat ⊕ Nat
  | .writtenEnum i _ _ => .inl i
  | .earlierReturn i _ _ _ => .inr i

theorem typed_written_item_uses_actual_receiver_link
    {f : File} {t : Tape} {q : Nat} {c : Call} {a : ItemOrigin}
    (tape : ExactTape f q c t) (ca : CallAt f q c) (written : WrittenItem f q c a) :
    ownerOf a ∈ linksTo t q .receiverSource ∧ SourceItem f c.item.value (taggedOwnerOf a) := by
  cases operand : c.item.value <;> cases a <;> simp only [operand,WrittenItem] at written <;> try contradiction
  case variant.writtenEnum n tag i m lab =>
    have e := written.2.2.2
    refine ⟨(call_receiver_fiber_iff tape ca).mpr (Or.inl (operand.symm ▸ e)),e⟩
  case recCall.earlierReturn n k i m p l =>
    have e := written.2.2.2.1
    refine ⟨(call_receiver_fiber_iff tape ca).mpr (Or.inr ⟨operand.symm ▸ e,written.2.2.1⟩),e⟩

theorem real_prefix_has_its_ordered_frontier_and_receiver_link
    (f : File) (q : Nat) (c : Call) (sc : SyntaxScope f) (ca : CallAt f q c) :
    ∃ t p, Emit574.emit f q = some t ∧ ExactTape f q c t ∧ Lower576.lower t = some p ∧
      ExactPrefix f q c t p ∧ linksTo t q .methodRole = p.call.writtenRoles.map Prod.fst ∧
        ownerOf p.call.item ∈ linksTo t q .receiverSource := by
  let t := Emit574.emittedTape f q
  have tape : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p,actual,typed⟩ := Lower576.lower_of_exact_source sc ca tape
  refine ⟨t,p,rfl,tape,actual,typed,?_,(typed_written_item_uses_actual_receiver_link tape ca
    typed.exactOccurrence.itemOrigin).1⟩
  rw [typed.exactOccurrence.allWrittenRoleCandidates]
  exact ordered_method_fiber_is_full_written_candidate_frontier tape ca

theorem receiver_singleton_for_known_written_item
    {f : File} {q : Nat} {c : Call} {t : Tape} {a : ItemOrigin}
    (tp : ExactTape f q c t) (ca : CallAt f q c)
    (aAuth : WrittenItem f q c a) (unique : sourceItems f c.item.value = [taggedOwnerOf a]) :
    linksTo t q .receiverSource = [ownerOf a] := by
  have hit := (typed_written_item_uses_actual_receiver_link tp ca aAuth).1
  apply strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tp q .receiverSource)
  intro x
  constructor
  · intro m
    have fact := (call_receiver_fiber_iff tp ca).mp m
    cases a <;> unfold SourceItem at fact <;> rw [unique] at fact <;>
      simp [taggedOwnerOf] at fact
    · simpa [ownerOf] using fact
    · simpa [ownerOf] using fact.1
  · intro e
    subst x
    exact hit


end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
