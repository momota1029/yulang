import Yulang.GeneralDeclarativeI65I74SurfaceS2Raw576

/-! Source receiver origins and role signatures. A unique role signature
is not a winning implementation. The receiver catalog does not depend on
typing evidence, a comparison, or selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Items576
open Source576 Raw576

theorem enum_source_item {f : File} {i : Nat} {n tag : String} (h : EnumAt f i n tag) :
    SourceItem f (.variant n tag) (.inl i) := by
  obtain ⟨s,hget,hrow⟩ := original_get_row h
  exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr hget,by simp [hrow]⟩

theorem recursive_source_item {f : File} {i k : Nat} {r : RecBinder} (h : RecAt f i r) :
    SourceItem f (.recCall r.name k) (.inr i) := by
  obtain ⟨s,hget,hrow⟩ := original_get_row h
  exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr hget,by simp [hrow]⟩

def itemEntry (q : Nat) (o : Operand) (x : Located Statement × Nat) : Option ItemOrigin :=
  match o,x.1.value with
  | .variant n tag,.enum a b =>
    if a = n ∧ b = tag then some (.writtenEnum x.2 n tag) else none
  | .recCall n k,.recursive r =>
    if r.name = n ∧ x.2 < q then some (.earlierReturn x.2 n r.param k) else none
  | _,_ => none

def itemCatalog (f : File) (q : Nat) (c : Call) : List ItemOrigin :=
  f.statements.zipIdx.filterMap (itemEntry q c.item.value)

theorem itemCatalog_exact {f : File} {q : Nat} {c : Call} {a : ItemOrigin} :
    a ∈ itemCatalog f q c ↔ WrittenItem f q c a := by
  constructor
  · intro h
    obtain ⟨⟨s,i⟩,mem,tag⟩ := List.mem_filterMap.mp h
    have loc := List.mem_zipIdx_iff_getElem?.mp mem
    cases oo : c.item.value <;> cases rr : s.value <;> simp only [itemEntry,oo,rr] at tag <;> try contradiction
    case variant.enum n name en ev =>
      split at tag
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        cases tag
        have hm : EnumAt f i en ev := by simp [EnumAt,atStmt,loc,rr]
        simp only [WrittenItem,oo]
        exact ⟨trivial,trivial,hm,enum_source_item hm⟩
      · contradiction
    case recCall.recursive n k r =>
      split at tag
      · rename_i eq
        obtain ⟨ename,early⟩ := eq
        cases tag
        have hr : RecAt f i r := by simp [RecAt,atStmt,loc,rr]
        simp only [WrittenItem,oo]
        exact ⟨trivial,trivial,early,by simpa only [ename] using recursive_source_item (k := k) hr,
          ⟨r,hr,ename,rfl⟩⟩
      · contradiction
  · intro h
    cases oo : c.item.value <;> cases a <;> simp only [WrittenItem,oo] at h <;> try contradiction
    case variant.writtenEnum n tag i a b =>
      obtain ⟨rfl,rfl,he,_⟩ := h
      obtain ⟨s,loc,hr⟩ := original_get_row he
      exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr loc,
        by simp [itemEntry,oo,hr]⟩
    case recCall.earlierReturn n k i a p b =>
      obtain ⟨rfl,rfl,early,_,r,hr,ename,eparam⟩ := h
      obtain ⟨s,loc,rr⟩ := original_get_row hr
      exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr loc,
        by simp [itemEntry,oo,rr,ename,early,eparam]⟩

theorem actual_call_binds {f : File} {q : Nat} {c : Call} (sc : SyntaxScope f)
    (hc : CallAt f q c) : Binds f q (.invocation c) = true := by
  obtain ⟨s,loc,st⟩ := original_get_row hc
  have mem : (s,q) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  have h := List.all_eq_true.mp sc.1.1.2 (s,q) mem
  change Binds f q s.value = true at h
  rwa [st] at h

theorem actual_item_exists {f : File} {q : Nat} {c : Call} (sc : SyntaxScope f)
    (hc : CallAt f q c) : ∃ a, WrittenItem f q c a := by
  have hb := actual_call_binds sc hc
  simp only [Binds,Bool.and_eq_true_iff] at hb
  have hitem := hb.2
  cases oo : c.item.value with
  | variant n tag =>
    rw [oo] at hitem
    obtain ⟨s,hm,hv⟩ := List.any_eq_true.mp hitem
    obtain ⟨j,jb,hs⟩ := List.mem_iff_getElem.mp hm
    cases sv : s.value <;> simp only [sv] at hv <;> try contradiction
    case enum a b =>
      simp only [Bool.and_eq_true_iff,beq_iff_eq] at hv
      obtain ⟨rfl,rfl⟩ := hv
      have loc : f.statements[j]? = some s := List.getElem?_eq_some_iff.mpr ⟨jb,hs⟩
      have h : EnumAt f j a b := by simp [EnumAt,atStmt,loc,sv]
      exact ⟨.writtenEnum j a b,by simpa only [WrittenItem,oo] using
        (show a = a ∧ b = b ∧ EnumAt f j a b ∧ SourceItem f (.variant a b) (.inl j) from
          ⟨rfl,rfl,h,enum_source_item h⟩)⟩
  | recCall n k =>
    rw [oo] at hitem
    obtain ⟨s,hm,hv⟩ := List.any_eq_true.mp hitem
    obtain ⟨j,jb,hs⟩ := List.mem_take_iff_getElem.mp hm
    have early : j < q := by omega
    cases sv : s.value <;> simp only [sv] at hv <;> try contradiction
    case recursive r =>
      have hn : r.name = n := beq_iff_eq.mp hv
      have loc : f.statements[j]? = some s := List.getElem?_eq_some_iff.mpr ⟨by omega,hs⟩
      have hr : RecAt f j r := by simp [RecAt,atStmt,loc,sv]
      refine ⟨.earlierReturn j n r.param k,?_⟩
      simp only [WrittenItem,oo]
      exact ⟨trivial,trivial,early,by simpa only [hn] using recursive_source_item (k := k) hr,
        ⟨r,hr,hn,rfl⟩⟩

def itemOrigin (f : File) (q : Nat) (c : Call) : Option ItemOrigin :=
  (itemCatalog f q c).head?

theorem itemOrigin_exact {f : File} {q : Nat} {c : Call} (sc : SyntaxScope f)
    (hc : CallAt f q c) : ∃ a, itemOrigin f q c = some a ∧ WrittenItem f q c a := by
  obtain ⟨w,hw⟩ := actual_item_exists sc hc
  have hm := itemCatalog_exact.mpr hw
  cases he : itemCatalog f q c with
  | nil => simp [he] at hm
  | cons a tail =>
    refine ⟨a,by simp [itemOrigin,he],itemCatalog_exact.mp ?_⟩
    simp [he]

theorem methodRole_written_row {f : File} {c : Call} {i : Nat} {n : String}
    (h : (i,n) ∈ methodRoles f c) :
    ∃ s b recv sig, f.statements[i]? = some s ∧ s.value = .role n b recv c.method sig := by
  unfold methodRoles at h
  obtain ⟨⟨j,a,m⟩,hm,te⟩ := List.mem_filterMap.mp h
  change (if m = c.method then some (j,a) else none) = some (i,n) at te
  by_cases same : m = c.method
  · rw [ite_eq_left same] at te
    obtain ⟨hi,hn⟩ := Prod.mk.inj (Option.some.inj te)
    unfold RoleRows at hm
    obtain ⟨⟨s,k⟩,mem,tag⟩ := List.mem_filterMap.mp hm
    cases rr : s.value <;> simp only [rr] at tag <;> try contradiction
    case role rn b recv meth sig =>
      change some (k,rn,meth) = some (j,a,m) at tag
      have e := Option.some.inj tag
      have eki : k = i := (congrArg Prod.fst e).trans hi
      have ern : rn = n := (congrArg (fun x => x.2.1) e).trans hn
      have erm : meth = c.method := (congrArg (fun x => x.2.2) e).trans same
      have loc : f.statements[k]? = some s := List.mem_zipIdx_iff_getElem?.mp mem
      exact ⟨s,b,recv,sig,by simpa only [eki] using loc,
        by simpa only [ern,erm] using rr⟩
  · rw [ite_eq_right same] at te
    contradiction

theorem written_method_signatures {f : File} {c : Call} (sc : SyntaxScope f)
    {i : Nat} {n : String} (h : (i,n) ∈ methodRoles f c) : ResultSignatureAt f c i n := by
  obtain ⟨s,b,recv,sig,loc,hr⟩ := methodRole_written_row h
  exact actual_role_result_written sc loc hr

def uniqueWrittenRole (roles : List (Nat × String)) : Option (Nat × String) :=
  match roles with
  | [r] => some r
  | _ => none

theorem uniqueWrittenRole_iff (roles : List (Nat × String)) (r : Nat × String) :
    uniqueWrittenRole roles = some r ↔ roles = [r] := by
  cases roles with
  | nil => simp [uniqueWrittenRole]
  | cons head rest => cases rest <;> simp [uniqueWrittenRole]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Items576
