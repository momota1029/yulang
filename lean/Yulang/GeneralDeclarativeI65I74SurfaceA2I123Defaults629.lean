import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Registry629

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

theorem effective_body_iff (f : Source) (i ri : Nat) (r : Role629) (d : Impl629)
    (v : I122.BodyEvidence) :
    getBody f i ri r d = some v ↔ BodyWritten f i ri r d v := by
  by_cases ht : r.returns = "str"
  · cases hr : r.defaultBody with
    | none =>
      cases hi : d.body with
      | none => simp [getBody,ht,hr,hi,BodyWritten,DefaultString]
      | some kv =>
        obtain ⟨m,b⟩ := kv
        cases b <;> simp [getBody,ht,hr,hi,BodyWritten,DefaultString]
        case string s =>
          by_cases hm : m = r.method
          · subst m
            simp [getBody,ht,hr,hi,BodyWritten,DefaultString]
            cases v
            simp
            grind
          · simp [getBody,ht,hr,hi,BodyWritten,DefaultString,hm]
    | some kv =>
      obtain ⟨m,b⟩ := kv
      cases b
      case ctor n t => simp [getBody,ht,hr,BodyWritten,DefaultString]
      case string s =>
        by_cases hm : m = r.method
        · subst m
          cases hi : d.body with
          | none =>
            simp [getBody,ht,hr,hi,BodyWritten,DefaultString]
            cases v
            simp
            grind
          | some v' =>
            obtain ⟨n,b⟩ := v'
            cases b
            case ctor n1 n2 => simp [getBody,ht,hr,hi,BodyWritten,DefaultString]
            case string t =>
              by_cases hn : n = r.method
              · subst n
                simp [getBody,ht,hr,hi,BodyWritten,DefaultString]
                cases v
                simp
                grind
              · simp [getBody,ht,hr,hi,BodyWritten,DefaultString,hn]
        · simp [getBody,ht,hr,BodyWritten,DefaultString,hm]
  · simp [getBody,ht,BodyWritten]

theorem default_closed_iff (f : Source) (df : Option String) :
    df.elim true (fun n => (getEnum f n).isSome) = true ↔ DefaultClosed f df := by
  cases df with
  | none => simp [DefaultClosed]
  | some n =>
    cases hs : getEnum f n with
    | none =>
      simp [hs,DefaultClosed]
      intro t i hi
      rw [(enum_lookup_iff f n t i).mpr hi] at hs
      contradiction
    | some k =>
      obtain ⟨i,t⟩ := k
      simp [hs,DefaultClosed]
      exact ⟨t,i,(enum_lookup_iff f n t i).mp hs⟩

theorem explicit_body_never_uses_default {f : Source} {i ri : Nat} {r : Role629}
    {d : Impl629} {v : I122.BodyEvidence} (h : getBody f i ri r d = some v) (explicit : d.body.isSome) :
    v.origin.isDefault = false := by
  have ⟨_,_,alt⟩ := (effective_body_iff f i ri r d v).mp h
  rcases alt with ⟨_,q⟩ | ⟨a,_,_⟩
  · simp [q]
  · simp [a] at explicit

private theorem type_result (f : Source) (n : String) (o : I122.Origin)
    (v : I122.TypeEvidence) :
    (do let (i,t) ← getEnum f n; some (⟨n,t,i,o⟩ : I122.TypeEvidence)) = some v ↔
    v.nominal = n ∧ EnumWritten f n v.tag v.enumRow ∧ v.origin = o := by
  constructor
  · intro h
    obtain ⟨⟨i,t⟩,row,hcase⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj hcase
    exact ⟨rfl,(enum_lookup_iff f n t i).mp row,rfl⟩
  · rintro ⟨e,er,oo⟩
    cases v
    simp only at *
    subst_vars
    rw [(enum_lookup_iff _ _ _ _).mpr er]
    rfl

theorem effective_type_iff (f : Source) (i ri : Nat) (r : Role629) (d : Impl629) (n : String)
    (v : I122.TypeEvidence) :
    getType f i ri r d n = some v ↔ TypeWritten f i ri r d n v := by
  constructor
  · intro h
    unfold getType at h
    obtain ⟨⟨k,df⟩,member,tail⟩ := Option.bind_eq_some_iff.mp h
    have mw := (member_lookup_iff r n k df).mp member
    cases good : df.elim true (fun n => (getEnum f n).isSome) with
    | false => simp [good] at tail
    | true =>
      have cl := (default_closed_iff f df).mp good
      simp only [good,Bool.true_eq_false,ite_false] at tail
      cases outs : d.outputs with
      | nil =>
        rw [outs] at tail
        cases hdf : df with
        | none => simp [hdf] at tail
        | some ty =>
          simp only [hdf,Option.bind_eq_bind,Option.bind_some] at tail
          have ⟨vn,ve,vo⟩ := (type_result f ty _ v).mp tail
          refine ⟨⟨k,df,mw,cl,Or.inr ⟨outs,by simpa [vn] using hdf,?_⟩⟩,?_⟩
          · simpa [vn] using vo
          · simpa [vn] using ve
      | cons hd tl =>
        obtain ⟨m,rhs⟩ := hd
        cases tl with
        | cons nxt rest => simp [outs] at tail
        | nil =>
          cases rhs with
          | project x y => simp [outs] at tail
          | ordinary rhs =>
            cases rhs with
            | outVar x => simp [outs] at tail
            | named ty =>
              by_cases nm : m = n
              · subst m
                simp only [outs,bne_self_eq_false,Bool.false_eq_true,ite_false] at tail
                have ⟨vn,ve,vo⟩ := (type_result f ty _ v).mp tail
                refine ⟨⟨k,df,mw,cl,Or.inl ⟨by simpa [vn] using outs,?_⟩⟩,?_⟩
                · simpa [vn] using vo
                · simpa [vn] using ve
              · simp [outs,nm] at tail
  · rintro ⟨⟨k,df,mem,closed,alt⟩,enum⟩
    have rget := (member_lookup_iff r n k df).mpr mem
    have gok := (default_closed_iff f df).mpr closed
    rcases alt with ⟨outs,vo⟩ | ⟨outs,deflt,vo⟩
    · unfold getType
      simp only [rget,Option.bind_eq_bind,Option.bind_some,gok,Bool.true_eq_false,
        ite_false,outs,bne_self_eq_false,Bool.false_eq_true]
      exact (type_result f v.nominal _ v).mpr ⟨rfl,enum,vo⟩
    · unfold getType
      simp only [rget,Option.bind_eq_bind,Option.bind_some,gok,Bool.true_eq_false,
        ite_false,outs]
      rw [deflt]
      exact (type_result f v.nominal _ v).mpr ⟨rfl,enum,vo⟩

theorem explicit_type_never_uses_default {f : Source} {i ri : Nat} {r : Role629}
    {d : Impl629} {n : String} {v : I122.TypeEvidence} (h : getType f i ri r d n = some v)
    (explicit : d.outputs ≠ []) : v.origin.isDefault = false := by
  obtain ⟨⟨_,_,_,_,mode⟩,_⟩ := (effective_type_iff f i ri r d n v).mp h
  rcases mode with ⟨_,q⟩ | ⟨a,_,_⟩
  · simp [q]
  · exact False.elim (explicit a)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
