import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Source627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Lex626

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

/-! The declaration/call facts below are the local proof of lexical
inversion for the unchanged C622 row parser (as in the private helpers
in C626). I-121 only adds the two following located syntax forms.
No previous theorem/definition is edited or weakened. -/

private theorem parsed_rhs_lex627 {s : String} {r : Rhs} (h : parseRhs s = some r) :
    r.names = true := by
  unfold parseRhs at h
  split at h <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  all_goals
    obtain ⟨v,hv,eq⟩ := h
    cases eq
    exact I120.identified_is_lex626 hv

private theorem parsed_body_lex627 {s : String} {b : Body} (h : parseBody s = some b) :
    (match b with
     | .string v => v.toList.all (fun c => c != '"' && c != '\\' && c != '\n')
     | .ctor n t => names [n,t]) = true := by
  unfold parseBody at h
  split at h
  · split at h
    · rename_i yes
      cases h
      exact yes
    · contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨s,t⟩,_,⟨n,hn,m,hm,eq⟩⟩ := h
    cases eq
    simp [names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm]

private theorem parsed_clause_lex627 {s : String} {w : Clause} (h : parseClause s = some w) :
    w.lexical = true := by
  unfold parseClause at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨x,_⟩,_,⟨r,_⟩,_,⟨o,_⟩,_,x',hx,r',hr,o',ho,e,he,eq⟩ := h
  cases eq
  simp [Clause.lexical,names,I120.identified_is_lex626 hx,I120.identified_is_lex626 hr,
    I120.identified_is_lex626 ho,parsed_rhs_lex627 he]

private theorem parsed_head_lex627 {s : String} {h : Head} (hp : parseHead s = some h) :
    (match h with | .named n | .listVar n => identifier n) = true := by
  unfold parseHead at hp
  split at hp <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hp
  all_goals
    obtain ⟨a,ha,eq⟩ := hp
    cases eq
    exact I120.identified_is_lex626 ha

private theorem parsed_receiver_lex627 {s : String} {v : Receiver} (h : parseReceiver s = some v) :
    (match v with | .singleton n t => names [n,t] | .bound n => identifier n) = true := by
  unfold parseReceiver at h
  split at h
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨n,t⟩,_,n',hn,t',ht,eq⟩ := h
    cases eq
    simp [names,I120.identified_is_lex626 hn,I120.identified_is_lex626 ht]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨n,hn,eq⟩ := h
    cases eq
    exact I120.identified_is_lex626 hn

private theorem parsed_call_lex627 {s : String} {r : Row} (h : parseCall s = some r) :
    Row.lexical r = true := by
  unfold parseCall at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨n,r⟩,_,⟨a,m⟩,_,n',hn,v,hv,m',hm,eq⟩ := h
  cases eq
  have vr := parsed_receiver_lex627 hv
  cases v <;> simp_all [Row.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm]


private theorem mapM_lex627 {A B : Type} {p : A → Option B} {ok : B → Bool}
    (sound : ∀ {a b}, p a = some b → ok b = true)
    {xs : List A} {ys : List B} (h : xs.mapM p = some ys) :
    ys.length = xs.length ∧ ys.all ok = true := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at h
    cases h
    exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,tail,ht,eq⟩ := h
    cases eq
    obtain ⟨hlen,hall⟩ := ih ht
    simp [hlen,hall,sound hb]

private theorem parsed_role_lex627 {s : String} {ls : List String} {r : Row}
    (h : parseRole s ls = some r) : Row.lexical r = true := by
  unfold parseRole at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,name,hn,h⟩ := h
  split at h
  · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨m,t⟩,_,meth,hm,result,ht,eq⟩ := h
    cases eq
    simp [Row.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm,I120.identified_is_lex626 ht]
  · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,a,ha,_,_,⟨m,t⟩,_,meth,hm,result,ht,eq⟩ := h
    cases eq
    simp [Row.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 ha,
      I120.identified_is_lex626 hm,I120.identified_is_lex626 ht]
  · contradiction

private theorem parsed_impl_lex627 {s : String} {ls : List String} {r : Row}
    (h : parseImpl s ls = some r) : Row.lexical r = true := by
  unfold parseImpl at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,rn,hr,_,_,head,hh,h⟩ := h
  split at h
  · contradiction
  · rename_i hsize
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨cs,hcs,h⟩ := h
    have ⟨hcslen,hcslex⟩ := mapM_lex627 (@parsed_clause_lex627) hcs
    have hlen : cs.length ≤ 2 := by omega
    have hhh := parsed_head_lex627 hh
    split at h
    · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,⟨m,b⟩,_,meth,hm,body,hb,eq⟩ := h
      cases eq
      have hbb := parsed_body_lex627 hb
      cases head <;> cases body <;> simp_all [Row.lexical,names,I120.identified_is_lex626 hr,I120.identified_is_lex626 hm]
    · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,⟨k,v⟩,_,key,hkey,value,hv,_,_,⟨m,b⟩,_,meth,hm,body,hb,eq⟩ := h
      cases eq
      have hbb := parsed_body_lex627 hb
      have hvv := parsed_rhs_lex627 hv
      cases head <;> cases body <;> simp_all [Row.lexical,names,I120.identified_is_lex626 hr,I120.identified_is_lex626 hm,
        I120.identified_is_lex626 hkey]
    · contradiction

private theorem parsed_block_lex627 {s : String} {rs : List Row}
    (h : parseBlock s = some rs) : rs.all Row.lexical = true := by
  unfold parseBlock at h
  split at h
  · contradiction
  · split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨r,hr,eq⟩ := h
      cases eq
      simp [parsed_role_lex627 hr]
    · split at h
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨r,hr,eq⟩ := h
        cases eq
        simp [parsed_impl_lex627 hr]
      · split at h
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨_,_,⟨a,b⟩,_,n,hn,t,ht,eq⟩ := h
          cases eq
          simp [Row.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 ht]
        · split at h
          · exact (mapM_lex627 (@parsed_call_lex627) h).2
          · contradiction

private theorem parsed_declaration_legal627 {s : String} {r : Row}
    (h : parseDecl s = some r) : sourceDecl r = true ∧ r.lexical = true := by
  unfold parseDecl at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨rows,got,rest⟩ := h
  split at rest
  · rename_i row shape
    split at rest
    · rename_i dec
      have eq := Option.some.inj rest
      subst r
      have lex := parsed_block_lex627 got
      exact ⟨dec,by simpa using lex⟩
    · contradiction
  · contradiction

private theorem parsed_rec_lex627 {s : String} {a : Rec}
    (h : parseRec s = some a) : a.lexical = true := by
  unfold parseRec at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,n,hn,p,hp,t,ht,
    f,hf,c,hc,x,hx,done⟩ := h
  have eq : (⟨n,p,t,f,c,x⟩ : Rec) = a := Option.some.inj done
  subst a
  simp [Rec.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hp,
    I120.identified_is_lex626 ht,I120.identified_is_lex626 hf,
    I120.identified_is_lex626 hc,I120.identified_is_lex626 hx]

private theorem parsed_demand_lex627 {s : String} {a : DemandCall}
    (h : parseDemandCall s = some a) : a.lexical = true := by
  unfold parseDemandCall at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,b,hb,f,hf,x,hx,m,hm,done⟩ := h
  have eq : (⟨b,f,x,m⟩ : DemandCall) = a := Option.some.inj done
  subst a
  simp [DemandCall.lexical,names,I120.identified_is_lex626 hb,I120.identified_is_lex626 hf,
    I120.identified_is_lex626 hx,I120.identified_is_lex626 hm]

set_option maxHeartbeats 1300000 in
theorem decoded_document_uses_actual_canonical_bytes {bytes : ByteArray} {f : Document}
    (h : decodeDocument bytes = some f) : Canonical bytes f.consumerRow f := by
  unfold decodeDocument at h
  obtain ⟨text,ht,rest⟩ := Option.bind_eq_some_iff.mp h
  have byteEq : text.toUTF8 = bytes := by
    unfold String.fromUTF8? at ht
    split at ht
    · cases ht
      rfl
    · contradiction
  obtain ⟨body,_,h⟩ := Option.bind_eq_some_iff.mp rest
  split at h
  · rename_i calls recString declStrings rest
    obtain ⟨decls,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i a b splitCalls
      obtain ⟨recRow,hr,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i call pRow
        obtain ⟨d,dd,h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · rename_i spell
          have eq := Option.some.inj h
          subst f
          exact ⟨byteEq.symm.trans (congrArg String.toUTF8 (beq_iff_eq.mp spell).symm),rfl,
            (mapM_lex627 (fun a => (parsed_declaration_legal627 a).1) hd).2,
            (mapM_lex627 (fun a => (parsed_declaration_legal627 a).2) hd).2,
            parsed_rec_lex627 hr,parsed_call_lex627 hp,parsed_demand_lex627 dd⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
