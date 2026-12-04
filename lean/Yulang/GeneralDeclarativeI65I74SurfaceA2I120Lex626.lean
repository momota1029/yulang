import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Goal626

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
namespace I120

theorem identified_is_lex626 {s a : String} (h : ident s = some a) :
    identifier a = true := by
  unfold ident at h
  split at h <;> simp_all

private theorem parsed_rhs_lex626 {s : String} {r : Rhs} (h : parseRhs s = some r) :
    r.names = true := by
  unfold parseRhs at h
  split at h <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  all_goals
    obtain ⟨v,hv,eq⟩ := h
    cases eq
    exact identified_is_lex626 hv

private theorem parsed_body_lex626 {s : String} {b : Body} (h : parseBody s = some b) :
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
    simp [names,identified_is_lex626 hn,identified_is_lex626 hm]

private theorem parsed_clause_lex626 {s : String} {w : Clause} (h : parseClause s = some w) :
    w.lexical = true := by
  unfold parseClause at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨x,_⟩,_,⟨r,_⟩,_,⟨o,_⟩,_,x',hx,r',hr,o',ho,e,he,eq⟩ := h
  cases eq
  simp [Clause.lexical,names,identified_is_lex626 hx,identified_is_lex626 hr,
    identified_is_lex626 ho,parsed_rhs_lex626 he]

private theorem parsed_head_lex626 {s : String} {h : Head} (hp : parseHead s = some h) :
    (match h with | .named n | .listVar n => identifier n) = true := by
  unfold parseHead at hp
  split at hp <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hp
  all_goals
    obtain ⟨a,ha,eq⟩ := hp
    cases eq
    exact identified_is_lex626 ha

private theorem parsed_receiver_lex626 {s : String} {v : Receiver} (h : parseReceiver s = some v) :
    (match v with | .singleton n t => names [n,t] | .bound n => identifier n) = true := by
  unfold parseReceiver at h
  split at h
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨n,t⟩,_,n',hn,t',ht,eq⟩ := h
    cases eq
    simp [names,identified_is_lex626 hn,identified_is_lex626 ht]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨n,hn,eq⟩ := h
    cases eq
    exact identified_is_lex626 hn

private theorem parsed_call_lex626 {s : String} {r : Row} (h : parseCall s = some r) :
    Row.lexical r = true := by
  unfold parseCall at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨n,r⟩,_,⟨a,m⟩,_,n',hn,v,hv,m',hm,eq⟩ := h
  cases eq
  have vr := parsed_receiver_lex626 hv
  cases v <;> simp_all [Row.lexical,names,identified_is_lex626 hn,identified_is_lex626 hm]


private theorem mapM_lex626 {A B : Type} {p : A → Option B} {ok : B → Bool}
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

private theorem parsed_role_lex626 {s : String} {ls : List String} {r : Row}
    (h : parseRole s ls = some r) : Row.lexical r = true := by
  unfold parseRole at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,name,hn,h⟩ := h
  split at h
  · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨m,t⟩,_,meth,hm,result,ht,eq⟩ := h
    cases eq
    simp [Row.lexical,names,identified_is_lex626 hn,identified_is_lex626 hm,identified_is_lex626 ht]
  · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,a,ha,_,_,⟨m,t⟩,_,meth,hm,result,ht,eq⟩ := h
    cases eq
    simp [Row.lexical,names,identified_is_lex626 hn,identified_is_lex626 ha,
      identified_is_lex626 hm,identified_is_lex626 ht]
  · contradiction

private theorem parsed_impl_lex626 {s : String} {ls : List String} {r : Row}
    (h : parseImpl s ls = some r) : Row.lexical r = true := by
  unfold parseImpl at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,rn,hr,_,_,head,hh,h⟩ := h
  split at h
  · contradiction
  · rename_i hsize
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨cs,hcs,h⟩ := h
    have ⟨hcslen,hcslex⟩ := mapM_lex626 (@parsed_clause_lex626) hcs
    have hlen : cs.length ≤ 2 := by omega
    have hhh := parsed_head_lex626 hh
    split at h
    · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,⟨m,b⟩,_,meth,hm,body,hb,eq⟩ := h
      cases eq
      have hbb := parsed_body_lex626 hb
      cases head <;> cases body <;> simp_all [Row.lexical,names,identified_is_lex626 hr,identified_is_lex626 hm]
    · simp only [Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,⟨k,v⟩,_,key,hkey,value,hv,_,_,⟨m,b⟩,_,meth,hm,body,hb,eq⟩ := h
      cases eq
      have hbb := parsed_body_lex626 hb
      have hvv := parsed_rhs_lex626 hv
      cases head <;> cases body <;> simp_all [Row.lexical,names,identified_is_lex626 hr,identified_is_lex626 hm,
        identified_is_lex626 hkey]
    · contradiction

private theorem parsed_block_lex626 {s : String} {rs : List Row}
    (h : parseBlock s = some rs) : rs.all Row.lexical = true := by
  unfold parseBlock at h
  split at h
  · contradiction
  · split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨r,hr,eq⟩ := h
      cases eq
      simp [parsed_role_lex626 hr]
    · split at h
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨r,hr,eq⟩ := h
        cases eq
        simp [parsed_impl_lex626 hr]
      · split at h
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨_,_,⟨a,b⟩,_,n,hn,t,ht,eq⟩ := h
          cases eq
          simp [Row.lexical,names,identified_is_lex626 hn,identified_is_lex626 ht]
        · split at h
          · exact (mapM_lex626 (@parsed_call_lex626) h).2
          · contradiction

theorem decoder_produces_lexical_file626 {bytes : ByteArray} {f : File}
    (h : decode bytes = some f) : f.all Row.lexical = true := by
  unfold decode at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,blocks,hblocks,h⟩ := h
  split at h
  · cases h
    have ok := (mapM_lex626 (@parsed_block_lex626) hblocks).2
    rw [List.all_eq_true] at ok ⊢
    intro row hrow
    obtain ⟨block,hb,hr⟩ := List.mem_flatten.mp hrow
    exact List.all_eq_true.mp (ok block hb) row hr
  · contradiction

end I120
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
