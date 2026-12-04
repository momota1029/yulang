import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Source628
import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Lex626

set_option maxHeartbeats 3000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

private theorem parsed_head_lex628 {s : String} {h : Head} (hp : parseHead s = some h) :
    (match h with | .named n | .listVar n => identifier n) = true := by
  unfold parseHead at hp
  split at hp <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hp
  all_goals
    obtain ⟨a,ha,eq⟩ := hp
    cases eq
    exact I120.identified_is_lex626 ha

private theorem parsed_receiver_lex628 {s : String} {v : Receiver} (h : parseReceiver s = some v) :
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

private theorem parsed_call_lex628 {s : String} {r : Row} (h : parseCall s = some r) :
    Row.lexical r = true := by
  unfold parseCall at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨n,r⟩,_,⟨a,m⟩,_,n',hn,v,hv,m',hm,eq⟩ := h
  cases eq
  have vr := parsed_receiver_lex628 hv
  cases v <;> simp_all [Row.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm]


private theorem parsed_ty_lex {s : String} {a : TyRhs} (h : parseTy s = some a) :
    a.lexical = true := by
  unfold parseTy at h
  split at h <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  · obtain ⟨_,_,⟨_,_⟩,_,n,hn,m,hm,eq⟩ := h
    cases eq
    simp [TyRhs.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm]
  · obtain ⟨_,rn,eq⟩ := h
    cases eq
    exact I120.identified_is_lex626 rn

private theorem parsed_string_contents_lex {s text : String} (h : parseBody s = some (.string text)) :
    (MethodBody.literal text).lexical = true := by
  unfold parseBody at h
  split at h
  · split at h
    · rename_i yes
      cases h
      exact yes
    · contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,_⟩,_,n,_,t,_,eq⟩ := h
    have bad : Body.ctor n t = Body.string text := Option.some.inj eq
    contradiction

private theorem parsed_body_lex {s : String} {a : MethodBody} (h : parseMethodBody s = some a) :
    a.lexical = true := by
  unfold parseMethodBody at h
  split at h <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  · obtain ⟨_,_,⟨_,_⟩,_,n,hn,m,hm,eq⟩ := h
    cases eq
    simp [MethodBody.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm]
  · obtain ⟨b,hb,q⟩ := h
    cases b with
    | ctor _ _ => contradiction
    | string text =>
      cases q
      exact parsed_string_contents_lex hb

private theorem scope_parse_lex {s : String} {p : String × String} (h : parseScope s = some p) :
    names [p.1,p.2] = true := by
  unfold parseScope at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,a,ha,b,hb,eq⟩ := h
  cases eq
  simp [names,I120.identified_is_lex626 ha,I120.identified_is_lex626 hb]

private theorem assoc_parse_lex {s : String} {p : String × TyRhs} (h : parseAssoc s = some p) :
    (identifier p.1 && p.2.lexical) = true := by
  unfold parseAssoc at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,a,ha,b,hb,eq⟩ := h
  cases eq
  simp [I120.identified_is_lex626 ha,parsed_ty_lex hb]

private theorem m_parse_lex {s : String} {p : String × MethodBody} (h : parseMethod s = some p) :
    (identifier p.1 && p.2.lexical) = true := by
  unfold parseMethod at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,a,ha,b,hb,eq⟩ := h
  cases eq
  simp [I120.identified_is_lex626 ha,parsed_body_lex hb]

private theorem role_assoc_parse_lex {s : String} {p : String × Option String}
    (h : parseRoleAssoc s = some p) :
    (identifier p.1 && p.2.elim true identifier) = true := by
  unfold parseRoleAssoc at h
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨n,hn,eq⟩ := h
    cases eq
    simp [I120.identified_is_lex626 hn]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨n,hn,t,ht,eq⟩ := h
    cases eq
    simp [I120.identified_is_lex626 hn,I120.identified_is_lex626 ht]
  · contradiction

private theorem optional_line_lex {A : Type} {pre : String} {parse : String → Option A}
    {isLex : A → Bool} (sound : ∀ {s a}, parse s = some a → isLex a = true)
    {xs ys : List String} {o : Option A} (h : optionalLine pre parse xs = some (o,ys)) :
    o.elim true isLex = true := by
  cases xs with
  | nil =>
    have eq := (Prod.mk.inj (Option.some.inj h)).1
    cases eq
    rfl
  | cons x xs =>
    change (if x.startsWith pre then (do
      let a ← parse x
      some (some a,xs)) else some (none,x::xs)) = some (o,ys) at h
    split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨b,readout,rest⟩ := h
      have eq : some b = o := (Prod.mk.inj (Option.some.inj rest)).1
      subst o
      exact sound readout
    · have eq : none = o := (Prod.mk.inj (Option.some.inj h)).1
      subst o
      rfl

private theorem parsed_new_role_lex {s : String} {xs : List String} {d : RoleDecl}
    (h : parseNewRole s xs = some d) : d.lexical = true := by
  unfold parseNewRole at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,n,hn,⟨a,tail⟩,atA,rest⟩ := h
  split at rest
  · simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,⟨_,_⟩,_,⟨b,_⟩,atB,more⟩ := rest
    split at more
    · contradiction
    · simp only [Option.bind_eq_some_iff] at more
      obtain ⟨m,hm,t,ht,eq⟩ := more
      cases eq
      have aa := optional_line_lex (@role_assoc_parse_lex) atA
      have bb := optional_line_lex (@m_parse_lex) atB
      simp [RoleDecl.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm,
        I120.identified_is_lex626 ht,aa,bb]
  · contradiction

private theorem parsed_new_impl_lex {s : String} {xs : List String} {d : ImplDecl}
    (h : parseNewImpl s xs = some d) : d.lexical = true := by
  unfold parseNewImpl at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,hd,hHd,⟨a,_⟩,atA,⟨b,_⟩,atB,⟨c,_⟩,atC,rest⟩ := h
  split at rest
  · contradiction
  · simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨n,hn,eq⟩ := rest
    cases eq
    have aa := optional_line_lex (@scope_parse_lex) atA
    have bb := optional_line_lex (@assoc_parse_lex) atB
    have cc := optional_line_lex (@m_parse_lex) atC
    have hhh := parsed_head_lex628 hHd
    cases hd <;> simp_all [ImplDecl.lexical,names,I120.identified_is_lex626 hn]

private theorem new_decl_lex {s : String} {d : Decl} (h : parseDecl s = some d) :
    d.lexical = true := by
  unfold parseDecl at h
  split at h
  · split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨x,pr,eq⟩ := h
      cases eq
      exact parsed_new_role_lex pr
    · split at h
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨x,pr,eq⟩ := h
        cases eq
        exact parsed_new_impl_lex pr
      · split at h
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨_,_,⟨_,_⟩,_,n,hn,t,ht,eq⟩ := h
          cases eq
          simp [Decl.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 ht]
        · contradiction
  · contradiction

private theorem mapM_new_decl_lex {lines : List String} {ds : List Decl}
    (h : lines.mapM parseDecl = some ds) : ds.all Decl.lexical = true := by
  induction lines generalizing ds with
  | nil =>
    have eq : ([] : List Decl) = ds := Option.some.inj h
    subst ds
    rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,tail,ht,q⟩ := h
    have eq : b::tail = ds := Option.some.inj q
    subst ds
    simp [new_decl_lex hb,ih ht]

theorem decoded_is_canonical {bytes : ByteArray} {f : Document}
    (h : I122.decode bytes = some f) : Canonical bytes f.consumerAt f := by
  unfold I122.decode at h
  obtain ⟨text,ht,h⟩ := Option.bind_eq_some_iff.mp h
  have byteEq : text.toUTF8 = bytes := by
    unfold String.fromUTF8? at ht
    split at ht
    · cases ht
      rfl
    · contradiction
  obtain ⟨body,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨decls,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · dsimp only at h
          split at h
          · rename_i spell
            have eq := Option.some.inj h
            subst f
            exact ⟨byteEq.symm.trans (congrArg String.toUTF8 (beq_iff_eq.mp spell).symm),rfl,
              mapM_new_decl_lex hd,parsed_call_lex628 hp,parsed_call_lex628 hq⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
