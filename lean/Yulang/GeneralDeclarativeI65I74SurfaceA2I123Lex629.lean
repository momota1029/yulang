import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Source629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Lex626

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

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

private theorem parsed_rec_lex627 {s : String} {a : I121.Rec}
    (h : I121.parseRec s = some a) : a.lexical = true := by
  unfold I121.parseRec at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,n,hn,p,hp,t,ht,
    f,hf,c,hc,x,hx,done⟩ := h
  have eq : (⟨n,p,t,f,c,x⟩ : I121.Rec) = a := Option.some.inj done
  subst a
  simp [I121.Rec.lexical,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hp,
    I120.identified_is_lex626 ht,I120.identified_is_lex626 hf,
    I120.identified_is_lex626 hc,I120.identified_is_lex626 hx]

private theorem parsed_demand_lex627 {s : String} {a : I121.DemandCall}
    (h : I121.parseDemandCall s = some a) : a.lexical = true := by
  unfold I121.parseDemandCall at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,b,hb,f,hf,x,hx,m,hm,done⟩ := h
  have eq : (⟨b,f,x,m⟩ : I121.DemandCall) = a := Option.some.inj done
  subst a
  simp [I121.DemandCall.lexical,names,I120.identified_is_lex626 hb,I120.identified_is_lex626 hf,
    I120.identified_is_lex626 hx,I120.identified_is_lex626 hm]

set_option maxHeartbeats 1300000 in
private theorem body_field_lex {s : String} {p : String × Body} (h : parseBody629 s = some p) :
    bodyFieldLex p = true := by
  unfold parseBody629 at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,b⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  have eq : (m,v) = p := Option.some.inj h
  subst p
  simp only [bodyFieldLex,I120.identified_is_lex626 hm,Bool.true_and]
  cases v <;> exact parsed_body_lex627 hv

private theorem type_role_lex {s : String} {p : String × Option String}
    (h : I122.parseRoleAssoc s = some p) :
    (identifier p.1 && p.2.elim true identifier) = true := by
  unfold I122.parseRoleAssoc at h
  obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨n,hn,ret⟩ := Option.bind_eq_some_iff.mp h
    have eq : (n,none) = p := Option.some.inj ret
    subst p
    simp [I120.identified_is_lex626 hn]
  · obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,ret⟩ := Option.bind_eq_some_iff.mp h
    have eq : (n,some t) = p := Option.some.inj ret
    subst p
    simp [I120.identified_is_lex626 hn,I120.identified_is_lex626 ht]
  · contradiction

private theorem scope_lex {s : String} {p : Scope} (h : parseScope629 s = some p) :
    scopeLex p = true := by
  unfold parseScope629 at h
  split at h
  · obtain ⟨w,wr,ret⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj ret
    have lex := parsed_clause_lex627 wr
    cases he : w.expectation <;> simp_all [scopeLex,Clause.lexical,names,and_assoc,rhsLex,Rhs.names]
  · obtain ⟨⟨a,b⟩,w,ret⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj ret
    unfold I122.parseScope at w
    obtain ⟨x,_,w⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨⟨an,bn⟩,_,w⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨a',ha,tail⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨b',hb,tail⟩ := Option.bind_eq_some_iff.mp tail
    have eq := Option.some.inj tail
    cases eq
    simp [scopeLex,names,I120.identified_is_lex626 ha,I120.identified_is_lex626 hb]

private theorem projected_names {s : String} {b m : String}
    (h : I122.parseTy s = some (.listProj b m)) : names [b,m] = true := by
  unfold I122.parseTy at h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨i,j⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    have eq := I122.TyRhs.listProj.inj (Option.some.inj h)
    obtain ⟨rfl,rfl⟩ := eq
    simp [names,I120.identified_is_lex626 ha,I120.identified_is_lex626 hc]
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    simp [Option.pure_def] at h

private theorem out_lex {s : String} {p : String × Rhs629}
    (h : parseOut s = some p) : outLex p = true := by
  unfold parseOut at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n,x⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  have ml := I120.identified_is_lex626 hm
  split at h
  · obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    cases k
    case named => simp at h
    case listProj a b =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
      have eq : (m,.project a b) = p := Option.some.inj h
      subst p
      simp [outLex,ml,projected_names hk]
  · obtain ⟨y,o,ret⟩ := Option.bind_eq_some_iff.mp h
    cases e : parseRhs x with
    | none => simp [e] at o
    | some z =>
      simp only [e,Option.map_some,Option.some.injEq] at o
      subst y
      have eq : (m,.ordinary z) = p := Option.some.inj ret
      subst p
      simp only [outLex,ml,Bool.true_and]
      cases z <;> exact parsed_rhs_lex627 e

private theorem optional_body_lex {a : List String} {p : Option (String × Body)}
    (h : (match a with
      | [] => some none
      | [s] => (parseBody629 s).map some
      | _ => none) = some p) : p.elim true bodyFieldLex = true := by
  cases a with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons hd tl =>
    cases tl with
    | cons => contradiction
    | nil =>
      cases e : parseBody629 hd with
      | none => simp [e] at h
      | some row =>
        have he : some row = p := by simpa [e] using h
        subst p
        exact body_field_lex e

private theorem role_lex {s : String} {xs : List String} {r : Role629}
    (h : parseRole629 s xs = some r) : declLex (.role r) = true := by
  unfold parseRole629 at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts,tsRead,h⟩ := Option.bind_eq_some_iff.mp h
  have tl := (mapM_lex627 (fun a => type_role_lex a) tsRead).2
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a,b⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp only [Option.bind_eq_bind,Option.bind_some] at h
      obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
      have eq : (⟨n,ts,m,t,none⟩ : Role629) = r := Option.some.inj h
      subst r
      simp [declLex,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm,
        I120.identified_is_lex626 ht,tl]
    · obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨body,hp,eq⟩ := Option.map_eq_some_iff.mp hu
      subst u
      obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
      have eq : (⟨n,ts,m,t,some body⟩ : Role629) = r := Option.some.inj h
      subst r
      simp [declLex,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm,
        I120.identified_is_lex626 ht,tl,body_field_lex hp]
    · simp at h
  · contradiction

private theorem impl_lex {s : String} {xs : List String} {d : Impl629}
    (h : parseImpl629 s xs = some d) : declLex (.impl d) = true := by
  unfold parseImpl629 at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨head,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sc,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os,ho,h⟩ := Option.bind_eq_some_iff.mp h
  have headL := parsed_head_lex627 hh
  have sle := (mapM_lex627 (fun a => scope_lex a) hs).2
  have ole := (mapM_lex627 (fun a => out_lex a) ho).2
  have mk (bd : Option (String × Body)) (b : bd.elim true bodyFieldLex = true) :
      declLex (.impl ⟨r,head,sc,os,bd⟩) = true := by
    cases head <;> simp [declLex,names,I120.identified_is_lex626 hr,headL,sle,ole,b]
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
    have e : (⟨r,head,sc,os,none⟩ : Impl629) = d := Option.some.inj h
    subst d
    exact mk none rfl
  · rename_i ln _
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    cases e : parseBody629 ln with
    | none => simp [e] at hu
    | some body =>
      have eq : some body = u := by simpa [e] using hu
      subst u
      have e2 : (⟨r,head,sc,os,some body⟩ : Impl629) = d := Option.some.inj h
      subst d
      exact mk (some body) (body_field_lex e)
  · simp at h

private theorem decl_lex {s : String} {d : Decl629}
    (h : parseDecl629 s = some d) : declLex d = true := by
  unfold parseDecl629 at h
  split at h
  · split at h
    · obtain ⟨r,hr,ret⟩ := Option.map_eq_some_iff.mp h
      subst d
      exact role_lex hr
    · split at h
      · obtain ⟨i,hi,ret⟩ := Option.map_eq_some_iff.mp h
        subst d
        exact impl_lex hi
      · obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
        cases q <;> try contradiction
        case enum n t =>
          obtain rfl := Option.some.inj h
          unfold I122.parseDecl at hq
          split at hq
          · split at hq
            · obtain ⟨_,_,z⟩ := Option.bind_eq_some_iff.mp hq; simp [Option.pure_def] at z
            · split at hq
              · obtain ⟨_,_,z⟩ := Option.bind_eq_some_iff.mp hq; simp [Option.pure_def] at z
              · split at hq
                · obtain ⟨_,_,hq⟩ := Option.bind_eq_some_iff.mp hq
                  obtain ⟨⟨_,_⟩,_,hq⟩ := Option.bind_eq_some_iff.mp hq
                  obtain ⟨vn,hn,hq⟩ := Option.bind_eq_some_iff.mp hq
                  obtain ⟨vt,ht,hq⟩ := Option.bind_eq_some_iff.mp hq
                  have ij := I122.Decl.enum.inj (Option.some.inj hq)
                  obtain ⟨rfl,rfl⟩ := ij
                  simp [declLex,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 ht]
                · contradiction
          · contradiction
  · contradiction

theorem decoded_source_is_canonical {bytes : ByteArray} {f : Source}
    (h : decode bytes = some f) : Canonical bytes f.consumerRow f := by
  unfold decode at h
  obtain ⟨text,ht,h⟩ := Option.bind_eq_some_iff.mp h
  have byteEq : text.toUTF8 = bytes := by
    unfold String.fromUTF8? at ht
    split at ht
    · cases ht; rfl
    · contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨ds,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨rec,hr,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨producer,hp,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨consumer,hc,h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · rename_i spell
          have eq := Option.some.inj h
          subst f
          exact ⟨byteEq.symm.trans (congrArg String.toUTF8 (beq_iff_eq.mp spell)),rfl,
            (mapM_lex627 (fun a => decl_lex a) hd).2,
            parsed_rec_lex627 hr,parsed_call_lex627 hp,parsed_demand_lex627 hc⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
