import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialFileIngress632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Lex629

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 7000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

private def trialPatAux633 : Nat → String → Option Pat := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I124MultiFirstFieldTrial631" "readFirstFieldAux"

private theorem aux_steps633 (fuel : Nat) (text : String) :
    trialPatAux633 (fuel+1) text = (do
      if text.startsWith "(list " then
        return .list (← trialPatAux633 fuel (← unframe text "(list " ")"))
      else if text.startsWith "({" then
        let (n,v) ← splitFirst (← unframe text "({" "})") ": "
        return .record (← ident n) (← trialPatAux633 fuel v)
      else if text.startsWith "'" then
        return .var (← ident (← unframe text "'" ""))
      else return .nominal (← ident text)) := rfl

private theorem parsed_aux_lex633 (fuel : Nat) {t : String} {p : Pat}
    (h : trialPatAux633 fuel t = some p) : p.lex = true := by
  induction fuel generalizing t p with
  | zero => contradiction
  | succ k ih =>
    rw [aux_steps633] at h
    split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨u,_,v,vr,eq⟩ := h
      cases eq
      simpa only [Pat.lex] using ih vr
    · split at h
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,⟨n,u⟩,_,name,hn,v,hv,eq⟩ := h
        cases eq
        simp [Pat.lex,I120.identified_is_lex626 hn,ih hv]
      · split at h
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
          obtain ⟨_,_,v,hr,eq⟩ := h
          cases eq
          exact I120.identified_is_lex626 hr
        · obtain ⟨v,hr,eq⟩ := Option.bind_eq_some_iff.mp h
          cases eq
          exact I120.identified_is_lex626 hr

/-- Soundness of the actual nested field reader: every produced pattern
has only lexical identifiers at the original leaves and field names. -/
theorem trial_pattern_is_lexical633 {t : String} {p : Pat}
    (h : readFirstFieldTrial t = some p) : p.lex = true :=
  parsed_aux_lex633 (t.utf8ByteSize+1) h

theorem mapM_lexical633 {A B : Type} {read : A → Option B} {ok : B → Bool}
    (localSound : ∀ a b,read a = some b → ok b = true)
    {xs : List A} {ys : List B} (h : xs.mapM read = some ys) : ys.all ok = true := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at h
    cases h
    rfl
  | cons u us ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,readV,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs,readVs,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp [localSound _ _ readV,ih readVs]

private theorem trial_heads_lex633 {s : String} {ps : List Pat}
    (h : fixedTrialHeadReader632 s = some ps) : ps.all Pat.lex = true := by
  rw [fixed_trial_head_reader_steps632] at h
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
  exact mapM_lexical633 (fun _ _ ok => trial_pattern_is_lexical633 ok) e

private theorem old_rhs_lex633 : ∀ {s : String} {r : Rhs}, parseRhs s = some r → r.names = true := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Lex629" "parsed_rhs_lex627"

private theorem old_literal_lex633 : ∀ {s : String} {b : Body} (_h : parseBody s = some b),
    (match b with
     | .string v => v.toList.all (fun c => c != '"' && c != '\\' && c != '\n')
     | .ctor n t => names [n,t]) = true := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Lex629" "parsed_body_lex627"

private theorem body_read_steps633 (s : String) :
    fixedTrialBodyReader632 s = (do
      let (n,b) ← splitFirst (← unframe s "    our x." "") " y = "
      return (← ident n,← parseBody b)) := rfl

private theorem trial_body_lex633 {s : String} {v : String × Body}
    (h : fixedTrialBodyReader632 s = some v) : bodyFieldLex v = true := by
  rw [body_read_steps633] at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨n,b⟩,_,nn,hn,bb,hb,h⟩ := h
  cases h
  simp only [bodyFieldLex,I120.identified_is_lex626 hn,Bool.true_and]
  cases bb <;> exact old_literal_lex633 hb

private theorem trial_where_lex633 {s : String} {w : Where2}
    (h : parseWhereTrial s = some w) :
    (identifier w.role && w.args.all Pat.lex &&
      w.named.elim true (fun (n,r) => identifier n && rhsLex r)) = true := by
  unfold parseWhereTrial at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨r,ps⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind,Option.bind_some] at h
    obtain ⟨args,ha,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp [I120.identified_is_lex626 hn,mapM_lexical633 (fun _ _ e => trial_pattern_is_lexical633 e) ha]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.bind_some] at h
    obtain ⟨⟨nm,rhs⟩,_,name,na,term,te,args,ha,eq⟩ := h
    cases eq
    have re : rhsLex term = true := by cases term <;> exact old_rhs_lex633 te
    simp [I120.identified_is_lex626 hn,I120.identified_is_lex626 na,re,
      mapM_lexical633 (fun _ _ e => trial_pattern_is_lexical633 e) ha]
  · contradiction

private theorem old_out_lex633 : ∀ {s : String} {p : String × Rhs629},
    parseOut s = some p → outLex p = true := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Lex629" "out_lex"

/-- Lexical obligations for each component of the actual trial impl parser,
including the original ordinary input list and a separately named equality. -/
theorem trial_impl_is_lexical633 {s : String} {lines : List String} {d : Impl2}
    (h : parseImplTrial s lines = some d) : (Row2.impl d).lex = true := by
  change (do
    let (n,p) ← splitFirst (← unframe s "impl " (if lines.isEmpty then "" else ":")) " "
    let ls := lines.takeWhile (·.startsWith "    where ")
    let after := lines.drop ls.length
    let os := after.takeWhile (·.startsWith "    type ")
    let b ← match after.drop os.length with
      | [] => some none
      | [s] => (fixedTrialBodyReader632 s).map some
      | _ => none
    return ⟨← ident n,← fixedTrialHeadReader632 p,← ls.mapM parseWhereTrial,← os.mapM parseOut,b⟩) =
      some d at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n,p⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
    obtain ⟨nm,hn,heads,hh,ws,hw,os,ho,eq⟩ := h
    cases eq
    simp [Row2.lex,I120.identified_is_lex626 hn,trial_heads_lex633 hh,
      mapM_lexical633 (fun _ _ hp => trial_where_lex633 hp) hw,
      mapM_lexical633 (fun _ _ hp => old_out_lex633 hp) ho]
  · simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,nm,hn,heads,hh,ws,hw,os,ho,eq⟩ := h
    obtain ⟨w,hw',rfl⟩ := Option.map_eq_some_iff.mp hb
    cases eq
    simp [Row2.lex,I120.identified_is_lex626 hn,trial_heads_lex633 hh,
      mapM_lexical633 (fun _ _ hp => trial_where_lex633 hp) hw,
      mapM_lexical633 (fun _ _ hp => old_out_lex633 hp) ho,trial_body_lex633 hw']
  · contradiction

private theorem old_type_lex633 : ∀ {s : String} {p : String × Option String},
    I122.parseRoleAssoc s = some p → (identifier p.1 && p.2.elim true identifier) = true := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Lex629" "type_role_lex"

private def binaryDefaultReader633 : String → Option (String × Body) := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I124MultiSource631" "parseMultiBody"

private theorem binary_default_same633 (s : String) :
    binaryDefaultReader633 s = fixedTrialBodyReader632 s := rfl

/-- The binary role reader preserves lexical signatures, associated
declarations and optional default bodies, at arity two. -/
theorem binary_role_parser_sound633 {s : String} {lines : List String} {r : Role2}
    (bin : s.endsWith " 'x 'y:" = true) (h : parseRole2 s lines = some r) :
    (Row2.role r).lex = true := by
  change (do
    let (n,arity) ← if s.endsWith " 'x 'y:" then
        some (← ident (← unframe s "role " " 'x 'y:"),2)
      else some (← ident (← unframe s "role " " 'x:"),1)
    let tys := lines.takeWhile (·.startsWith "    type ")
    let sig::rest := lines.drop tys.length | none
    let (m,t) ← splitFirst (← unframe sig "    our x." "")
      (if arity = 2 then ": 'y -> " else ": () -> ")
    let b ← match rest with
      | [] => some none
      | [s] => (if arity = 2 then binaryDefaultReader633 s else parseBody629 s).map some
      | _ => none
    return ⟨⟨n,← tys.mapM I122.parseRoleAssoc,← ident m,← ident t,b⟩,arity⟩) = some r at h
  simp only [bin,ite_true,Option.bind_eq_bind] at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.bind_some] at h
  try dsimp only at h
  split at h
  · simp only [ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨m,t⟩,_,h⟩ := h
    try dsimp only at h
    split at h
    · simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
      obtain ⟨ts,th,mm,hm,tt,ht,eq⟩ := h
      cases eq
      simp [Row2.lex,declLex,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm,
        I120.identified_is_lex626 ht,mapM_lexical633 (fun _ _ e => old_type_lex633 e) th]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨v,hv,ts,th,mm,hm,tt,ht,eq⟩ := h
      obtain ⟨body,hbody,rfl⟩ := Option.map_eq_some_iff.mp hv
      cases eq
      rw [binary_default_same633] at hbody
      simp [Row2.lex,declLex,names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm,
        I120.identified_is_lex626 ht,mapM_lexical633 (fun _ _ e => old_type_lex633 e) th,
        trial_body_lex633 hbody]
    · contradiction
  · simp at h

theorem old_decl_parser_sound633 : ∀ {text : String} {d : Decl629},
    parseDecl629 text = some d → declLex d = true := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Lex629" "decl_lex"

theorem old_call_parser_sound633 : ∀ {text : String} {row : Row},
    parseCall text = some row → row.lexical = true := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Lex629" "parsed_call_lex627"

theorem old_rec_parser_sound633 : ∀ {text : String} {rec : I121.Rec},
    I121.parseRec text = some rec → rec.lexical = true := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Lex629" "parsed_rec_lex627"

private theorem call_names_sound633 {s a b : String}
    (h : parseCallNames s = some (a,b)) : names [a,b] = true := by
  unfold parseCallNames at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨x,y⟩,_,n,hn,m,hm,eq⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  simp [names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm]

private theorem parsed_argument_sound633 {s : String} {a : WrittenArg}
    (h : parseArg s = some a) : a.lex = true := by
  unfold parseArg at h
  split at h
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨n,m⟩,nm,eq⟩ := h
    cases eq
    exact call_names_sound633 nm
  · split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,⟨f,s⟩,_,⟨n,m⟩,nm,fn,fe,eq⟩ := h
      cases eq
      have both := call_names_sound633 nm
      simp [WrittenArg.lex,names,I120.identified_is_lex626 fe] at both ⊢
      exact both
    · split at h
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨⟨n,t⟩,_,a,ha,b,hb,eq⟩ := h
        cases eq
        simp [WrittenArg.lex,names,I120.identified_is_lex626 ha,I120.identified_is_lex626 hb]
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨⟨n,m⟩,nm,eq⟩ := h
        cases eq
        exact call_names_sound633 nm

/-- Exact lexical names and argument syntax are recovered from the actual
two-position call reader. Actual argument types are a later obligation. -/
theorem paired_call_parser_sound633 {s : String} {c : Call2}
    (h : parseCall2 s = some c) :
    (names [c.name,c.method] && c.first.lex && c.second.lex) = true := by
  unfold parseCall2 at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨n,rt⟩,_,⟨a,rs⟩,_,⟨m,b⟩,_,name,hn,x,hx,method,hm,y,hy,eq⟩ := h
  cases eq
  simp [names,I120.identified_is_lex626 hn,I120.identified_is_lex626 hm,
    parsed_argument_sound633 hx,parsed_argument_sound633 hy]

/-- Recover lexical shape of every row the actual trial dispatcher reads. -/
theorem trial_row_parser_sound633 {known : List String} {s : String} {row : Row2}
    (h : fixedTrialRowReader632 known s = some row) : row.lex = true := by
  rw [fixed_trial_row_reader_steps632] at h
  cases parts : splitAll s "\n" with
  | nil => simp [parts] at h
  | cons head tail =>
    rw [parts] at h
    by_cases bin : declaresMulti s = true
    · have ar : head.endsWith " 'x 'y:" = true := by
        simp [declaresMulti,parts] at bin
        exact bin.2
      simp only [bin,ite_true] at h
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
      exact binary_role_parser_sound633 ar hr
    · simp only [bin,ite_false] at h
      by_cases im : implOfRole s known = true
      · simp only [im,ite_true] at h
        obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
        exact trial_impl_is_lexical633 hr
      · simp only [im,ite_false] at h
        obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
        exact old_decl_parser_sound633 hr

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
