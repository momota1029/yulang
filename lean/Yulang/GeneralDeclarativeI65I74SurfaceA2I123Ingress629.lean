import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Source629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Ingress627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Ingress628

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

private theorem rhs_names (r : Rhs) : rhsLex r = r.names := by cases r <;> rfl
private theorem body_names (r : Body) : bodyLex r = r.lexical623 := by cases r <;> rfl

private theorem body_parses (x : String × Body) (h : bodyFieldLex x = true) :
    parseBody629 (bodyLine x) = some x := by
  obtain ⟨m,b⟩ := x
  have ⟨hm,hb⟩ : identifier m = true ∧ b.lexical623 = true := by
    simpa [bodyFieldLex,body_names] using h
  exact impl_method_line_roundtrip623 hm hb

private theorem type_parses (x : String × Option String)
    (h : (identifier x.1 && x.2.elim true identifier) = true) :
    I122.parseRoleAssoc (typeLine x) = some x := by
  obtain ⟨a,b⟩ := x
  have ⟨ha,hb⟩ : identifier a = true ∧ b.elim true identifier = true := by simpa using h
  cases b <;> simpa [typeLine,I122.assocLine,I122.assocPrefix,I122.TyRhs.emit,String.append_assoc] using I122.parse_role_assoc_line a _ ha hb

private theorem scope_parses (w : Scope) (h : scopeLex w = true) :
    parseScope629 w.emit = some w := by
  obtain ⟨a,r,e⟩ := w
  obtain ⟨ha,hr,he⟩ : identifier a = true ∧ identifier r = true ∧
      e.elim true (fun (n,r) => identifier n && rhsLex r) = true := by
    simpa [scopeLex,names,and_assoc] using h
  cases e with
  | none =>
    have absent : '(' ∉ (I122.scopeLine a r).toList := by
      simp only [I122.scopeLine,String.append_assoc]
      avoidChar623
    simp [Scope.emit,parseScope629,String.contains_char_eq,absent,I122.parse_scope_line a r ha hr]
  | some v =>
    obtain ⟨n,b⟩ := v
    let s : Clause := ⟨a,r,n,b⟩
    obtain ⟨hn,hb⟩ : identifier n = true ∧ b.names = true := by simpa [rhs_names] using he
    have lex : s.lexical = true := by simp [s,Clause.lexical,names,ha,hr,hn,hb]
    have present : '(' ∈ s.emit.toList := by simp [s,Clause.emit,String.toList_append]
    change (if s.emit.contains '(' then _ else _) = _
    simp [parseScope629,Scope.emit,String.contains_char_eq,present,clause_emit_roundtrip623 s lex,s]

private theorem out_parses (x : String × Rhs629) (h : outLex x = true) :
    parseOut (outLine x) = some x := by
  obtain ⟨n,r⟩ := x
  have hn : identifier n = true := by
    simp only [outLex,Bool.and_eq_true] at h
    exact h.1
  have frame : outLine (n,r) = "    type " ++ (n ++ " = " ++ r.emit) := by
    simp [outLine,I122.assocPrefix,String.append_assoc]
  cases r with
  | ordinary x =>
    have hx : x.names = true := by simpa [outLex,rhs_names,hn] using h
    have left := split2_clean_tokens623 ' ' ['=',' '] n x.emit " = " rfl
      (by avoidChar623) (by avoidChar623)
    have noSpace : ' ' ∉ x.emit.toList := by avoidChar623
    have not := I122.starts_no_mark x.emit "list '" ' ' (by decide) noSpace
    simp only [parseOut,frame,unframe_only_prefix623,Rhs629.emit,left,ident,hn,not,
      rhs_emit_roundtrip623 x hx,Option.bind_eq_bind,Option.bind_some,ite_true,
      Bool.false_eq_true,ite_false,Option.map_some]
    rfl
  | project a m =>
    have hx : (I122.TyRhs.listProj a m).lexical = true := by simpa [outLex,hn,I122.TyRhs.lexical] using h
    have noEq := I122.ty_no_eq (.listProj a m) hx
    let v := I122.TyRhs.emit (.listProj a m)
    have pair : split2 (n ++ " = " ++ v) " = " = some (n,v) := by
      unfold split2
      rw [splitAll_after_clean_token623 ' ' ['=',' '] n v " = " rfl (by avoidChar623),
        I122.split_no_mark v " = " '=' (by decide) noEq]
    have yes : v.startsWith "list '" = true := by
      simp only [v,I122.TyRhs.emit,String.append_assoc]
      exact starts_append623 _ _
    change parseOut (outLine (n,.project a m)) = _
    rw [frame]
    simp only [parseOut,unframe_only_prefix623,show (Rhs629.project a m).emit = v from rfl,
      pair,ident,hn,yes,Option.bind_eq_bind,Option.bind_some,ite_true]
    rw [show I122.parseTy v = some (.listProj a m) from I122.parse_ty_emit _ hx]
    rfl

private theorem mapped_parser {A : Type} (xs : List A) (render : A → String)
    (parse : String → Option A) (good : ∀ a ∈ xs, parse (render a) = some a) :
    (xs.map render).mapM parse = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons,good x List.mem_cons_self,
      ih (fun a ha => good a (List.mem_cons_of_mem _ ha))]

private theorem prefix_partition (p : String → Bool) (xs ys : List String)
    (hits : ∀ x ∈ xs, p x = true)
    (miss : ∀ h t, ys = h::t → p h = false) :
    (xs ++ ys).takeWhile p = xs ∧ (xs ++ ys).dropWhile p = ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp [miss y ys rfl]
  | cons x xs ih =>
    have hx := hits x List.mem_cons_self
    have ht := ih (fun w hw => hits w (List.mem_cons_of_mem _ hw))
    simp [hx,ht.1,ht.2]

private theorem type_prefix (i : String × Option String) : (typeLine i).startsWith "    type " = true := by
  simp only [typeLine,String.append_assoc]
  exact starts_append623 _ _

private theorem scope_prefix (i : Scope) : i.emit.startsWith "    where " = true := by
  unfold Scope.emit
  cases i.named <;> simp only [I122.scopeLine,Clause.emit,String.append_assoc] <;>
    exact starts_append623 "    where " ("'" ++ _) 

private theorem out_prefix (i : String × Rhs629) : (outLine i).startsWith "    type " = true := by
  simp only [outLine,I122.assocPrefix,String.append_assoc]
  exact starts_append623 _ _

private theorem sig_not_type (r : Role629) : r.signature.startsWith "    type " = false := by
  simp only [Role629.signature,String.append_assoc]
  exact starts_after_fixed_prefix623 "    our x." "    type " _ (by decide) (by rw [starts_reflect]; decide)

private theorem body_misses (x : String × Body) :
    (bodyLine x).startsWith "    type " = false ∧ (bodyLine x).startsWith "    where " = false := by
  simp only [bodyLine,bodyPrefix,String.append_assoc]
  constructor <;>
    apply starts_after_fixed_prefix623 "    our x." _ _ <;> first | decide | (rw [starts_reflect]; decide)

private theorem out_misses_scope (x : String × Rhs629) :
    (outLine x).startsWith "    where " = false := by
  simp only [outLine,I122.assocPrefix,String.append_assoc]
  have no := starts_after_fixed_prefix623 "    type " "    w"
    (x.1 ++ (" = " ++ x.2.emit)) (by decide) (by rw [starts_reflect]; decide)
  cases h : ("    type " ++ (x.1 ++ (" = " ++ x.2.emit))).startsWith "    where " with
  | false => rfl
  | true =>
    obtain ⟨t,eq⟩ := String.startsWith_string_iff.mp h
    have yes : ("    type " ++ (x.1 ++ (" = " ++ x.2.emit))).startsWith "    w" = true :=
      String.startsWith_string_iff.mpr ⟨['h','e','r','e',' '] ++ t,eq⟩
    simp [yes] at no

private def tailBody (bs : List String) : Option (Option (String × Body)) :=
  match bs with
  | [] => some none
  | [s] => (parseBody629 s).map some
  | _ => none

private theorem par_tail (b : Option (String × Body)) (h : b.elim true bodyFieldLex = true) :
    tailBody (b.toList.map bodyLine) = some b := by
  cases b with
  | none => rfl
  | some p =>
    have hp : bodyFieldLex p = true := h
    simp [tailBody,body_parses p hp]

private theorem par_role (r : Role629) (h : declLex (.role r) = true) :
    parseRole629 r.header (r.types.map typeLine ++ [r.signature] ++ r.defaultBody.toList.map bodyLine) =
      some r := by
  obtain ⟨⟨hn,hm,hr⟩,ht,hb⟩ :
      (identifier r.name = true ∧ identifier r.method = true ∧ identifier r.returns = true) ∧
      (r.types.all (fun p => identifier p.1 && p.2.elim true identifier)) = true ∧
      r.defaultBody.elim true bodyFieldLex = true := by simpa [declLex,names,and_assoc] using h
  let bs := r.defaultBody.toList.map bodyLine
  have split := prefix_partition (·.startsWith "    type ") (r.types.map typeLine)
    (r.signature::bs) (by rintro y hy; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy; exact type_prefix _)
    (by intro a t eq; obtain ⟨eq,_⟩ := List.cons.inj eq; simpa [←eq] using sig_not_type r)
  have tys := mapped_parser r.types typeLine I122.parseRoleAssoc
    (fun a ha => type_parses a (List.all_eq_true.mp ht a ha))
  have bd : tailBody bs = some r.defaultBody := par_tail _ hb
  have header : unframe r.header "role " " 'x:" = some r.name := unframe_append623 _ _ _
  have sig : unframe r.signature "    our x." "" =
      some (r.method ++ ": () -> " ++ r.returns) := by
    simp only [Role629.signature,String.append_assoc]
    exact unframe_only_prefix623 _ _
  have ss := split2_clean_tokens623 ':' [' ','(',')',' ','-','>',' '] r.method r.returns
    ": () -> " rfl (by avoidChar623) (by avoidChar623)
  rw [List.append_assoc,List.singleton_append]
  change parseRole629 r.header (r.types.map typeLine ++ r.signature::bs) = _
  unfold parseRole629
  simp only [header,ident,hn,ite_true,Option.bind_eq_bind,Option.bind_some,split.1,tys,
    List.drop_left, sig,ss,hm,hr]
  cases e : r.defaultBody with
  | none =>
    have bes : bs = [] := by simp [bs,e]
    rw [bes]
    cases r
    simp_all
  | some k =>
    have bes : bs = [bodyLine k] := by simp [bs,e]
    have bv := body_parses k (by simpa [e] using hb)
    cases r
    simp_all

private def tailImpl (d : Impl629) : List String :=
  d.scopes.map Scope.emit ++ d.outputs.map outLine ++ d.body.toList.map bodyLine

private theorem par_impl (d : Impl629) (h : declLex (.impl d) = true) :
    parseImpl629 d.header (tailImpl d) = some d := by
  obtain ⟨⟨hn,he⟩,hs,ho,hb⟩ :
      (identifier d.role = true ∧ identifier (match d.head with | .named n | .listVar n => n) = true) ∧
      d.scopes.all scopeLex = true ∧ d.outputs.all outLex = true ∧ d.body.elim true bodyFieldLex = true := by
    cases h0 : d.head <;> simpa [declLex,names,and_assoc,h0] using h
  let bs := d.body.toList.map bodyLine
  have bodyMiss (s : String) (tl : List String) (eq : bs = s::tl) :
      s.startsWith "    type " = false ∧ s.startsWith "    where " = false := by
    cases hdb : d.body with
    | none => simp [bs,hdb] at eq
    | some q =>
      have z : bodyLine q = s := (List.cons.inj (by simpa [bs,hdb] using eq)).1
      simpa [←z] using body_misses q
  have v1 := prefix_partition (·.startsWith "    where ") (d.scopes.map Scope.emit)
    (d.outputs.map outLine ++ bs)
    (by rintro x hx; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact scope_prefix a)
    (by intro s t eq
        cases e : d.outputs with
        | nil => exact (bodyMiss _ _ (by simpa [e] using eq)).2
        | cons o os =>
          have z : outLine o = s := (List.cons.inj (by simpa [e] using eq)).1
          simpa [←z] using out_misses_scope o)
  have v2 := prefix_partition (·.startsWith "    type ") (d.outputs.map outLine)
    bs (by rintro x hx; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact out_prefix a)
    (fun s t e => (bodyMiss s t e).1)
  have sm := mapped_parser d.scopes Scope.emit parseScope629
    (fun a ha => scope_parses a (List.all_eq_true.mp hs a ha))
  have om := mapped_parser d.outputs outLine parseOut
    (fun a ha => out_parses a (List.all_eq_true.mp ho a ha))
  have bd : tailBody bs = some d.body := par_tail _ hb
  have nil : (tailImpl d).isEmpty = (d.scopes.isEmpty && d.outputs.isEmpty && d.body.isNone) := by
    cases e : d.scopes <;> cases o : d.outputs <;> cases b : d.body <;> simp [tailImpl,e,o,b]
  have header : unframe d.header "impl " (if (tailImpl d).isEmpty then "" else ":") =
      some (d.role ++ " " ++ d.head.emit) := by
    rw [nil]
    simp only [Impl629.header,String.append_assoc]
    split
    · simpa [String.append_assoc] using unframe_only_prefix623 "impl " (d.role ++ " " ++ d.head.emit)
    · simpa [String.append_assoc] using unframe_append623 "impl " (d.role ++ " " ++ d.head.emit) ":"
  have tt := splitFirst_after_clean_token623 ' ' [] d.role d.head.emit " " rfl (by avoidChar623)
  have hh := head_emit_roundtrip623 d.head (by cases hd : d.head <;> simpa [hd] using he)
  have b1 : (tailImpl d).takeWhile (fun x => x.startsWith "    where ") = d.scopes.map Scope.emit := by
    simpa [tailImpl,List.append_assoc] using v1.1
  have b2 : (tailImpl d).dropWhile (fun x => x.startsWith "    where ") = d.outputs.map outLine ++ bs := by
    simpa [tailImpl,List.append_assoc] using v1.2
  unfold parseImpl629
  simp only [header,tt,ident,hn,ite_true,Option.bind_eq_bind,Option.bind_some,hh,b1,b2,
    v2.1,v2.2,sm,om]
  cases e : d.body with
  | none =>
    have be : bs = [] := by simp [bs,e]
    rw [be]
    cases d
    simp_all
  | some q =>
    have be : bs = [bodyLine q] := by simp [bs,e]
    have br := body_parses q (by simpa [e] using hb)
    rw [be]
    cases d
    simp_all

private theorem rec_line627 (a : I121.Rec) (h : a.lexical = true) :
    a.emit.toList ≠ [] ∧ '\n' ∉ a.emit.toList := by
  rcases a with ⟨n,p,t,f,c,x⟩
  have ⟨hn,hp,ht,hf,hc,hx⟩ :
      identifier n = true ∧ identifier p = true ∧ identifier t = true ∧
      identifier f = true ∧ identifier c = true ∧ identifier x = true := by
    simpa [I121.Rec.lexical,names,and_assoc] using h
  constructor
  · simp [I121.Rec.emit,I121.Rec.prefix,String.toList_append]
  · unfold I121.Rec.emit I121.Rec.prefix
    dsimp only
    avoidChar623

private theorem demand_line627 (a : I121.DemandCall) (h : a.lexical = true) :
    a.emit.toList ≠ [] ∧ '\n' ∉ a.emit.toList := by
  rcases a with ⟨b,f,x,m⟩
  have ⟨hb,hf,hx,hm⟩ : identifier b = true ∧ identifier f = true ∧
      identifier x = true ∧ identifier m = true := by
    simpa [I121.DemandCall.lexical,names,and_assoc] using h
  constructor
  · simp [I121.DemandCall.emit,I121.DemandCall.prefix,String.toList_append]
  · unfold I121.DemandCall.emit I121.DemandCall.prefix
    dsimp only
    avoidChar623

private theorem not_empty_prefix (pref tail : String) (h : pref.toList ≠ []) :
    (pref ++ tail).toList ≠ [] := by
  intro eq
  rw [String.toList_append,List.append_eq_nil_iff] at eq
  exact h eq.1

private theorem rhs_no_lf (r : Rhs629) (h : (match r with
  | .ordinary v => rhsLex v
  | .project b m => names [b,m]) = true) :
    '\n' ∉ r.emit.toList := by
  cases r with
  | ordinary v =>
    have hv : v.names = true := by simpa [rhs_names] using h
    simp only [Rhs629.emit]
    avoidChar623
  | project b m => exact I122.ty_no_lf (.listProj b m) h

private theorem body_no_lf (b : Body) (h : bodyLex b = true) : '\n' ∉ b.emit.toList := by
  cases b with
  | ctor n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by simpa [bodyLex,names] using h
    unfold Body.emit
    avoidChar623
  | string str =>
    have hp : str.toList.all (fun c => c != '"' && c != '\\' && c != '\n') = true := h
    have no : '\n' ∉ str.toList := by
      intro hn
      have bad := List.all_eq_true.mp hp _ hn
      simp at bad
    unfold Body.emit
    avoidChar623

private theorem cleanType (p : String × Option String)
    (h : (identifier p.1 && p.2.elim true identifier) = true) :
    (typeLine p).toList ≠ [] ∧ '\n' ∉ (typeLine p).toList := by
  rcases p with ⟨n,d⟩
  obtain ⟨hn,hd⟩ : identifier n = true ∧ d.elim true identifier = true := by simpa using h
  cases d <;> simp only [typeLine,Option.elim,String.append_assoc] at *
  all_goals exact ⟨not_empty_prefix _ _ (by decide),by avoidChar623⟩

private theorem cleanBody (p : String × Body) (h : bodyFieldLex p = true) :
    (bodyLine p).toList ≠ [] ∧ '\n' ∉ (bodyLine p).toList := by
  rcases p with ⟨m,b⟩
  obtain ⟨hm,hb⟩ : identifier m = true ∧ bodyLex b = true := by simpa [bodyFieldLex] using h
  have no := body_no_lf b hb
  simp only [bodyLine,bodyPrefix,String.append_assoc]
  exact ⟨not_empty_prefix _ _ (by decide),by avoidChar623⟩

private theorem cleanOut (p : String × Rhs629) (h : outLex p = true) :
    (outLine p).toList ≠ [] ∧ '\n' ∉ (outLine p).toList := by
  rcases p with ⟨n,r⟩
  simp only [outLex,Bool.and_eq_true] at h
  have no := rhs_no_lf r h.2
  simp only [outLine,I122.assocPrefix,String.append_assoc]
  exact ⟨not_empty_prefix _ _ (by decide),by have := h.1; avoidChar623⟩

private theorem cleanScope (w : Scope) (h : scopeLex w = true) :
    w.emit.toList ≠ [] ∧ '\n' ∉ w.emit.toList := by
  obtain ⟨a,r,o⟩ := w
  obtain ⟨ha,hr,ho⟩ : identifier a = true ∧ identifier r = true ∧
      o.elim true (fun (n,r) => identifier n && rhsLex r) = true := by
    simpa [scopeLex,names,and_assoc] using h
  cases o with
  | none =>
    simp only [Scope.emit,I122.scopeLine,String.append_assoc]
    exact ⟨not_empty_prefix _ _ (by decide),by avoidChar623⟩
  | some p =>
    obtain ⟨n,rhs⟩ := p
    have ⟨hn,hv⟩ : identifier n = true ∧ rhs.names = true := by simpa [rhs_names] using ho
    simp only [Scope.emit,Clause.emit,String.append_assoc]
    exact ⟨not_empty_prefix _ _ (by decide),by avoidChar623⟩

private theorem roleClean (r : Role629) (h : declLex (.role r) = true) : CleanLines623 r.lines := by
  obtain ⟨⟨hn,hm,hr⟩,ht,hb⟩ :
      (identifier r.name = true ∧ identifier r.method = true ∧ identifier r.returns = true) ∧
      (r.types.all (fun p => identifier p.1 && p.2.elim true identifier)) = true ∧
      r.defaultBody.elim true bodyFieldLex = true := by simpa [declLex,names,and_assoc] using h
  intro v mem
  simp only [Role629.lines,List.mem_append,List.mem_singleton] at mem
  rcases mem with ((rfl|ty)|rfl)|bd
  · simp only [Role629.header,String.append_assoc]
    exact ⟨not_empty_prefix _ _ (by decide),by avoidChar623⟩
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ty
    exact cleanType t (List.all_eq_true.mp ht t mt)
  · simp only [Role629.signature,String.append_assoc]
    exact ⟨not_empty_prefix _ _ (by decide),by avoidChar623⟩
  · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp bd
    have yes : r.defaultBody = some b := by simpa using mb
    exact cleanBody b (by simpa [yes] using hb)

private theorem implClean (d : Impl629) (h : declLex (.impl d) = true) : CleanLines623 d.lines := by
  obtain ⟨⟨hn,he⟩,hs,ho,hb⟩ :
      (identifier d.role = true ∧ identifier (match d.head with | .named n | .listVar n => n) = true) ∧
      d.scopes.all scopeLex = true ∧ d.outputs.all outLex = true ∧ d.body.elim true bodyFieldLex = true := by
    cases h0 : d.head <;> simpa [declLex,names,and_assoc,h0] using h
  intro v mem
  simp only [Impl629.lines,List.mem_append,List.mem_singleton] at mem
  rcases mem with ((rfl|sc)|out)|bd
  · have cleanHead : '\n' ∉ d.head.emit.toList := by
      cases hh : d.head <;> simp_all [Head.emit] <;> avoidChar623
    simp only [Impl629.header,String.append_assoc]
    refine ⟨not_empty_prefix _ _ (by decide),?_⟩
    split <;> avoidChar623
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp sc
    exact cleanScope w (List.all_eq_true.mp hs w mw)
  · obtain ⟨o,mo,rfl⟩ := List.mem_map.mp out
    exact cleanOut o (List.all_eq_true.mp ho o mo)
  · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp bd
    have yes : d.body = some b := by simpa using mb
    exact cleanBody b (by simpa [yes] using hb)

private def lines : Decl629 → List String
  | .role r => r.lines
  | .impl d => d.lines
  | .enum n t => [(Decl629.enum n t).emit]

private theorem cleanLines (d : Decl629) (h : declLex d = true) : CleanLines623 (lines d) := by
  cases d with
  | role r => exact roleClean r h
  | impl d => exact implClean d h
  | enum n t =>
    have ⟨hn,ht⟩ : identifier n = true ∧ identifier t = true := by simpa [declLex,names] using h
    intro v hv
    have e : v = (Decl629.enum n t).emit := List.mem_singleton.mp hv
    subst v
    simp only [Decl629.emit,Row.emit,String.append_assoc]
    exact ⟨not_empty_prefix _ _ (by decide),by avoidChar623⟩

private theorem emits_lines (d : Decl629) : d.emit = String.intercalate "\n" (lines d) := by
  cases d <;> simp [lines,Decl629.emit]

theorem declaration_roundtrip (d : Decl629) (h : declLex d = true) :
    parseDecl629 d.emit = some d := by
  have nonempty : lines d ≠ [] := by cases d <;> simp [lines,Role629.lines,Impl629.lines]
  have ls := split_lf_lines623 (lines d) nonempty (cleanLines d h)
  unfold parseDecl629
  rw [emits_lines,ls]
  cases d with
  | role r =>
    have yes : r.header.startsWith "role " = true := by
      simp only [Role629.header,String.append_assoc]
      exact starts_append623 _ _
    have e := par_role r h
    rw [List.append_assoc,List.singleton_append] at e
    simp only [lines,Role629.lines,List.append_assoc,List.singleton_append]
    change (if r.header.startsWith "role " then Option.map Decl629.role
      (parseRole629 r.header (r.types.map typeLine ++ r.signature :: r.defaultBody.toList.map bodyLine))
      else _) = _
    rw [yes]
    exact congrArg (Option.map Decl629.role) e
  | impl d =>
    have no : d.header.startsWith "role " = false := by
      simp only [Impl629.header,String.append_assoc]
      exact starts_after_fixed_prefix623 "impl " "role " _ (by decide) (by rw [starts_reflect]; decide)
    have yes : d.header.startsWith "impl " = true := by
      simp only [Impl629.header,String.append_assoc]
      exact starts_append623 _ _
    have dl : lines (.impl d) = d.header :: tailImpl d := by
      simp [lines,Impl629.lines,tailImpl,List.append_assoc]
    rw [dl]
    simp only [no,yes,Bool.false_eq_true,ite_false,ite_true]
    exact congrArg (Option.map Decl629.impl) (par_impl d h)
  | enum n t =>
    have noR : (Decl629.enum n t).emit.startsWith "role " = false := by
      simp only [Decl629.emit,Row.emit,String.append_assoc]
      exact starts_after_fixed_prefix623 "enum " "role " _ (by decide) (by rw [starts_reflect]; decide)
    have noI : (Decl629.enum n t).emit.startsWith "impl " = false := by
      simp only [Decl629.emit,Row.emit,String.append_assoc]
      exact starts_after_fixed_prefix623 "enum " "impl " _ (by decide) (by rw [starts_reflect]; decide)
    have eq : String.intercalate "\n" (lines (.enum n t)) = (I122.Decl.enum n t).emit := by
      simp [lines,Decl629.emit,Row.emit,I122.Decl.emit]
    have run := I122.parse_decl_render (.enum n t) h
    have same : (Decl629.enum n t).emit = (I122.Decl.enum n t).emit := rfl
    have noR' : (I122.Decl.enum n t).emit.startsWith "role " = false := noR
    have noI' : (I122.Decl.enum n t).emit.startsWith "impl " = false := noI
    simp only [lines,noR,noI,noR',noI',Bool.false_eq_true,ite_false,String.intercalate_singleton,
      Option.bind_eq_bind,same,run,Option.bind_some]

theorem canonical_bytes_decode {bytes : ByteArray} {q : Nat} {f : Source}
    (h : Canonical bytes q f) : decode bytes = some f := by
  obtain ⟨bs,_,lex,rec,pr,co⟩ := h
  let callLines := [f.producer.emit,f.consumer.emit]
  let calls := String.intercalate "\n" callLines
  let blocks := f.decls.map Decl629.emit ++ [f.recursion.emit,calls]
  have render : f.emit = String.intercalate "\n\n" blocks ++ "\n" := by
    simp [Source.emit,blocks,calls,callLines,String.intercalate_cons_cons]
  have callClean : CleanLines623 callLines := by
    intro x mem
    simp only [callLines,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact call_clean_line623 _ pr
    · exact demand_line627 _ co
  have clean : ∀ s ∈ blocks, CleanBlock622 s.toList := by
    intro s mem
    simp only [blocks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with row | rr | cc
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp row
      rw [emits_lines]
      exact cleanBlock_of_lines623 _ (cleanLines r (List.all_eq_true.mp lex r hr))
    · subst s
      have hh : CleanLines623 [f.recursion.emit] := by
        intro s mem
        rw [List.mem_singleton] at mem
        subst s
        exact rec_line627 _ rec
      simpa using cleanBlock_of_lines623 _ hh
    · subst s
      exact cleanBlock_of_lines623 _ callClean
  have utf : String.fromUTF8? bytes = some f.emit := by
    rw [bs]
    exact S1.string_from_its_own_bytes _
  have frame : unframe f.emit "" "\n" = some (String.intercalate "\n\n" blocks) := by
    rw [render]
    exact trailing_lf_frames622 _
  have blocksRead := split_all_good_blocks622 blocks (by simp [blocks]) clean
  have rows := mapped_parser f.decls Decl629.emit parseDecl629
    (fun d hd => declaration_roundtrip d (List.all_eq_true.mp lex d hd))
  have clines : splitAll calls "\n" = [f.producer.emit,f.consumer.emit] :=
    split_lf_lines623 callLines (by simp [callLines]) callClean
  have reverse : blocks.reverse = calls :: f.recursion.emit :: (f.decls.map Decl629.emit).reverse := by
    simp [blocks]
  unfold decode
  simp only [utf,Option.bind_eq_bind,Option.bind_some,frame,blocksRead,reverse,List.reverse_reverse,
    rows,clines,I121.rec_emit_is_parsed _ rec,call_emit_roundtrip623 _ pr,
    I121.demand_emit_is_parsed _ co]
  cases f
  simp

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
