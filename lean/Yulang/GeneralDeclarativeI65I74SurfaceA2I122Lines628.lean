import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Tokens628

set_option maxHeartbeats 3000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

private theorem optional_hit {A : Type} (start line : String) (read : String → Option A)
    (a : A) (tail : List String) (is : line.startsWith start = true) (q : read line = some a) :
    optionalLine start read (line::tail) = some (some a,tail) := by simp [optionalLine,is,q]

private theorem optional_miss {A : Type} (start line : String) (read : String → Option A)
    (tail : List String) (is : line.startsWith start = false) :
    optionalLine start read (line::tail) = some (none,line::tail) := by simp [optionalLine,is]

private theorem method_start (m : String) (b : MethodBody) :
    (methodLine m b).startsWith "    our x." = true := by
  simp only [methodLine,String.append_assoc]
  exact starts_append623 _ _

private theorem method_not_type (m : String) (b : MethodBody) :
    (methodLine m b).startsWith "    type " = false := by
  simp only [methodLine,String.append_assoc]
  exact starts_after_fixed_prefix623 "    our x." "    type " _ (by decide) (by rw [starts_reflect]; decide)

private theorem no_where_start (s : String) (h : s.startsWith "    w" = false) :
    s.startsWith "    where '" = false := by
  cases other : s.startsWith "    where '" with
  | false => rfl
  | true =>
    obtain ⟨tail,eq⟩ := String.startsWith_string_iff.mp other
    have yes : s.startsWith "    w" = true := String.startsWith_string_iff.mpr
      ⟨['h','e','r','e',' ','\''] ++ tail,eq⟩
    rw [yes] at h
    contradiction

private theorem method_not_scope (m : String) (b : MethodBody) :
    (methodLine m b).startsWith "    where '" = false := by
  simp only [methodLine,String.append_assoc]
  apply no_where_start
  exact starts_after_fixed_prefix623 "    our x." "    w" _ (by decide) (by rw [starts_reflect]; decide)

private theorem type_start (n : String) (t : TyRhs) :
    (assocLine n t).startsWith "    type " = true := by
  simp only [assocLine,assocPrefix,String.append_assoc]
  exact starts_append623 _ _

private theorem type_not_scope (n : String) (t : TyRhs) :
    (assocLine n t).startsWith "    where '" = false := by
  simp only [assocLine,assocPrefix,String.append_assoc]
  apply no_where_start
  exact starts_after_fixed_prefix623 "    type " "    w" _ (by decide) (by rw [starts_reflect]; decide)

private theorem scope_start (a r : String) :
    (scopeLine a r).startsWith "    where '" = true := by
  simp only [scopeLine,String.append_assoc]
  exact starts_append623 _ _

private theorem sig_not_type (r : RoleDecl) :
    r.signature.startsWith "    type " = false := by
  simp only [RoleDecl.signature,String.append_assoc]
  exact starts_after_fixed_prefix623 "    our x." "    type " _ (by decide) (by rw [starts_reflect]; decide)

theorem parse_role_render (r : RoleDecl) (ok : r.lexical = true) :
    parseNewRole r.header (r.assocLines ++ [r.signature] ++
      r.defaultBody.toList.map (fun (m,b) => methodLine m b)) = some r := by
  obtain ⟨⟨name,meth,ret⟩,assoc,defBody⟩ :
      (identifier r.name = true ∧ identifier r.method = true ∧ identifier r.returns = true) ∧
      (r.assoc.elim true (fun (n,a) => identifier n && a.elim true identifier)) = true ∧
      (r.defaultBody.elim true (fun (n,b) => identifier n && b.lexical)) = true := by
    simpa [RoleDecl.lexical,names,and_assoc] using ok
  let tail := r.defaultBody.toList.map (fun (m,b) => methodLine m b)
  have readTy : optionalLine "    type " parseRoleAssoc (r.assocLines ++ [r.signature] ++ tail) =
      some (r.assoc,r.signature::tail) := by
    cases field : r.assoc with
    | none =>
      simp only [RoleDecl.assocLines,field,Option.toList_none,List.map_nil,List.nil_append,List.singleton_append]
      exact optional_miss _ _ _ _ (sig_not_type r)
    | some v =>
      obtain ⟨n,t⟩ := v
      have aok : identifier n = true ∧ t.elim true identifier = true := by
        simpa [field] using assoc
      let line := match t with | none => "    type " ++ n | some v => assocLine n (.named v)
      have start : line.startsWith "    type " = true := by
        cases t with
        | none => exact starts_append623 _ _
        | some v => exact type_start n (.named v)
      have rd : parseRoleAssoc line = some (n,t) := by
        cases t <;> exact parse_role_assoc_line n _ aok.1 aok.2
      have lines : r.assocLines = [line] := by
        cases t <;> simp [RoleDecl.assocLines,field,line]
      rw [lines]
      exact optional_hit _ _ _ _ _ start rd
  have readBody : optionalLine "    our x." parseMethod tail = some (r.defaultBody,[]) := by
    cases eq : r.defaultBody with
    | none => simp [tail,eq,optionalLine]
    | some m =>
      obtain ⟨n,b⟩ := m
      have bok : identifier n = true ∧ b.lexical = true := by simpa [eq] using defBody
      change optionalLine "    our x." parseMethod (r.defaultBody.toList.map _) = _
      rw [eq]
      exact optional_hit _ _ _ _ _ (method_start n b) (parse_method_line n b bok.1 bok.2)
  have header : unframe r.header "role " " 'x:" = some r.name :=
    unframe_append623 "role " r.name " 'x:"
  have sig : unframe r.signature "    our x." "" =
      some (r.method ++ ": () -> " ++ r.returns) := by
    simp only [RoleDecl.signature,String.append_assoc]
    exact unframe_only_prefix623 _ _
  have parts := split2_clean_tokens623 ':' [' ','(',')',' ','-','>',' '] r.method r.returns
    ": () -> " rfl (by avoidChar623) (by avoidChar623)
  change parseNewRole r.header (r.assocLines ++ [r.signature] ++ tail) = _
  unfold parseNewRole
  simp only [header,ident,name,Option.bind_eq_bind,Option.bind_some,readTy,sig,parts,meth,ret,
    readBody,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false]
  cases r
  rfl

def implTail (d : ImplDecl) : List String :=
  d.scopeLines ++ d.assocLines ++ d.methodBody.toList.map (fun (m,b) => methodLine m b)

theorem parse_impl_render (d : ImplDecl) (ok : d.lexical = true) :
    parseNewImpl d.header (implTail d) = some d := by
  obtain ⟨⟨name,head⟩,scope,assoc,body⟩ :
      (identifier d.role = true ∧ identifier (match d.head with | .named x | .listVar x => x) = true) ∧
      (d.scope.elim true (fun (a,b) => names [a,b])) = true ∧
      (d.assoc.elim true (fun (a,b) => identifier a && b.lexical)) = true ∧
      (d.methodBody.elim true (fun (n,b) => identifier n && b.lexical)) = true := by
    cases hp : d.head <;> simpa [ImplDecl.lexical,names,and_assoc,hp] using ok
  let tail := d.methodBody.toList.map (fun (m,b) => methodLine m b)
  have allEmpty : (implTail d).isEmpty =
      !(d.scope.isSome || d.assoc.isSome || d.methodBody.isSome) := by
    cases hs : d.scope <;> cases ha : d.assoc <;> cases hb : d.methodBody <;>
      simp [implTail,ImplDecl.scopeLines,ImplDecl.assocLines,hs,ha,hb]
  have frame : unframe d.header "impl " (if (implTail d).isEmpty then "" else ":") =
      some (d.role ++ " " ++ d.head.emit) := by
    rw [allEmpty]
    unfold ImplDecl.header
    cases (d.scope.isSome || d.assoc.isSome || d.methodBody.isSome)
    · change unframe ("impl " ++ d.role ++ " " ++ d.head.emit ++ "") "impl " "" = _
      rw [show "impl " ++ d.role ++ " " ++ d.head.emit ++ "" =
        "impl " ++ (d.role ++ " " ++ d.head.emit) by simp [String.append_assoc]]
      exact unframe_only_prefix623 _ _
    · change unframe ("impl " ++ d.role ++ " " ++ d.head.emit ++ ":") "impl " ":" = _
      rw [show "impl " ++ d.role ++ " " ++ d.head.emit ++ ":" =
        "impl " ++ (d.role ++ " " ++ d.head.emit) ++ ":" by simp [String.append_assoc]]
      exact unframe_append623 _ _ _
  have parts := splitFirst_after_clean_token623 ' ' [] d.role d.head.emit " " rfl (by avoidChar623)
  have headRead := head_emit_roundtrip623 d.head (by cases h : d.head <;> simpa [h] using head)
  have scopeRead : optionalLine "    where '" parseScope (implTail d) = some (d.scope,d.assocLines ++ tail) := by
    cases sc : d.scope with
    | some pair =>
      obtain ⟨a,r⟩ := pair
      have ac : identifier a = true ∧ identifier r = true := by simpa [sc,names] using scope
      change optionalLine "    where '" parseScope (d.scopeLines ++ d.assocLines ++ tail) = _
      rw [show d.scopeLines = [scopeLine a r] by simp [ImplDecl.scopeLines,sc]]
      exact optional_hit _ _ _ _ _ (scope_start a r) (parse_scope_line a r ac.1 ac.2)
    | none =>
      simp only [implTail,ImplDecl.scopeLines,sc,Option.toList_none,List.map_nil,List.nil_append]
      change optionalLine "    where '" parseScope (d.assocLines ++ tail) = _
      cases aa : d.assoc with
      | some v =>
        obtain ⟨n,t⟩ := v
        rw [show d.assocLines = [assocLine n t] by simp [ImplDecl.assocLines,aa]]
        exact optional_miss _ _ _ _ (type_not_scope n t)
      | none =>
        rw [show d.assocLines = [] by simp [ImplDecl.assocLines,aa]]
        cases bb : d.methodBody with
        | none => simp [tail,bb,optionalLine]
        | some s =>
          obtain ⟨m,b⟩ := s
          rw [show tail = [methodLine m b] by simp [tail,bb]]
          exact optional_miss _ _ _ _ (method_not_scope m b)
  have assocRead : optionalLine "    type " parseAssoc (d.assocLines ++ tail) = some (d.assoc,tail) := by
    cases a : d.assoc with
    | some p =>
      obtain ⟨n,t⟩ := p
      have ao : identifier n = true ∧ t.lexical = true := by simpa [a] using assoc
      rw [show d.assocLines = [assocLine n t] by simp [ImplDecl.assocLines,a]]
      exact optional_hit _ _ _ _ _ (type_start n t) (parse_assoc_line n t ao.1 ao.2)
    | none =>
      rw [show d.assocLines = [] by simp [ImplDecl.assocLines,a]]
      cases mb : d.methodBody with
      | none => simp [tail,mb,optionalLine]
      | some pair =>
        obtain ⟨m,b⟩ := pair
        rw [show tail = [methodLine m b] by simp [tail,mb]]
        exact optional_miss _ _ _ _ (method_not_type m b)
  have bodyRead : optionalLine "    our x." parseMethod tail = some (d.methodBody,[]) := by
    cases mb : d.methodBody with
    | none => simp [tail,mb,optionalLine]
    | some s =>
      obtain ⟨m,b⟩ := s
      have bo : identifier m = true ∧ b.lexical = true := by simpa [mb] using body
      rw [show tail = [methodLine m b] by simp [tail,mb]]
      exact optional_hit _ _ _ _ _ (method_start m b) (parse_method_line m b bo.1 bo.2)
  unfold parseNewImpl
  simp only [frame,parts,Option.bind_eq_bind,Option.bind_some,headRead,scopeRead,assocRead,bodyRead,
    List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false,ident,name]
  cases d
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
