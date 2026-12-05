import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Written652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

private theorem skip_clean_prefix (xs tail rev : List Char) (n : Nat)
    (clean : ' ' ∉ xs) :
    divide (xs.length+n) [' ','{',' '] (xs++tail) rev =
      divide n [' ','{',' '] tail (xs.reverse++rev) := by
  induction xs generalizing rev with
  | nil => simp
  | cons x xs ih =>
    have h : x ≠ ' ' := fun eq => clean (by simp [eq])
    have rest : ' ' ∉ xs := fun mem => clean (List.mem_cons_of_mem _ mem)
    have fuel : (x::xs).length+n = xs.length+n+1 := by simp; omega
    rw [fuel, List.cons_append, divide]
    have neq : ((x::(xs++tail)).take 3 == [' ','{',' ']) = false := by simp [h]
    have three : [' ','{',' '].length = 3 := rfl
    rw [three,neq]
    simp only [Bool.false_eq_true,ite_false]
    rw [ih _ rest]
    simp [List.reverse_cons,List.append_assoc]

private theorem no_brace_no_split (xs rev : List Char) (n : Nat)
    (clean : '{' ∉ xs) :
    divide (xs.length+n) [' ','{',' '] xs rev = [rev.reverse++xs] := by
  induction xs generalizing rev with
  | nil => cases n <;> simp [divide]
  | cons x xs ih =>
    have rest : '{' ∉ xs := fun mem => clean (List.mem_cons_of_mem _ mem)
    have fuel : (x::xs).length+n = xs.length+n+1 := by simp; omega
    rw [fuel,divide]
    have neq : ((x::xs).take 3 == [' ','{',' ']) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      apply clean
      have mem : '{' ∈ (x::xs).take 3 := by
        rw [eq]
        simp
      exact List.mem_of_mem_take mem
    have three : [' ','{',' '].length = 3 := rfl
    rw [three,neq]
    simp only [Bool.false_eq_true,ite_false]
    rw [ih _ rest]
    simp [List.reverse_cons,List.append_assoc]

private theorem declaration_delimiter (name binder field : String)
    (hn : identifier name = true) (hb : identifier binder = true)
    (hf : '{' ∉ field.toList) :
    splitFirst ((name ++ " '" ++ binder) ++ " { " ++ field) " { " =
      some (name ++ " '" ++ binder,field) := by
  have ns : ' ' ∉ name.toList := by avoidChar623
  have bs : ' ' ∉ binder.toList := by avoidChar623
  let q := Char.ofNat 39
  have scan : splitAll ((name ++ " '" ++ binder) ++ " { " ++ field) " { " =
      [name ++ " '" ++ binder, field] := by
    unfold splitAll
    simp only [String.toList_append]
    change (divide (name.toList ++ [' ',q] ++ binder.toList ++ [' ','{',' '] ++ field.toList).length
      [' ','{',' '] (name.toList ++ [' ',q] ++ binder.toList ++ [' ','{',' '] ++ field.toList) []).map
          String.ofList = _
    have fuel := show (name.toList ++ [' ',q] ++ binder.toList ++ [' ','{',' '] ++ field.toList).length =
      name.toList.length + (2 + (binder.toList.length + (3 + field.toList.length))) by simp; omega
    rw [fuel]
    simp only [List.append_assoc]
    rw [skip_clean_prefix _ _ _ _ ns]
    have tailFuel : 2+(binder.toList.length+(3+field.toList.length)) =
      (binder.toList.length+(3+field.toList.length))+1+1 := by omega
    rw [tailFuel]
    have hop (fuel : Nat) (tail accum : List Char) :
        divide (fuel+1+1) [' ','{',' '] (' '::q::tail) accum =
          divide fuel [' ','{',' '] tail (q::' '::accum) := by
      have qBrace : (q == '{') = false := by rfl
      have qSpace : (q == ' ') = false := by rfl
      simp [divide,qBrace,qSpace]
    simp only [List.cons_append,List.nil_append]
    rw [hop,skip_clean_prefix _ _ _ _ bs]
    have finish : 3+field.toList.length = field.toList.length+2+1 := by omega
    rw [finish]
    have lastHop (n : Nat) (t accum : List Char) :
        divide (n+1) [' ','{',' '] (' '::'{'::' '::t) accum =
          accum.reverse :: divide n [' ','{',' '] t [] := by
      rw [divide]
      simp
    rw [lastHop,no_brace_no_split _ _ 2 hf]
    simp [q,List.reverse_append,List.append_assoc]
    rw [← @String.append_assoc " " "'" binder]
    have marker : " " ++ "'" = " '" := by decide +kernel
    rw [marker,String.append_assoc]
  simp [splitFirst,scan]

/-- Round-trip the declaration of a single nominal row binder and its
occurrence in the field return row. -/
theorem declaration_written (n b f : String)
    (hn : identifier n = true) (hb : identifier b = true) (hf : identifier f = true) :
    readDeclaration (declarationText n b f) = some (n,b,f) := by
  let header := n ++ " '" ++ b
  let suffix := b ++ "] bool"
  let field := f ++ ": () -> ['" ++ suffix
  let body := header ++ " { " ++ field
  have e : declarationText n b f = "struct " ++ body ++ " }" := by
    simp [declarationText,body,header,field,suffix,String.append_assoc]
  have fields := declaration_delimiter n b field hn hb (by
    dsimp [field,suffix]
    avoidChar623)
  have named := split2_clean_tokens623 ' ' [Char.ofNat 39] n b " '" rfl (by avoidChar623) (by avoidChar623)
  have result := splitFirst_after_clean_token623 ':' [' ','(',')',' ','-','>',' ','[',Char.ofNat 39]
    f suffix ": () -> ['" rfl (by avoidChar623)
  rw [e]
  simp [readDeclaration,unframe_append623,body,header,field,suffix,fields,named,result,
    unframe_only_suffix623,ident,hn,hb,hf,e]

theorem callback_written (c : String) (body : BodyRow) (hc : identifier c = true)
    (hb : match body with
      | .pure => True
      | .operation f o => identifier f = true ∧ identifier o = true) :
    readCallback (callbackText c body.text) = some (c,body) := by
  have delim := splitFirst_after_clean_token623 ' ' ['(',')',' ','=',' '] c body.text
    " () = " rfl (by avoidChar623)
  have short : callbackText c body.text = "my " ++ (c ++ " () = " ++ body.text) := by
    simp [callbackText,String.append_assoc]
  rw [short]
  simp [readCallback,unframe_only_prefix623,delim,ident,hc,body_written body hb,short]

theorem construction_written (a n f c : String)
    (ha : identifier a = true) (hn : identifier n = true)
    (hf : identifier f = true) (hc : identifier c = true) :
    readConstruction (constructionText a n f c) = some (a,n,f,c) := by
  let fields := f ++ ": " ++ c
  let whole := n ++ " { " ++ fields
  let body := a ++ " = " ++ whole
  have e : constructionText a n f c = "my " ++ body ++ " }" := by
    simp [constructionText,body,whole,fields,String.append_assoc]
  have bind := splitFirst_after_clean_token623 ' ' ['=',' '] a whole " = " rfl (by avoidChar623)
  have kind := splitFirst_after_clean_token623 ' ' ['{',' '] n fields " { " rfl (by avoidChar623)
  have call := split2_clean_tokens623 ':' [' '] f c ": " rfl (by avoidChar623) (by avoidChar623)
  rw [e]
  simp [readConstruction,unframe_append623,body,whole,fields,bind,kind,call,ident,ha,hn,hf,hc,e]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
