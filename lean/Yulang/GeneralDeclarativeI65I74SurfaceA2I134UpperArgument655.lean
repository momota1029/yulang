import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperEnvelope655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure BoundRow655 where
  nominal : String
  declarationBinder : String
  field : String
  callback : String
  body : BodyRow
  argumentAt : FileSite
  declarationAt : FileSite
  fieldAt : FileSite
  constructorAt : FileSite
  callbackAt : FileSite
  operationAt : Option (FileSite × FileSite)
  deriving DecidableEq, Repr

def boundRow655 (t : UpperTerminal655) (ctor decl fn : Block) (a n p cb v : String)
    (body : BodyRow) (op : Option (Located (String × String))) : BoundRow655 :=
  let pre := "struct " ++ n ++ " "
  ⟨n,v,p,cb,body,t.argumentAt,tokenSite decl pre ("'" ++ v),
    tokenSite decl (pre ++ "'" ++ v ++ " { " ++ p ++ ": () -> [") ("'" ++ v),
    tokenSite ctor ("my " ++ a ++ " = ") n,tokenSite fn ("my " ++ cb ++ " () = ") body.text,
    op.map fun (b,fam,name) => (tokenSite b "act " fam,tokenSite b ("act " ++ fam ++ ":\n    our ") name)⟩

def checkRowOperation655 (f : OriginalFile) (a : BoundRow655) : Bool :=
  match a.operationAt,a.body with
  | none,.pure => true
  | some (x,y),.operation fam op => checkToken f x fam && checkToken f y op
  | _,_ => false

def WrittenRowOperation655 (f : OriginalFile) (a : BoundRow655) : Prop :=
  match a.operationAt,a.body with
  | none,.pure => True
  | some (x,y),.operation fam op => sliceWritten f x fam ∧ sliceWritten f y op
  | _,_ => False

theorem upper_row_operation_exact655 (f : OriginalFile) (a : BoundRow655) :
    checkRowOperation655 f a = true ↔ WrittenRowOperation655 f a := by
  cases x : a.operationAt <;> cases y : a.body <;>
    simp [checkRowOperation655,WrittenRowOperation655,x,y,Bool.and_eq_true,sliceWritten,check_token_exact]

def checkBoundRow655 (f : OriginalFile) (t : UpperTerminal655) (a : BoundRow655) : Bool :=
  checkToken f a.argumentAt t.parts.argument &&
  checkToken f a.declarationAt ("'" ++ a.declarationBinder) &&
  checkToken f a.fieldAt ("'" ++ a.declarationBinder) &&
  checkToken f a.constructorAt a.nominal &&
  checkToken f a.callbackAt a.body.text && checkRowOperation655 f a

def BoundRowWindows655 (f : OriginalFile) (t : UpperTerminal655) (a : BoundRow655) : Prop :=
  sliceWritten f a.argumentAt t.parts.argument ∧
  sliceWritten f a.declarationAt ("'" ++ a.declarationBinder) ∧
  sliceWritten f a.fieldAt ("'" ++ a.declarationBinder) ∧
  sliceWritten f a.constructorAt a.nominal ∧
  sliceWritten f a.callbackAt a.body.text ∧ WrittenRowOperation655 f a

theorem bound_row_windows_exact655 (f : OriginalFile) (t : UpperTerminal655) (a : BoundRow655) :
    checkBoundRow655 f t a = true ↔ BoundRowWindows655 f t a := by
  simp only [checkBoundRow655,Bool.and_eq_true,check_token_exact,upper_row_operation_exact655,
    BoundRowWindows655,sliceWritten,and_assoc]

def boundConstructor655 (e : ReadEntry) (t : UpperTerminal655) :=
  (readsAt readConstruction e.core.dropLast).filter (fun x => x.2.1 == t.parts.argument)
def boundDeclaration655 (e : ReadEntry) (n : String) :=
  (readsAt readDeclaration e.core.dropLast).filter (fun x => x.2.1 == n)
def boundCallback655 (e : ReadEntry) (n : String) :=
  (readsAt readCallback e.core.dropLast).filter (fun x => x.2.1 == n)

def readBoundRow655 (e : ReadEntry) (t : UpperTerminal655) : Option BoundRow655 := do
  let (ctor,(a,n,p,c)) ← unique (boundConstructor655 e t)
  let (decl,(_,v,field)) ← unique (boundDeclaration655 e n)
  let (fn,(_,body)) ← unique (boundCallback655 e c)
  let op ← operationFor e.core.dropLast body
  let ret := boundRow655 t ctor decl fn a n p c v body op
  if field = p ∧ decl.origin.row < ctor.origin.row ∧ fn.origin.row < ctor.origin.row ∧
        op.all (fun x => decide (x.1.origin.row < fn.origin.row)) = true ∧
        checkBoundRow655 e.file t ret = true then some ret
  else none

/-- The upper receiver is not used to discover this source row. The
original terminal contributes only the argument spelling and its span. -/
def BoundRowWritten655 (e : ReadEntry) (t : UpperTerminal655) (out : BoundRow655) : Prop :=
  ∃ ctor a n p c decl n' v f fn c' b op,
    boundConstructor655 e t = [(ctor,a,n,p,c)] ∧
    boundDeclaration655 e n = [(decl,n',v,f)] ∧
    boundCallback655 e c = [(fn,c',b)] ∧ OperationWritten e.core.dropLast b op ∧
    f = p ∧ decl.origin.row < ctor.origin.row ∧ fn.origin.row < ctor.origin.row ∧
    OperationBefore op fn ∧ out = boundRow655 t ctor decl fn a n p c v b op ∧
    BoundRowWindows655 e.file t out

theorem bound_row_exact655 (e : ReadEntry) (t : UpperTerminal655) (a : BoundRow655) :
    readBoundRow655 e t = some a ↔ BoundRowWritten655 e t a := by
  constructor
  · intro rd
    simp only [readBoundRow655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨⟨ctor,u,n,p,c⟩,ctr,rest⟩ := rd
    dsimp only at rest
    obtain ⟨⟨decl,n',v,f⟩,dr,rest⟩ := rest
    dsimp only at rest
    obtain ⟨⟨fn,c',b⟩,br,op,oper,res⟩ := rest
    split at res
    · rename_i ok
      cases Option.some.inj res
      exact ⟨ctor,u,n,p,c,decl,n',v,f,fn,c',b,op,
        (unique_exact _ _).mp ctr,(unique_exact _ _).mp dr,(unique_exact _ _).mp br,
        (operation_source_exact _ _ _).mp oper,ok.1,ok.2.1,ok.2.2.1,
        (operation_before_exact _ _).mp ok.2.2.2.1,rfl,
        (bound_row_windows_exact655 _ _ _).mp ok.2.2.2.2⟩
    · contradiction
  · rintro ⟨ctor,u,n,p,c,decl,n',v,f,fn,c',b,op,ctr,dr,br,oper,h,fo,bo,oo,rfl,w⟩
    have hr := (bound_row_windows_exact655 _ _ _).mpr w
    simp [readBoundRow655,(unique_exact _ _).mpr ctr,(unique_exact _ _).mpr dr,
      (unique_exact _ _).mpr br,(operation_source_exact _ _ _).mpr oper,
      h,fo,bo,(operation_before_exact _ _).mpr oo,hr]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
