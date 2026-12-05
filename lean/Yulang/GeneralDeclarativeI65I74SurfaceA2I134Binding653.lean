import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Boundary652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

def sliceWritten (f : OriginalFile) (s : FileSite) (t : String) : Prop :=
  s.path = f.path ∧ s.lo < s.hi ∧ s.hi ≤ f.bytes.size ∧
  f.bytes.extract s.lo s.hi = t.toUTF8

def terminalBlock (tail : Block) (p c : String) : Block :=
  let lo := tail.origin.lo + p.utf8ByteSize + 1
  ⟨c,⟨tail.origin.path,tail.origin.row+1,lo,lo+c.utf8ByteSize⟩⟩

def CallWritten (r : ReadEntry) (q : OriginalOccurrence) (b : Block) : Prop :=
  ∃ tail p c, r.core.getLast? = some tail ∧ split2 tail.text "\n" = some (p,c) ∧
    b = terminalBlock tail p c ∧ b.origin.row = q.row ∧ b.origin.path = q.path ∧
    sliceWritten r.file b.origin c

theorem call_block_exact (r : ReadEntry) (q : OriginalOccurrence) (b : Block) :
    checkedCallBlock r q = some b ↔ CallWritten r q b := by
  change (r.core.getLast?).bind (fun tail => (split2 tail.text "\n").bind fun (p,c) =>
    if (terminalBlock tail p c).origin.row = q.row ∧
       (terminalBlock tail p c).origin.path = q.path ∧
       checkToken r.file (terminalBlock tail p c).origin c = true then
         some (terminalBlock tail p c) else none) = some b ↔ _
  constructor
  · intro h
    obtain ⟨tail,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨p,c⟩,hpc,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i ok
      cases Option.some.inj h
      exact ⟨tail,p,c,ht,hpc,rfl,ok.1,ok.2.1,(check_token_exact _ _ _).mp ok.2.2⟩
    · contradiction
  · rintro ⟨t,p,c,ht,hpc,rfl,hn,hp,hw⟩
    simp [ht,hpc,hn,hp,(check_token_exact _ _ _).mpr hw]

def OperationBefore (op : Option (Located (String × String))) (b : Block) : Prop :=
  ∀ x, op = some x → x.1.origin.row < b.origin.row

theorem operation_before_exact (op : Option (Located (String × String))) (b : Block) :
    op.all (fun x => decide (x.1.origin.row < b.origin.row)) = true ↔
      OperationBefore op b := by
  cases op <;> simp [OperationBefore]

def packet (cb ctor decl fn : Block) (call : RowCall) (arg n f c v : String)
    (body : BodyRow) (op : Option (Located (String × String))) : ArgumentRead :=
  let pre := "struct " ++ n ++ " "
  ⟨n,v,f,c,body,call,cb.origin,tokenSite cb call.prefix arg,
    tokenSite decl pre ("'" ++ v),tokenSite decl (pre ++ "'" ++ v ++ " { " ++ f ++ ": () -> [") ("'" ++ v),
    tokenSite ctor ("my " ++ arg ++ " = ") n,tokenSite fn ("my " ++ c ++ " () = ") body.text,
    op.map fun (b,fam,name) => (tokenSite b "act " fam,tokenSite b ("act " ++ fam ++ ":\n    our ") name)⟩


def OperationWindowsWritten (a : ArgumentRead) (f : OriginalFile) : Prop :=
  match a.operationDecl,a.body with
  | none,.pure => True
  | some (family,operation),.operation fam name =>
    sliceWritten f family fam ∧ sliceWritten f operation name
  | _,_ => False

def ArgumentWindowsWritten (a : ArgumentRead) (f : OriginalFile) : Prop :=
  sliceWritten f a.callSite a.call.text ∧
  sliceWritten f a.argumentSite a.call.argument ∧
  sliceWritten f a.declarationSite ("'" ++ a.declaredBinder) ∧
  sliceWritten f a.fieldRowSite ("'" ++ a.declaredBinder) ∧
  sliceWritten f a.constructorSite a.nominal ∧
  sliceWritten f a.callbackSite a.body.text ∧ OperationWindowsWritten a f

theorem windows_exact (a : ArgumentRead) (f : OriginalFile) :
    a.validWindows f = true ↔ ArgumentWindowsWritten a f := by
  have hop : a.operationsValid f = true ↔ OperationWindowsWritten a f := by
    cases op : a.operationDecl <;> cases body : a.body <;>
      simp [ArgumentRead.operationsValid,OperationWindowsWritten,op,body,sliceWritten,check_token_exact]
  simp only [ArgumentRead.validWindows,Bool.and_eq_true,check_token_exact,ArgumentWindowsWritten,
    sliceWritten,hop,and_assoc]

/-- Independent source relation for the argument. Lexical readers describe
whole written blocks, not elaborated choices, evidence, or dispatch. -/
def ArgumentWritten (r : ReadEntry) (q : OriginalOccurrence) (a : ArgumentRead) : Prop :=
  ∃ cb call ctor arg n f c decl n' v declField fn c' body op,
    CallWritten r q cb ∧ readCall cb.text = some call ∧
    (readsAt readConstruction r.core.dropLast).filter (fun x => x.2.1 == call.argument) =
      [(ctor,arg,n,f,c)] ∧
    (readsAt readDeclaration r.core.dropLast).filter (fun x => x.2.1 == n) =
      [(decl,n',v,declField)] ∧
    (readsAt readCallback r.core.dropLast).filter (fun x => x.2.1 == c) =
      [(fn,c',body)] ∧
    OperationWritten r.core.dropLast body op ∧
    declField = f ∧ decl.origin.row < ctor.origin.row ∧ fn.origin.row < ctor.origin.row ∧
    OperationBefore op fn ∧ a = packet cb ctor decl fn call arg n f c v body op ∧
    ArgumentWindowsWritten a r.file

private def ingress (r : ReadEntry) (q : OriginalOccurrence) : Option ArgumentRead := do
  let cb ← checkedCallBlock r q
  let call ← readCall cb.text
  let before := r.core.dropLast
  let (ctor, (arg,n,f,c)) ← unique ((readsAt readConstruction before).filter
    (fun x => x.2.1 == call.argument))
  let (decl, (_,v,declField)) ← unique ((readsAt readDeclaration before).filter
    (fun x => x.2.1 == n))
  let (fn, (_,body)) ← unique ((readsAt readCallback before).filter (fun x => x.2.1 == c))
  let op ← operationFor before body
  let orderOK : Bool := decide (decl.origin.row < ctor.origin.row) &&
    decide (fn.origin.row < ctor.origin.row) &&
    op.all (fun x => decide (x.1.origin.row < fn.origin.row))
  if (declField == f) && orderOK
  then some (packet cb ctor decl fn call arg n f c v body op)
  else none

private theorem legacy_read_eq (r : ReadEntry) (q : OriginalOccurrence) :
    readArgument r q = ((ingress r q).bind fun t =>
      if t.validWindows r.file then some t else none) := rfl

theorem argument_exact (r : ReadEntry) (q : OriginalOccurrence) (a : ArgumentRead) :
    readArgument r q = some a ↔ ArgumentWritten r q a := by
  rw [legacy_read_eq]
  constructor
  · intro h
    obtain ⟨a',hin,ha⟩ := Option.bind_eq_some_iff.mp h
    split at ha
    · rename_i hw
      cases Option.some.inj ha
      unfold ingress at hin
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hin
      obtain ⟨cb,hcb,call,hcall,⟨ctor,arg,n,f,c⟩,hctor,h⟩ := hin
      dsimp only at h
      obtain ⟨⟨decl,n',v,declField⟩,hdecl,h⟩ := h
      dsimp only at h
      obtain ⟨⟨fn,c',body⟩,hfn,h⟩ := h
      dsimp only at h
      obtain ⟨op,hop,h⟩ := h
      split at h
      · rename_i guard
        cases Option.some.inj h
        have g := Bool.and_eq_true_iff.mp guard
        have order := Bool.and_eq_true_iff.mp g.2
        have left := Bool.and_eq_true_iff.mp order.1
        exact ⟨cb,call,ctor,arg,n,f,c,decl,n',v,declField,fn,c',body,op,
          (call_block_exact _ _ _).mp hcb,hcall,(unique_exact _ _).mp hctor,
          (unique_exact _ _).mp hdecl,(unique_exact _ _).mp hfn,
          (operation_source_exact _ _ _).mp hop,beq_iff_eq.mp g.1,
          of_decide_eq_true left.1,of_decide_eq_true left.2,
          (operation_before_exact _ _).mp order.2,rfl,(windows_exact _ _).mp hw⟩
      · contradiction
    · contradiction
  · rintro ⟨cb,call,ctor,arg,n,f,c,decl,n',v,declField,fn,c',body,op,
      hcb,hcall,hctor,hdecl,hfn,hop,hf,ho₁,ho₂,hopo,rfl,hw⟩
    have hcallB := (call_block_exact _ _ _).mpr hcb
    have hctorB := (unique_exact _ _).mpr hctor
    have hdeclB := (unique_exact _ _).mpr hdecl
    have hfnB := (unique_exact _ _).mpr hfn
    have hopB := (operation_source_exact _ _ _).mpr hop
    have hO := (operation_before_exact _ _).mpr hopo
    simp [ingress,hcallB,hcall,hctorB,hdeclB,hfnB,hopB,hf,ho₁,ho₂,hO,(windows_exact _ _).mpr hw]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
