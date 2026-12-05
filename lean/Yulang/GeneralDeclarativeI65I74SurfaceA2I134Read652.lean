import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Lex652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

structure ArgumentRead where
  nominal : String
  declaredBinder : String
  field : String
  callback : String
  body : BodyRow
  call : RowCall
  callSite : FileSite
  argumentSite : FileSite
  declarationSite : FileSite
  fieldRowSite : FileSite
  constructorSite : FileSite
  callbackSite : FileSite
  operationDecl : Option (FileSite × FileSite)
  deriving DecidableEq, Repr

def ArgumentRead.operationsValid (a : ArgumentRead) (f : OriginalFile) : Bool :=
  match a.operationDecl,a.body with
  | none,.pure => true
  | some (famAt,nameAt),.operation fam name =>
    checkToken f famAt fam && checkToken f nameAt name
  | _,_ => false

def ArgumentRead.validWindows (a : ArgumentRead) (f : OriginalFile) : Bool :=
  checkToken f a.callSite a.call.text &&
  checkToken f a.argumentSite a.call.argument &&
  checkToken f a.declarationSite ("'" ++ a.declaredBinder) &&
  checkToken f a.fieldRowSite ("'" ++ a.declaredBinder) &&
  checkToken f a.constructorSite a.nominal &&
  checkToken f a.callbackSite a.body.text &&
  a.operationsValid f

structure HeadRead where
  head : RowHead
  headerSite : FileSite
  binderSite : FileSite
  deriving DecidableEq, Repr

abbrev Located (α : Type) := Block × α

def readsAt (reader : String → Option α) (bs : List Block) : List (Located α) :=
  bs.filterMap fun b => (reader b.text).map (b, ·)

theorem in_readsAt (reader : String → Option α) (bs : List Block) (b : Block) (x : α) :
    (b,x) ∈ readsAt reader bs ↔ b ∈ bs ∧ reader b.text = some x := by
  simp only [readsAt, List.mem_filterMap]
  constructor
  · rintro ⟨b',hb',he⟩
    cases h : reader b'.text with
    | none => simp [h] at he
    | some x' =>
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨hb',h⟩
  · rintro ⟨hb,hx⟩
    exact ⟨b,hb,by simp [hx]⟩

def operationFor (bs : List Block) (body : BodyRow) : Option (Option (Located (String × String))) :=
  match body with
  | .pure => some none
  | .operation fam op => do
    let decl ← unique ((readsAt readAct bs).filter (fun x => x.2.1 == fam))
    if decl.2.2 == op then some (some decl) else none

/-- No solver uses this source relation: the operation must be declared by
the one actually written family, with exactly the requested operation name. -/
def OperationWritten (bs : List Block) (body : BodyRow) :
    Option (Located (String × String)) → Prop
  | none => body = .pure
  | some (b,f,o) =>
    body = .operation f o ∧
      (readsAt readAct bs).filter (fun x => x.2.1 == f) = [(b,f,o)]

theorem operation_source_exact (bs : List Block) (body : BodyRow)
    (decl : Option (Located (String × String))) :
    operationFor bs body = some decl ↔ OperationWritten bs body decl := by
  cases body with
  | pure => cases decl <;> simp [operationFor,OperationWritten]
  | operation fam op =>
    constructor
    · intro read
      change (unique ((readsAt readAct bs).filter (fun x => x.2.1 == fam))).bind
        (fun d => if d.2.2 == op then some (some d) else none) = some decl at read
      obtain ⟨⟨b,f,o⟩,pick,out⟩ := Option.bind_eq_some_iff.mp read
      have one := (unique_exact _ _).mp pick
      have hn : (b,f,o) ∈ (readsAt readAct bs).filter (fun x => x.2.1 == fam) := by
        rw [one]
        exact List.mem_cons_self
      have ef : f = fam := beq_iff_eq.mp (List.mem_filter.mp hn).2
      split at out
      · rename_i check
        have eo : o = op := beq_iff_eq.mp check
        have eq := Option.some.inj out
        subst decl
        subst f
        subst o
        exact ⟨rfl,one⟩
      · contradiction
    · intro source
      cases decl with
      | none => contradiction
      | some datum =>
        obtain ⟨b,f,o⟩ := datum
        obtain ⟨equal,singleton⟩ := source
        have both := BodyRow.operation.inj equal
        obtain ⟨rfl,rfl⟩ := both
        have pick := (unique_exact _ _).mpr singleton
        simp [operationFor,pick]

def checkedCallBlock (r : ReadEntry) (q : OriginalOccurrence) : Option Block := do
  let tail ← r.core.getLast?
  let (p,c) ← split2 tail.text "\n"
  let lo := tail.origin.lo + p.utf8ByteSize + 1
  let call : Block := ⟨c,⟨tail.origin.path,tail.origin.row+1,lo,lo+c.utf8ByteSize⟩⟩
  if call.origin.row = q.row ∧ call.origin.path = q.path ∧
      checkToken r.file call.origin c = true then some call else none

private def decodeArgument (r : ReadEntry) (q : OriginalOccurrence) : Option ArgumentRead := do
  let cb ← checkedCallBlock r q
  let call ← readCall cb.text
  let before := r.core.dropLast
  let (ctorB, (arg,n,f,c)) ← unique ((readsAt readConstruction before).filter
    (fun x => x.2.1 == call.argument))
  let (declB, (_,v,declField)) ← unique ((readsAt readDeclaration before).filter
    (fun x => x.2.1 == n))
  let (funB, (_,body)) ← unique ((readsAt readCallback before).filter (fun x => x.2.1 == c))
  let op ← operationFor before body
  let declPrefix := "struct " ++ n ++ " "
  let rowPrefix := declPrefix ++ "'" ++ v ++ " { " ++ f ++ ": () -> ["
  let constructorPrefix := "my " ++ arg ++ " = "
  let argumentSite := tokenSite cb call.prefix arg
  let declarationSite := tokenSite declB declPrefix ("'" ++ v)
  let fieldRowSite := tokenSite declB rowPrefix ("'" ++ v)
  let constructorSite := tokenSite ctorB constructorPrefix n
  let callbackSite := tokenSite funB ("my " ++ c ++ " () = ") body.text
  let opInfo := op.map fun (b, fam, name) =>
    (tokenSite b "act " fam,tokenSite b ("act " ++ fam ++ ":\n    our ") name)
  let opOrder : Bool := op.all (fun (x : Located (String × String)) =>
    decide (x.1.origin.row < funB.origin.row))
  let orderOK : Bool := decide (declB.origin.row < ctorB.origin.row) &&
    decide (funB.origin.row < ctorB.origin.row) && opOrder
  if (declField == f) && orderOK
  then some ⟨n,v,f,c,body,call,cb.origin,argumentSite,declarationSite,fieldRowSite,
    constructorSite,callbackSite,opInfo⟩
  else none

def readArgument (r : ReadEntry) (q : OriginalOccurrence) : Option ArgumentRead := do
  let a ← decodeArgument r q
  if a.validWindows r.file then some a else none

theorem read_argument_checks_original_windows (r : ReadEntry) (q : OriginalOccurrence)
    (a : ArgumentRead) (re : readArgument r q = some a) :
    a.validWindows r.file = true := by
  cases decoded : decodeArgument r q with
  | none => simp [readArgument,decoded] at re
  | some x =>
    simp only [readArgument,decoded,bind,Option.bind] at re
    split at re
    · cases Option.some.inj re
      assumption
    · contradiction

def readHead (f : OriginalFile) (b : Block) : Option HeadRead := do
  let first ← (splitAll b.text "\n").head?
  let head ← readRowHead first
  let header := tokenSite b "" first
  let before := head.visibility.text ++ "impl " ++ head.role ++ " " ++ head.first.emit ++
    " (" ++ head.nominal ++ " "
  let binder := tokenSite b before ("'" ++ head.binder)
  if checkToken f header first && checkToken f binder ("'" ++ head.binder) then
    some ⟨head,header,binder⟩
  else none

theorem read_head_checks_original_windows (f : OriginalFile) (b : Block) (h : HeadRead)
    (re : readHead f b = some h) :
    ∃ first, (splitAll b.text "\n").head? = some first ∧ readRowHead first = some h.head ∧
      checkToken f h.headerSite first = true ∧
      checkToken f h.binderSite ("'" ++ h.head.binder) = true := by
  cases line : (splitAll b.text "\n").head? with
  | none => simp [readHead,line] at re
  | some first =>
    cases pattern : readRowHead first with
    | none => simp [readHead,line,pattern] at re
    | some head =>
      simp only [readHead,line,pattern, bind, Option.bind] at re
      split at re
      · rename_i checks
        have each := Bool.and_eq_true_iff.mp checks
        cases Option.some.inj re
        exact ⟨first,rfl,pattern,each.1,each.2⟩
      · contradiction

/-- All matching nominal spellings in directly loaded children, in written
load order. No fit, candidate, row solution, or dispatch result is supplied. -/
def readLoadedHeads (r : ReadEntry) (a : ArgumentRead) : List HeadRead :=
  r.children.flatMap fun c =>
    (c.blocks.filterMap (readHead c.file)).filter (fun h => h.head.nominal == a.nominal)

theorem read_loaded_head_has_parent (r : ReadEntry) (a : ArgumentRead) (h : HeadRead)
    (re : h ∈ readLoadedHeads r a) :
    ∃ c ∈ r.children, ∃ b ∈ c.blocks,
      readHead c.file b = some h ∧ h.head.nominal = a.nominal := by
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp re
  obtain ⟨seen,matchName⟩ := List.mem_filter.mp hm
  obtain ⟨b,hb,decoded⟩ := List.mem_filterMap.mp seen
  exact ⟨c,hc,b,hb,decoded,beq_iff_eq.mp matchName⟩

structure InputRead where
  argument : ArgumentRead
  loaded : List HeadRead
  deriving DecidableEq, Repr

def readInput (files : List OriginalFile) (q : OriginalOccurrence) : Option InputRead := do
  let r ← readEntry files q.path
  let a ← readArgument r q
  pure ⟨a,readLoadedHeads r a⟩

/-- Every accepted lexical packet is read from the named entry, with
from-file byte checks and the exact direct-child roster. The written
entry relation recovers the independently framed original scope. -/
theorem input_read_written_scope (files : List OriginalFile) (q : OriginalOccurrence)
    (p : InputRead) (decoded : readInput files q = some p) :
    ∃ r, EntryReadWritten files q.path r ∧ p.argument.validWindows r.file = true ∧
      p.loaded = readLoadedHeads r p.argument := by
  cases entry : readEntry files q.path with
  | none => simp [readInput,entry] at decoded
  | some r =>
    cases arg : readArgument r q with
    | none => simp [readInput,entry,arg] at decoded
    | some a =>
      simp only [readInput,entry,arg,bind,Option.bind,pure,Option.some.injEq] at decoded
      subst p
      exact ⟨r,(direct_entry_exact _ _ _).mp entry,
        read_argument_checks_original_windows _ _ _ arg,rfl⟩

def InputRead.visible (p : InputRead) : List HeadRead :=
  p.loaded.filter (fun h => h.head.visibility.visible)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
