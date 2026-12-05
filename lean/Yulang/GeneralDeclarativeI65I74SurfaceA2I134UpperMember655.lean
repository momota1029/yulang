import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperArgument655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure UpperToken655 where
  site : FileSite
  spelling : String
  deriving DecidableEq, Repr

def literalMember655 (t : UpperTerminal655) (f : FieldLit) : UpperToken655 :=
  ⟨tokenSite t.block (t.parts.beforeReceiver ++ "{") f.field,f.field⟩

def literalBody655 (t : UpperTerminal655) (f : FieldLit) : UpperToken655 :=
  let s := (Body.string f.body).emit
  ⟨tokenSite t.block (t.parts.beforeReceiver ++ "{" ++ f.field ++ ": \\" ++ f.binder ++ " -> ") s,s⟩

def writtenOwnerBlocks655 (e : ReadEntry) (n : String) : List Block :=
  e.core.dropLast.filter (fun b => b.text.startsWith ("struct " ++ n ++ " "))

def writtenEnumBlocks655 (e : ReadEntry) (n : String) : List Block :=
  e.core.dropLast.filter (fun b => b.text.startsWith ("enum " ++ n ++ " "))

def parseCompanionBlock655 (b : Block) : Option CompanionLit :=
  (readCompanion b.text).filter (fun c => decide (c.Lex ∧ c.emit = b.text))

def WrittenCompanion655 (b : Block) (c : CompanionLit) : Prop :=
  readCompanion b.text = some c ∧ c.Lex ∧ c.emit = b.text

theorem companion_block_exact655 (b : Block) (c : CompanionLit) :
    parseCompanionBlock655 b = some c ↔ WrittenCompanion655 b c := by
  simp [parseCompanionBlock655,WrittenCompanion655,Option.filter_eq_some_iff]

def ownerFits655 (v : NomLit) (c : CompanionLit) : Prop :=
  v.owner = c.owner ∧ v.label = c.label ∧ v.inputEnum = c.inputEnum

instance (v c) : Decidable (ownerFits655 v c) := by unfold ownerFits655; infer_instance

def nominalEnumText655 (v : NomLit) : String := "enum " ++ v.inputEnum ++ " = " ++ v.tag

structure NominalDeclaration655 where
  owner : Block
  declaration : CompanionLit
  enumeration : Block
  deriving DecidableEq, Repr

def readNominalDeclaration655 (e : ReadEntry) (v : NomLit) : Option NominalDeclaration655 := do
  let ob ← unique (writtenOwnerBlocks655 e v.owner)
  let c ← parseCompanionBlock655 ob
  let eb ← unique (writtenEnumBlocks655 e v.inputEnum)
  if ownerFits655 v c ∧ eb.text = nominalEnumText655 v then some ⟨ob,c,eb⟩ else none

def NominalDeclarationWritten655 (e : ReadEntry) (v : NomLit) (d : NominalDeclaration655) : Prop :=
  writtenOwnerBlocks655 e v.owner = [d.owner] ∧ WrittenCompanion655 d.owner d.declaration ∧
  ownerFits655 v d.declaration ∧ writtenEnumBlocks655 e v.inputEnum = [d.enumeration] ∧
  d.enumeration.text = nominalEnumText655 v

theorem nominal_declaration_exact655 (e : ReadEntry) (v : NomLit) (d : NominalDeclaration655) :
    readNominalDeclaration655 e v = some d ↔ NominalDeclarationWritten655 e v d := by
  constructor
  · intro h
    simp only [readNominalDeclaration655,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨ob,own,c,cd,eb,en,rest⟩ := h
    split at rest
    · rename_i test
      cases Option.some.inj rest
      exact ⟨(unique_exact _ _).mp own,(companion_block_exact655 _ _).mp cd,test.1,
        (unique_exact _ _).mp en,test.2⟩
    · contradiction
  · rintro ⟨ob,cd,fit,eb,tag⟩
    have raw := (companion_block_exact655 _ _).mpr cd
    cases d
    dsimp only at ob cd fit eb tag raw
    simp [readNominalDeclaration655,(unique_exact _ _).mpr ob,raw,
      (unique_exact _ _).mpr eb,fit,tag]

def nominalField655 (d : NominalDeclaration655) : UpperToken655 :=
  let c := d.declaration
  ⟨tokenSite d.owner ("struct " ++ c.owner ++ " { ") c.label,c.label⟩

def companionMember655 (d : NominalDeclaration655) : UpperToken655 :=
  let c := d.declaration
  ⟨tokenSite d.owner (c.header ++ "\n" ++ c.methodPrefix) c.method,c.method⟩

def companionBody655 (d : NominalDeclaration655) : UpperToken655 :=
  let c := d.declaration
  let s := (Body.string c.body).emit
  ⟨tokenSite d.owner (c.header ++ "\n" ++ c.methodPrefix ++ c.method ++ " " ++
    c.argumentBinder ++ " = ") s,s⟩

def nominalTag655 (v : NomLit) (d : NominalDeclaration655) : UpperToken655 :=
  ⟨tokenSite d.enumeration ("enum " ++ v.inputEnum ++ " = ") v.tag,v.tag⟩

inductive MemberChoice655 where
  | field (name body : UpperToken655)
  | companion (name body fieldName tag : UpperToken655)
  | collision (fieldName methodName tag : UpperToken655)
  deriving DecidableEq, Repr

def MemberChoice655.tokens : MemberChoice655 → List UpperToken655
  | .field name body => [name,body]
  | .companion name body fieldName tag => [name,body,fieldName,tag]
  | .collision fieldName methodName tag => [fieldName,methodName,tag]

def selectNominal655 (n : NomLit) (d : NominalDeclaration655) (req : String) : MemberChoice655 :=
  if d.declaration.label = req then
    .collision (nominalField655 d) (companionMember655 d) (nominalTag655 n d)
  else
    .companion (companionMember655 d) (companionBody655 d) (nominalField655 d) (nominalTag655 n d)

def readUpperChoice655 (e : ReadEntry) (t : UpperTerminal655) : Option MemberChoice655 :=
  match t.receiver with
  | .field f =>
    if f.field = t.parts.method then some (.field (literalMember655 t f) (literalBody655 t f))
    else none
  | .nominal n => do
    let d ← readNominalDeclaration655 e n
    if d.declaration.method = t.parts.method then some (selectNominal655 n d t.parts.method)
    else none

def NominalChoiceWritten655 (n : NomLit) (d : NominalDeclaration655) (m : String)
    (out : MemberChoice655) : Prop :=
  (d.declaration.label = m ∧
    out = .collision (nominalField655 d) (companionMember655 d) (nominalTag655 n d)) ∨
  (d.declaration.label ≠ m ∧ out = .companion (companionMember655 d) (companionBody655 d)
    (nominalField655 d) (nominalTag655 n d))

theorem nominal_choice_exact655 (n : NomLit) (d : NominalDeclaration655) (m : String)
    (out : MemberChoice655) :
    selectNominal655 n d m = out ↔ NominalChoiceWritten655 n d m out := by
  by_cases h : d.declaration.label = m <;>
    simp [selectNominal655,NominalChoiceWritten655,h,eq_comm]

def UpperChoiceWritten655 (e : ReadEntry) (t : UpperTerminal655) (out : MemberChoice655) : Prop :=
  match t.receiver with
  | .field f =>
    f.field = t.parts.method ∧ out = .field (literalMember655 t f) (literalBody655 t f)
  | .nominal v =>
    ∃ d, NominalDeclarationWritten655 e v d ∧ d.declaration.method = t.parts.method ∧
      NominalChoiceWritten655 v d t.parts.method out

theorem upper_choice_exact655 (e : ReadEntry) (t : UpperTerminal655) (out : MemberChoice655) :
    readUpperChoice655 e t = some out ↔ UpperChoiceWritten655 e t out := by
  cases receiver : t.receiver with
  | field f =>
    by_cases found : f.field = t.parts.method <;>
      simp [readUpperChoice655,UpperChoiceWritten655,receiver,found,eq_comm]
  | nominal n =>
    simp only [readUpperChoice655,UpperChoiceWritten655,receiver,Option.bind_eq_bind,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨d,rd,go⟩
      split at go
      · rename_i found
        exact ⟨d,(nominal_declaration_exact655 _ _ _).mp rd,found,
          (nominal_choice_exact655 _ _ _ _).mp (Option.some.inj go)⟩
      · contradiction
    · rintro ⟨d,rd,found,h⟩
      exact ⟨d,(nominal_declaration_exact655 _ _ _).mpr rd,by
        simp [found,(nominal_choice_exact655 _ _ _ _).mpr h]⟩

def checkMemberTokens655 (f : OriginalFile) (out : MemberChoice655) : Bool :=
  out.tokens.all (fun t => checkToken f t.site t.spelling)

def MemberTokensWritten655 (f : OriginalFile) (out : MemberChoice655) : Prop :=
  ∀ t ∈ out.tokens, sliceWritten f t.site t.spelling

theorem member_tokens_exact655 (f : OriginalFile) (out : MemberChoice655) :
    checkMemberTokens655 f out = true ↔ MemberTokensWritten655 f out := by
  simp only [checkMemberTokens655,MemberTokensWritten655,List.all_eq_true,check_token_exact,sliceWritten]

def readLocatedChoice655 (e : ReadEntry) (t : UpperTerminal655) : Option MemberChoice655 := do
  let c ← readUpperChoice655 e t
  if checkMemberTokens655 e.file c then some c else none

theorem located_choice_exact655 (e : ReadEntry) (t : UpperTerminal655) (out : MemberChoice655) :
    readLocatedChoice655 e t = some out ↔
      UpperChoiceWritten655 e t out ∧ MemberTokensWritten655 e.file out := by
  constructor
  · intro rd
    obtain ⟨c,x,y⟩ := Option.bind_eq_some_iff.mp rd
    split at y
    · rename_i checked
      cases Option.some.inj y
      exact ⟨(upper_choice_exact655 _ _ _).mp x,(member_tokens_exact655 _ _).mp checked⟩
    · contradiction
  · rintro ⟨w,tokens⟩
    simp [readLocatedChoice655,(upper_choice_exact655 _ _ _).mpr w,
      (member_tokens_exact655 _ _).mpr tokens]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
