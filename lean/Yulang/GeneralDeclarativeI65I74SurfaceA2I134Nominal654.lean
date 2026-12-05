import Yulang.GeneralDeclarativeI65I74SurfaceA2I134NominalType654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

structure NominalMember654 where
  output : OriginalOutput654
  enumRow : Nat
  tag : String
  method : NameWindow
  bodyAt : FileSite
  bodyDefaulted : Bool
  deriving DecidableEq, Repr

def ClosedNominalRoleBound (r : Role2) (req slot : String) (dflt : Option String) : Prop :=
  r.arity = 2 ∧ r.declaration.method = req ∧ r.declaration.returns = slot ∧
    r.declaration.types = [(slot,dflt)]

instance (r : Role2) (req slot : String) (dflt : Option String) :
    Decidable (ClosedNominalRoleBound r req slot dflt) := by unfold ClosedNominalRoleBound; infer_instance

def readonlyNominalMethod (files : List OriginalFile) (rb : Block) (r : Role2)
    (h : WhereCandidate654) (req : String) (value : Body) : Option (NameWindow × FileSite × Bool) := do
  match h.methods.own.filter (fun w => w.name == req) with
  | [n] => return ⟨n,← readTermAt files n value,false⟩
  | [] =>
    if r.declaration.defaultBody = some (req,value) then
      let n := fallbackMethodName rb r
      return ⟨n,← readTermAt files n value,true⟩
    else none
  | _ => none

def NominalMethodWritten (files : List OriginalFile) (rb : Block) (r : Role2)
    (h : WhereCandidate654) (req : String) (value : Body)
    (n : NameWindow) (s : FileSite) (dflt : Bool) : Prop :=
  OriginalTermAt files n value s ∧
    ((h.methods.own.filter (fun w => w.name == req) = [n] ∧ dflt = false) ∨
      (h.methods.own.filter (fun w => w.name == req) = [] ∧
        r.declaration.defaultBody = some (req,value) ∧ n = fallbackMethodName rb r ∧ dflt = true))

theorem nominal_method_exact (files : List OriginalFile) (rb : Block) (r : Role2)
    (h : WhereCandidate654) (req : String) (value : Body)
    (n : NameWindow) (s : FileSite) (dflt : Bool) :
    readonlyNominalMethod files rb r h req value = some (n,s,dflt) ↔
      NominalMethodWritten files rb r h req value n s dflt := by
  constructor
  · intro scanned
    unfold readonlyNominalMethod at scanned
    split at scanned
    next x one =>
      obtain ⟨atSite,check,eq⟩ := Option.bind_eq_some_iff.mp scanned
      cases Option.some.inj eq
      exact ⟨(term_at_exact _ _ _ _).mp check,Or.inl ⟨one,rfl⟩⟩
    next empty =>
      split at scanned
      · rename_i defn
        obtain ⟨atSite,check,eq⟩ := Option.bind_eq_some_iff.mp scanned
        cases Option.some.inj eq
        exact ⟨(term_at_exact _ _ _ _).mp check,Or.inr ⟨empty,defn,rfl,rfl⟩⟩
      · contradiction
    next => contradiction
  · rintro ⟨original,one⟩
    have read := (term_at_exact _ _ _ _).mpr original
    rcases one with ⟨just,rfl⟩ | ⟨empty,decl,rfl,rfl⟩
    · simp [readonlyNominalMethod,just,read]
    · simp [readonlyNominalMethod,empty,decl,read]

/-- A closed nominal-valued literal role with one declared output. A
written nominal output is read from the selected impl, or taken from the
role default if the impl output list is absent. The result is compared
with the real enum tag and the original authored method body. -/
def readNominalMember (files : List OriginalFile) (e : ReadEntry) (p : PreludePacket)
    (h : WhereCandidate654) (request : String) : Option NominalMember654 := do
  let (rb,decl) ← unique (knownBinaryRole e h.head.head.role)
  let [(slot,dflt)] := decl.declaration.types | none
  if ClosedNominalRoleBound decl request slot dflt then
    let (_,ib) ← unique (matchingOriginalRow (staticChildSites e) h.methods)
    let out ← readOriginalOutput files rb ib slot dflt
    let (i,tag) ← getEnum p.source out.nominal
    let (n,body,fromRole) ← readonlyNominalMethod files rb decl h request (.ctor out.nominal tag)
    return ⟨out,i,tag,n,body,fromRole⟩
  else none

def NominalMemberWritten (files : List OriginalFile) (e : ReadEntry) (p : PreludePacket)
    (h : WhereCandidate654) (request : String) (out : NominalMember654) : Prop :=
  ∃ rb decl src slot dflt,
    knownBinaryRole e h.head.head.role = [(rb,decl)] ∧
    ClosedNominalRoleBound decl request slot dflt ∧
    RowsWithMethodsWritten h.methods (staticChildSites e) [src] ∧
    OriginalOutputWritten files rb src.2 slot dflt out.output ∧
    EnumWritten p.source out.output.nominal out.tag out.enumRow ∧
    NominalMethodWritten files rb decl h request (.ctor out.output.nominal out.tag)
      out.method out.bodyAt out.bodyDefaulted

theorem nominal_member_exact (files : List OriginalFile) (e : ReadEntry) (p : PreludePacket)
    (h : WhereCandidate654) (request : String) (out : NominalMember654) :
    readNominalMember files e p h request = some out ↔ NominalMemberWritten files e p h request out := by
  constructor
  · intro read
    unfold readNominalMember at read
    obtain ⟨⟨rb,r⟩,role,claim⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at claim
    split at claim
    next slot dflt types =>
      split at claim
      · rename_i bound
        obtain ⟨⟨f,ib⟩,chosen,ot,rt,⟨ix,tag⟩,en,⟨n,atSite,byDefault⟩,literal,eq⟩ := by
          simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using claim
        cases Option.some.inj eq
        exact ⟨rb,r,(f,ib),slot,dflt,(unique_exact _ _).mp role,bound,
          (rows_with_methods_exact _ _ _).mp ((unique_exact _ _).mp chosen),
          (original_output_exact _ _ _ _ _ _).mp rt,(enum_lookup_iff _ _ _ _).mp en,
          (nominal_method_exact _ _ _ _ _ _ _ _ _).mp literal⟩
      · contradiction
    next => contradiction
  · rintro ⟨rb,r,⟨f,ib⟩,slot,dflt,one,bound,source,output,enum,body⟩
    have chosen := (unique_exact _ _).mpr ((rows_with_methods_exact _ _ _).mpr source)
    have role := (unique_exact _ _).mpr one
    have ot := (original_output_exact _ _ _ _ _ _).mpr output
    have en := (enum_lookup_iff _ _ _ _).mpr enum
    have bd := (nominal_method_exact _ _ _ _ _ _ _ _ _).mpr body
    cases out
    dsimp only at *
    simp [readNominalMember,chosen,role,ot,en,bd,bound,bound.2.2.2]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
