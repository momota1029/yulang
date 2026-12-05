import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperPriority655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

def upperSeed655 (x : BoundRow655) : RowKey := .seed x.callbackAt
def upperSource655 (x : BoundRow655) : RowKey := .copiedSource x.constructorAt
def upperActual655 (x : BoundRow655) : RowKey := .argument x.argumentAt

def upperArgumentFlows655 (x : BoundRow655) : List (RowKey × RowKey) :=
  [(upperSeed655 x,upperSource655 x),(upperSource655 x,upperActual655 x),
    (upperActual655 x,upperSource655 x)]

def UpperArgumentModel655 (x : BoundRow655) (r : GlobalRows) : Prop :=
  r (upperSeed655 x) = x.body.seed ∧
  subRow x.body.seed (r (upperSource655 x)) ∧
  r (upperActual655 x) = r (upperSource655 x)

theorem upper_argument_model_exact655 (x : BoundRow655) (r : GlobalRows) :
    UpperArgumentModel655 x r ↔
      r (upperSeed655 x) = x.body.seed ∧ GlobalModel (upperArgumentFlows655 x) r := by
  simp only [UpperArgumentModel655,GlobalModel,upperArgumentFlows655,List.mem_cons,
    List.not_mem_nil,or_false,or_imp,forall_and,forall_eq]
  constructor
  · rintro ⟨seed,lo,eq⟩
    refine ⟨seed,seed.symm ▸ lo,?_,?_⟩
    · exact fun _ h => eq.symm ▸ h
    · exact fun _ h => eq ▸ h
  · rintro ⟨seed,lo,fwd,rev⟩
    exact ⟨seed,seed ▸ lo,subRow_antisymm rev fwd⟩

inductive AuthoredUpperArgumentFlow655 (x : BoundRow655) : RowKey → RowKey → Prop where
  | effect : AuthoredUpperArgumentFlow655 x (upperSeed655 x) (upperSource655 x)
  | copy : AuthoredUpperArgumentFlow655 x (upperSource655 x) (upperActual655 x)
  | back : AuthoredUpperArgumentFlow655 x (upperActual655 x) (upperSource655 x)

theorem upper_argument_flow_exact655 (x : BoundRow655) (u v : RowKey) :
    (u,v) ∈ upperArgumentFlows655 x ↔ AuthoredUpperArgumentFlow655 x u v := by
  constructor
  · intro e
    simp only [upperArgumentFlows655,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with eq | eq | eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .effect
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .copy
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .back
  · intro auth
    cases auth <;> simp [upperArgumentFlows655]

theorem no_role_end_in_upper_wire655 (x : BoundRow655) (u : RowKey) (s : FileSite) :
    (u,.head s) ∉ upperArgumentFlows655 x ∧
    (.binder s,u) ∉ upperArgumentFlows655 x := by
  constructor <;> intro wrong <;>
    cases (upper_argument_flow_exact655 x _ _).mp wrong

structure UpperConsumerWire655 where
  memberName : UpperToken655
  memberBody : UpperToken655
  seed : RowKey
  rowEdges : List (RowKey × RowKey)
  deriving DecidableEq, Repr

def mkUpperWire655 (x : BoundRow655) (n b : UpperToken655) : UpperConsumerWire655 :=
  ⟨n,b,upperSeed655 x,upperArgumentFlows655 x⟩

def readUpperWire655 : UpperAnswer655 → Option UpperConsumerWire655
  | .checked _ x (.field n b) => some (mkUpperWire655 x n b)
  | .checked _ x (.companion n b _ _) => some (mkUpperWire655 x n b)
  | _ => none

def UpperWireWritten655 (a : UpperAnswer655) (w : UpperConsumerWire655) : Prop :=
  ∃ st x n b,
    ((a = .checked st x (.field n b)) ∨
     (∃ f et, a = .checked st x (.companion n b f et))) ∧
    w.memberName = n ∧ w.memberBody = b ∧ w.seed = upperSeed655 x ∧
    w.rowEdges = upperArgumentFlows655 x

theorem upper_wire_exact655 (a : UpperAnswer655) (w : UpperConsumerWire655) :
    readUpperWire655 a = some w ↔ UpperWireWritten655 a w := by
  constructor
  · intro rd
    cases a with
    | staticRejected _ => contradiction
    | checked st x p =>
      cases p with
      | field n b =>
        cases Option.some.inj rd
        exact ⟨st,x,n,b,.inl rfl,rfl,rfl,rfl,rfl⟩
      | companion n b f et =>
        cases Option.some.inj rd
        exact ⟨st,x,n,b,.inr ⟨f,et,rfl⟩,rfl,rfl,rfl,rfl⟩
      | collision _ _ _ => contradiction
  · rintro ⟨st,x,n,b,source,en,eb,es,er⟩
    have tape : w = mkUpperWire655 x n b := by cases w; simp_all [mkUpperWire655]
    rcases source with rfl | ⟨_,_,rfl⟩
    · simp [readUpperWire655,tape]
    · simp [readUpperWire655,tape]

theorem upper_collision_no_consumer655 (s : UpperStatic655) (x : BoundRow655)
    (f m tag : UpperToken655) :
    readUpperWire655 (.checked s x (.collision f m tag)) = none := rfl

theorem upper_wire_when_callable655 (a : UpperAnswer655) :
    (readUpperWire655 a).isSome = a.callable := by
  cases a with
  | staticRejected _ => rfl
  | checked st x p => cases p <;> rfl

theorem checked_upper_wire_original655 {files : List OriginalFile} {q : OriginalOccurrence}
    {f : Frontier655} {a : UpperAnswer655} {w : UpperConsumerWire655}
    (front : FrontierWritten655 files q f) (answer : UpperAnswerWritten655 files f.entry q a)
    (wire : readUpperWire655 a = some w) :
    (∃ x, w.seed = upperSeed655 x ∧ w.rowEdges = upperArgumentFlows655 x ∧
        ∀ r, UpperArgumentModel655 x r ↔
          r w.seed = x.body.seed ∧ GlobalModel w.rowEdges r) ∧
    WindowInOriginal files w.memberName.spelling.toUTF8 w.memberName.site ∧
    WindowInOriginal files w.memberBody.spelling.toUTF8 w.memberBody.site := by
  have uniq := front.1.2.1
  have fileMem : f.entry.file ∈ files.filter (fun x => x.path == q.path) := by simp [uniq]
  have sameFile := beq_iff_eq.mp (List.mem_filter.mp fileMem).2
  have cert {t : UpperToken655} (sl : sliceWritten f.entry.file t.site t.spelling) :
      WindowInOriginal files t.spelling.toUTF8 t.site := by
    exact ⟨f.entry.file,by rw [sl.1,sameFile]; exact uniq,sl.2.1,sl.2.2.1,sl.2.2.2⟩
  obtain ⟨st,x,n,b,source,en,eb,es,er⟩ := (upper_wire_exact655 _ _).mp wire
  refine ⟨⟨x,es,er,fun r => by rw [es,er]; exact upper_argument_model_exact655 x r⟩,?_⟩
  rw [en,eb]
  rcases source with rfl | ⟨f',e',rfl⟩
  · exact ⟨cert (answer.2.2.2.2 n List.mem_cons_self),
      cert (answer.2.2.2.2 b (by simp [MemberChoice655.tokens]))⟩
  · exact ⟨cert (answer.2.2.2.2 n List.mem_cons_self),
      cert (answer.2.2.2.2 b (by simp [MemberChoice655.tokens]))⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
