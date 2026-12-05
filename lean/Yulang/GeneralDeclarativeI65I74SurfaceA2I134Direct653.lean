import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PlainWritten653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

def plainBodyPrefix (m : String) : String := "    our x." ++ m ++ " y = "

structure PlainMethod where
  head : HeadRead
  bodyWindow : FileSite
  body : String
  deriving DecidableEq, Repr

def readPlainMethod (files : List OriginalFile) (h : HeadRead) (m : String) : Option PlainMethod := do
  let f ← unique (files.filter (fun f => f.path == h.headerSite.path))
  let blocks ← readOriginalBlocks f
  let b ← blocks[h.headerSite.row]?
  if readHead f b = some h then
    let [header,line] := splitAll b.text "\n" | none
    let literal ← unframe line (plainBodyPrefix m) ""
    let .string value ← parseBody literal | none
    if line = plainBodyPrefix m ++ (Body.string value).emit then
      let w ← certifySlice files (tokenSite b (header ++ "\n" ++ plainBodyPrefix m)
        (Body.string value).emit) (Body.string value).emit
      return ⟨h,w,value⟩
    else none
  else none

/-- Original literal implementation, with no use of the projected
choice, inferred dictionary, solver, or output. -/
def MethodLiteralWritten (files : List OriginalFile) (h : HeadRead) (m : String)
    (out : PlainMethod) : Prop :=
  ∃ f blocks b hd line raw,
    (files.filter (fun f => f.path == h.headerSite.path)) = [f] ∧
    BlocksWritten f blocks ∧ blocks[h.headerSite.row]? = some b ∧
    HeadWritten f b h ∧ splitAll b.text "\n" = [hd,line] ∧
    unframe line (plainBodyPrefix m) "" = some raw ∧ parseBody raw = some (.string out.body) ∧
    line = plainBodyPrefix m ++ (Body.string out.body).emit ∧
    out.head = h ∧ out.bodyWindow = tokenSite b (hd ++ "\n" ++ plainBodyPrefix m) (Body.string out.body).emit ∧
    WindowInOriginal files (Body.string out.body).emit.toUTF8 out.bodyWindow


theorem certify_original_exact (files : List OriginalFile) (trial out : FileSite) (txt : String) :
    certifySlice files trial txt = some out ↔
    out = trial ∧ WindowInOriginal files txt.toUTF8 out := by
  constructor
  · exact certified_slice_in_original files trial out txt
  · rintro ⟨rfl,f,one,nonempty,hi,same⟩
    have known : f ∈ files.filter (fun file => file.path == out.path) := by
      rw [one]; simp
    have path : out.path = f.path := (beq_iff_eq.mp (List.mem_filter.mp known).2).symm
    have ok := (check_token_exact f out txt).mpr ⟨path,nonempty,hi,same⟩
    have only := (unique_exact _ _).mpr one
    simp [certifySlice,only,ok]

theorem plain_method_exact (files : List OriginalFile) (h : HeadRead) (m : String)
    (out : PlainMethod) : readPlainMethod files h m = some out ↔ MethodLiteralWritten files h m out := by
  constructor
  · intro read
    unfold readPlainMethod at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨f,hf,blocks,hblocks,b,hb,rest⟩ := read
    split at rest
    · rename_i hh
      split at rest
      next hd line splitText =>
        obtain ⟨raw,hr,v,body,finish⟩ := by
          simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using rest
        cases v with
        | ctor => contradiction
        | string value =>
          change (if line = plainBodyPrefix m ++ (Body.string value).emit then
            (certifySlice files (tokenSite b (hd ++ "\n" ++ plainBodyPrefix m)
              (Body.string value).emit) (Body.string value).emit).bind
                (fun w => some ⟨h,w,value⟩)
            else none) = some out at finish
          split at finish
          · rename_i writtenLine
            obtain ⟨w,sw,eq⟩ := Option.bind_eq_some_iff.mp finish
            cases Option.some.inj eq
            obtain ⟨span,bytes⟩ := (certify_original_exact _ _ _ _).mp sw
            exact ⟨f,blocks,b,hd,line,raw,(unique_exact _ _).mp hf,
              (original_blocks_exact _ _).mp hblocks,hb,(head_exact _ _ _).mp hh,
              splitText,hr,body,writtenLine,rfl,span,bytes⟩
          · contradiction
      next => contradiction
    · contradiction
  · rintro ⟨f,blocks,b,hd,line,raw,hf,hblocks,hb,hh,ls,frame,body,payload,which,span,ok⟩
    have fs := (unique_exact _ _).mpr hf
    have rawBlocks := (original_blocks_exact _ _).mpr hblocks
    have hdr := (head_exact _ _ _).mpr hh
    have spanOK := (certify_original_exact files _ _ _).mpr ⟨span,ok⟩
    unfold readPlainMethod
    rw [fs]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [rawBlocks]
    simp only [Option.bind_some]
    rw [hb]
    simp only [Option.bind_some,hdr,ite_true,ls,frame,body]
    simp only [payload,ite_true,spanOK,Option.bind_some]
    exact congrArg some (by cases out; simp_all)

/-- A private/nonmember row cannot be supplied to the direct public
pipeline by a certificate: for keeper output it uses the original scan.
This packet carries actual source windows, not a fabricated old trace. -/
structure DirectMixed where
  head : HeadRead
  method : PlainMethod
  receipt : Receipt
  receiver : FileSite
  firstHead : FileSite
  firstEdges : List (SourceEquality 4)
  downstreamRows : List (RowKey × RowKey)
  deriving DecidableEq, Repr

structure DirectRead where
  scope : PlainRead
  wire : Option DirectMixed
  deriving DecidableEq, Repr

def makeDirectWire (files : List OriginalFile) (p : InputRead) (h : HeadRead) : Option DirectMixed := do
  let a := p.argument
  let body ← readPlainMethod files h a.call.method
  let r ← certifySlice files (receiverWindow a) a.call.receiver.emit
  let d ← certifySlice files (headFirstWindow h) h.head.first.emit
  return ⟨h,body,makeReceipt a h,r,d,valueSliceEdges r,rosterFlows p⟩

/-- Direct original checker for the plain subset. It returns its own
election and a string-method witness only for a keeper. It does not
validate the general C651 release/dictionary; that stays a separate
condition when composing this slice with the prior static/type layer. -/
def runDirect (files : List OriginalFile) (q : OriginalOccurrence) : Option DirectRead := do
  let p ← runPlainElection files q
  match p.election with
  | .kept h => return ⟨p,some (← makeDirectWire files p.input h)⟩
  | _ => return ⟨p,none⟩
def DirectWireWritten (files : List OriginalFile) (p : InputRead) (h : HeadRead)
    (w : DirectMixed) : Prop :=
  w.head = h ∧ MethodLiteralWritten files h p.argument.call.method w.method ∧
  w.receipt = makeReceipt p.argument h ∧
  w.receiver = receiverWindow p.argument ∧
  WindowInOriginal files p.argument.call.receiver.emit.toUTF8 w.receiver ∧
  w.firstHead = headFirstWindow h ∧ WindowInOriginal files h.head.first.emit.toUTF8 w.firstHead ∧
  w.firstEdges = valueSliceEdges w.receiver ∧ w.downstreamRows = rosterFlows p

theorem direct_wire_exact (files : List OriginalFile) (p : InputRead) (h : HeadRead)
    (w : DirectMixed) : makeDirectWire files p h = some w ↔ DirectWireWritten files p h w := by
  constructor
  · intro run
    unfold makeDirectWire at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨body,hb,a,ha,d,hd,which⟩ := run
    cases Option.some.inj which
    obtain ⟨aw,ao⟩ := (certify_original_exact _ _ _ _).mp ha
    obtain ⟨dw,doo⟩ := (certify_original_exact _ _ _ _).mp hd
    exact ⟨rfl,(plain_method_exact _ _ _ _).mp hb,rfl,aw,ao,dw,doo,rfl,rfl⟩
  · rintro ⟨wH,body,wR,a,aw,d,dw,v,e⟩
    have hb := (plain_method_exact _ _ _ _).mpr body
    have ha := (certify_original_exact _ _ _ _).mpr ⟨a,aw⟩
    have hd := (certify_original_exact _ _ _ _).mpr ⟨d,dw⟩
    simp only [makeDirectWire,hb,ha,hd,Option.bind_eq_bind,Option.bind_some]
    exact congrArg some (by cases w; simp_all)

def DirectResultWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (result : DirectRead) : Prop :=
  OriginalPlainElectionWritten files q result.scope ∧
  match result.scope.election with
  | .kept h => ∃ w, result.wire = some w ∧ DirectWireWritten files result.scope.input h w
  | _ => result.wire = none

/-- On the *plain role subtree* this result relation is genuinely on the
unprojected files, with both original typed-slot layouts and the directly
written literal. It is deliberately not the I-134 freeze. -/
theorem direct_result_exact (files : List OriginalFile) (q : OriginalOccurrence) (out : DirectRead) :
    runDirect files q = some out ↔ DirectResultWritten files q out := by
  constructor
  · intro received
    unfold runDirect at received
    obtain ⟨p,read,finish⟩ := Option.bind_eq_some_iff.mp received
    have pr := (original_plain_election_exact _ _ _).mp read
    cases e : p.election with
    | kept h =>
      simp only [e,Option.bind_eq_bind,Option.bind_eq_some_iff] at finish
      obtain ⟨w,written,doneq⟩ := finish
      cases Option.some.inj doneq
      exact ⟨pr,by simp only [e]; exact ⟨w,rfl,(direct_wire_exact _ _ _ _).mp written⟩⟩
    | noMatch =>
      simp only [e] at finish
      cases Option.some.inj finish
      exact ⟨pr,by simp [e]⟩
    | ambiguous =>
      simp only [e] at finish
      cases Option.some.inj finish
      exact ⟨pr,by simp [e]⟩
    | rejectedK2 =>
      simp only [e] at finish
      cases Option.some.inj finish
      exact ⟨pr,by simp [e]⟩
  · rintro ⟨pr,payload⟩
    have got := (original_plain_election_exact _ _ _).mpr pr
    unfold runDirect
    simp only [got,Option.bind_eq_bind,Option.bind_some]
    cases e : out.scope.election with
    | kept h =>
      simp only [e] at payload
      obtain ⟨w,eq,proof⟩ := payload
      have ready := (direct_wire_exact _ _ _ _).mpr proof
      simp only [ready,Option.bind_some]
      exact congrArg some (by cases out; simp_all)
    | noMatch =>
      simp only [e] at payload
      exact congrArg some (by cases out; simp_all)
    | ambiguous =>
      simp only [e] at payload
      exact congrArg some (by cases out; simp_all)
    | rejectedK2 =>
      simp only [e] at payload
      exact congrArg some (by cases out; simp_all)

theorem direct_models (files : List OriginalFile) (p : InputRead) (h : HeadRead) (w : DirectMixed)
    (auth : DirectWireWritten files p h w) (u : Fin 4 → RegularVal635) (rows : GlobalRows) :
    (LeftValueMeaning u ∧ SourceRosterRows p rows) ↔
    ((solveWrittenInputs w.firstEdges).Models (fun _ _ => True) u ∧
      rows (.seed p.argument.callbackSite) = p.argument.body.seed ∧
      GlobalModel w.downstreamRows rows) := by
  obtain ⟨_,_,_,_,_,_,_,vals,flows⟩ := auth
  rw [vals,flows,← left_value_graph_exact,← roster_model_exact]

theorem direct_result_models (files : List OriginalFile) (q : OriginalOccurrence)
    (out : DirectRead) (w : DirectMixed) (read : runDirect files q = some out)
    (wire : out.wire = some w) : ∃ h, out.scope.election = .kept h ∧ DirectWireWritten files out.scope.input h w ∧
    ∀ (u : Fin 4 → RegularVal635) (rows : GlobalRows),
      ((LeftValueMeaning u ∧ SourceRosterRows out.scope.input rows) ↔
      ((solveWrittenInputs w.firstEdges).Models (fun _ _ => True) u ∧
        rows (.seed out.scope.input.argument.callbackSite) = out.scope.input.argument.body.seed ∧
        GlobalModel w.downstreamRows rows)) := by
  have results := ((direct_result_exact _ _ _).mp read).2
  cases e : out.scope.election <;> simp [e,wire] at results
  rename_i h
  exact ⟨h,rfl,results,direct_models _ _ _ _ results⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
