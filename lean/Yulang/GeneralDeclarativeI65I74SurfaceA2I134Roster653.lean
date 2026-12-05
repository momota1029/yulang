import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Binding653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

def headBinderPrefix (h : RowHead) : String :=
  h.visibility.text ++ "impl " ++ h.role ++ " " ++ h.first.emit ++ " (" ++ h.nominal ++ " "

def packetHead (b : Block) (first : String) (h : RowHead) : HeadRead :=
  ⟨h,tokenSite b "" first,tokenSite b (headBinderPrefix h) ("'" ++ h.binder)⟩

/-- Lexically written child row head and independently framed exact spans.
No visibility projection, candidate matching, or solving is used. -/
def HeadWritten (f : OriginalFile) (b : Block) (h : HeadRead) : Prop :=
  ∃ first ast, (splitAll b.text "\n").head? = some first ∧ readRowHead first = some ast ∧
    h = packetHead b first ast ∧ sliceWritten f h.headerSite first ∧
    sliceWritten f h.binderSite ("'" ++ ast.binder)

theorem head_exact (f : OriginalFile) (b : Block) (h : HeadRead) :
    readHead f b = some h ↔ HeadWritten f b h := by
  change ((splitAll b.text "\n").head?).bind (fun first =>
    (readRowHead first).bind fun ast =>
      if checkToken f (packetHead b first ast).headerSite first &&
        checkToken f (packetHead b first ast).binderSite ("'" ++ ast.binder)
      then some (packetHead b first ast) else none) = some h ↔ _
  constructor
  · intro read
    obtain ⟨first,hfirst,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ast,hast,read⟩ := Option.bind_eq_some_iff.mp read
    split at read
    · rename_i tests
      cases Option.some.inj read
      exact ⟨first,ast,hfirst,hast,rfl,
        (check_token_exact _ _ _).mp (Bool.and_eq_true_iff.mp tests).1,
        (check_token_exact _ _ _).mp (Bool.and_eq_true_iff.mp tests).2⟩
    · contradiction
  · rintro ⟨first,ast,hfirst,hast,rfl,hheader,hbinder⟩
    simp [hfirst,hast,(check_token_exact _ _ _).mpr hheader,
      (check_token_exact _ _ _).mpr hbinder]

def RowHeaderAt (nominal : String) (site : OriginalFile × Block) (h : HeadRead) : Prop :=
  HeadWritten site.1 site.2 h ∧ h.head.nominal = nominal

def sitesIn (r : ReadEntry) : List (OriginalFile × Block) :=
  r.children.flatMap fun c => c.blocks.map (c.file, ·)

/-- Exact ordered inventory; private rows are retained. The skip constructor
requires absence of a recognized head of this nominal at this very block.
No winner or roster of matching candidates is a premise. -/
inductive RosterWritten (nominal : String) :
    List (OriginalFile × Block) → List HeadRead → Prop where
  | nil : RosterWritten nominal [] []
  | skip {src rest hs} :
      (∀ h, ¬ RowHeaderAt nominal src h) → RosterWritten nominal rest hs →
      RosterWritten nominal (src::rest) hs
  | keep {src rest h hs} :
      RowHeaderAt nominal src h → RosterWritten nominal rest hs →
      RosterWritten nominal (src::rest) (h::hs)

private def atRow (nominal : String) (site : OriginalFile × Block) : Option HeadRead := do
  let h ← readHead site.1 site.2
  if h.head.nominal = nominal then some h else none

private theorem at_row_exact (nominal : String) (site : OriginalFile × Block) (h : HeadRead) :
    atRow nominal site = some h ↔ RowHeaderAt nominal site h := by
  constructor
  · intro eq
    unfold atRow at eq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨a,read,ret⟩ := eq
    split at ret
    · rename_i matchName
      cases Option.some.inj ret
      exact ⟨(head_exact _ _ _).mp read,matchName⟩
    · contradiction
  · rintro ⟨written,eq⟩
    simp [atRow,(head_exact _ _ _).mpr written,eq]

private theorem roster_constructed (nominal : String) (ss : List (OriginalFile × Block)) :
    RosterWritten nominal ss (ss.filterMap (atRow nominal)) := by
  induction ss with
  | nil => exact .nil
  | cons src rest ih =>
    cases hr : atRow nominal src with
    | none =>
      rw [List.filterMap_cons,hr]
      exact .skip (fun h wr => by
        have eq := (at_row_exact _ _ _).mpr wr
        rw [hr] at eq
        contradiction) ih
    | some h =>
      rw [List.filterMap_cons,hr]
      exact .keep ((at_row_exact _ _ _).mp hr) ih

private theorem roster_det {nominal : String} {ss : List (OriginalFile × Block)}
    {hs : List HeadRead} (wr : RosterWritten nominal ss hs) :
    ss.filterMap (atRow nominal) = hs := by
  induction wr with
  | nil => rfl
  | @skip src rest hs no _ ih =>
    rw [List.filterMap_cons]
    cases h : atRow nominal src with
    | none => exact ih
    | some x => exact (no x ((at_row_exact _ _ _).mp h)).elim
  | @keep src rest h hs written _ ih =>
    rw [List.filterMap_cons,(at_row_exact _ _ _).mpr written,ih]

private theorem loaded_reader_eq (r : ReadEntry) (a : ArgumentRead) :
    readLoadedHeads r a = (sitesIn r).filterMap (atRow a.nominal) := by
  unfold readLoadedHeads sitesIn
  induction r.children with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.filterMap_append,ih,List.filterMap_map]
    congr 1
    clear ih
    induction c.blocks with
    | nil => rfl
    | cons b bs ih =>
      cases h : readHead c.file b with
      | none => simp [atRow,h,ih]
      | some hd =>
        by_cases eq : hd.head.nominal = a.nominal <;> simp [atRow,h,eq,ih]

theorem loaded_roster_exact (r : ReadEntry) (a : ArgumentRead) (hs : List HeadRead) :
    readLoadedHeads r a = hs ↔ RosterWritten a.nominal (sitesIn r) hs := by
  rw [loaded_reader_eq]
  constructor
  · intro eq
    rw [← eq]
    exact roster_constructed _ _
  · exact roster_det

/-- One kind per captured binder in the restricted head slice.
This is a scope boundary, not a general-language diagnosis. -/
def FreshHead (h : HeadRead) : Prop := h.head.binder ∉ h.head.first.vars
instance (h : HeadRead) : Decidable (FreshHead h) := by unfold FreshHead; infer_instance

def guardedInput (files : List OriginalFile) (q : OriginalOccurrence) : Option InputRead := do
  let p ← readInput files q
  if p.loaded.all (fun h => decide (FreshHead h)) then some p else none

def SourceIngress (files : List OriginalFile) (q : OriginalOccurrence) (p : InputRead) : Prop :=
  ∃ r, EntryReadWritten files q.path r ∧ ArgumentWritten r q p.argument ∧
    RosterWritten p.argument.nominal (sitesIn r) p.loaded ∧ ∀ h ∈ p.loaded, FreshHead h

theorem source_ingress_exact (files : List OriginalFile) (q : OriginalOccurrence) (p : InputRead) :
    guardedInput files q = some p ↔ SourceIngress files q p := by
  constructor
  · intro success
    unfold guardedInput at success
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at success
    obtain ⟨actual,rea,run⟩ := success
    split at run
    · rename_i f
      cases Option.some.inj run
      unfold readInput at rea
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rea
      obtain ⟨r,load,a,read,eq⟩ := rea
      cases Option.some.inj eq
      exact ⟨r,(direct_entry_exact _ _ _).mp load,(argument_exact _ _ _).mp read,
        (loaded_roster_exact _ _ _).mp rfl,
        fun h hh => of_decide_eq_true (List.all_eq_true.mp f h hh)⟩
    · contradiction
  · rintro ⟨r,load,read,heads,fresh⟩
    have hL := (direct_entry_exact _ _ _).mpr load
    have hA := (argument_exact _ _ _).mpr read
    have hH := (loaded_roster_exact _ _ _).mpr heads
    cases p with
    | mk argument loaded =>
      dsimp only at hL hA hH fresh
      simpa [guardedInput,readInput,hL,hA,hH] using fresh

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
