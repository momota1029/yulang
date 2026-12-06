import FullSubmission669

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669

/-- The adapter is fixed by the implementation, not one of the evidence
fields of an incoming diagnostic. Parser semantics are abstract here. -/
structure FrontEnd (Product : Type) where
  pack : List OriginalPayload → List LexicalSite
  parse : List OriginalPayload → String → Bytes → Option Product
  path : Product → String
  source : Product → Bytes
  roots : Product → List HeldRoot.Entry
  recovery : Product → Option (List I137Observer662.Recovery)

def observation (port : FrontEnd Product) (p : Product) : OriginalWindowGuard.Observation :=
  ⟨port.path p,port.source p,port.roots p,port.recovery p⟩

structure Admitted where
  site : LexicalSite
  rawChild : Nat
  rootOrdinal : Nat
  spelling : FullCall
  deriving DecidableEq, Repr

def inspectProduct (port : FrontEnd Product) (p : Product)
    (path : String) (raw : Bytes) (site : LexicalSite) : Option Admitted := do
  let word ← checkFullCall path raw (observation port p)
  if site.window = word.physical.window then
    let (child,rank) ← RootOrdinal.select ((port.roots p).map HeldRoot.mark)
    return ⟨site,child,rank,word⟩
  else none

/-- Diagnostic requests carry only original files and the query. In
particular two externally supplied views cannot be paired here. -/
def admitOriginal (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery) :
    Option Admitted := do
  let raw ← uniqueOriginal files q.file
  let site ← sourceSite (port.pack files) q
  let p ← port.parse files q.file raw
  inspectProduct port p q.file raw site

def ExactCoordinates (roots : List HeldRoot.Entry) (raw rank : Nat) : Prop :=
    RootOrdinal.Marked (roots.map HeldRoot.mark) raw ∧
    (∀ other, RootOrdinal.Marked (roots.map HeldRoot.mark) other → other = raw) ∧
    rank = RootOrdinal.nodeCount (((roots.map HeldRoot.mark).map RootOrdinal.isNode).take raw)

def ProductWritten (port : FrontEnd Product) (p : Product)
    (path : String) (raw : Bytes) (site : LexicalSite) (out : Admitted) : Prop :=
  out.site = site ∧ site.window = out.spelling.physical.window ∧
    ExactCoordinates (port.roots p) out.rawChild out.rootOrdinal ∧
    FullWritten raw out.spelling ∧
    ∃ tri, OriginalWindowGuard.OriginalWritten path raw (observation port p) tri ∧
      out.spelling.physical.proposal.spans = view tri

theorem inspect_product_exact (port : FrontEnd Product) (p : Product)
    (path : String) (raw : Bytes) (site : LexicalSite) (out : Admitted) :
    inspectProduct port p path raw site = some out ↔ ProductWritten port p path raw site out := by
  constructor
  · intro h
    unfold inspectProduct at h
    obtain ⟨sp,read,eq⟩ := Option.bind_eq_some_iff.mp h
    split at eq
    · rename_i same
      obtain ⟨⟨child,rank⟩,chosen,done⟩ := Option.bind_eq_some_iff.mp eq
      cases done
      obtain ⟨grammar,tri,written,span⟩ := (check_full_call_exact _ _ _ _).mp read
      exact ⟨rfl,same,(RootOrdinal.selection_exact_unique_mark _ _ _).mp chosen,grammar,tri,written,span⟩
    · contradiction
  · rintro ⟨rfl,same,exact,grammar,tri,written,span⟩
    have a := (check_full_call_exact _ _ _ _).mpr ⟨grammar,tri,written,span⟩
    have b := (RootOrdinal.selection_exact_unique_mark _ _ _).mpr exact
    cases out
    simp_all [inspectProduct]

def OriginalAdmitted (port : FrontEnd Product) (files : List OriginalPayload)
    (q : OccurrenceQuery) (out : Admitted) : Prop :=
  sitesFor (port.pack files) q = [out.site] ∧
  ∃ raw p, OriginalUnique files q.file raw ∧ port.parse files q.file raw = some p ∧
    ProductWritten port p q.file raw out.site out

theorem admit_original_exact (port : FrontEnd Product) (files : List OriginalPayload)
    (q : OccurrenceQuery) (out : Admitted) :
    admitOriginal port files q = some out ↔ OriginalAdmitted port files q out := by
  constructor
  · intro h
    unfold admitOriginal at h
    obtain ⟨raw,a,t⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨site,b,u⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨p,c,d⟩ := Option.bind_eq_some_iff.mp u
    have e := (inspect_product_exact _ _ _ _ _ _).mp d
    have same := e.1
    subst site
    exact ⟨(unique_source_site _ _ _).mp b,raw,p,(unique_original_iff _ _ _).mp a,c,e⟩
  · rintro ⟨site,raw,p,orig,h,w⟩
    simp [admitOriginal,(unique_original_iff _ _ _).mpr orig,(unique_source_site _ _ _).mpr site,h,
      (inspect_product_exact _ _ _ _ _ _).mpr w]

theorem same_parser_product_supplies_bytes_and_known_recovery
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (out : Admitted) (h : admitOriginal port files q = some out) :
    ∃ raw p facts, OriginalUnique files q.file raw ∧ port.parse files q.file raw = some p ∧
      port.path p = q.file ∧ port.source p = raw ∧ port.recovery p = some facts ∧
      ExactCoordinates (port.roots p) out.rawChild out.rootOrdinal ∧
      ∀ fact ∈ facts, ¬ I137Observer662.Interferes
        ⟨out.spelling.physical.window.lo,out.spelling.physical.window.hi⟩ out.rootOrdinal fact := by
  obtain ⟨_,raw,p,unique,parsed,prod⟩ := (admit_original_exact _ _ _ _).mp h
  obtain ⟨_,_,exact,grammar,tri,ori,_⟩ := prod
  obtain ⟨path,bytes,pre,body,shape,witness⟩ := ori
  obtain ⟨child,rank,owner,en,_,count,_,facts,recovered,no⟩ := witness
  change (port.roots p)[child]? = some (.node true owner) at en
  have marked : RootOrdinal.Marked ((port.roots p).map HeldRoot.mark) child := by
    simp [RootOrdinal.Marked,List.getElem?_map,en,HeldRoot.mark]
  have a : child = out.rawChild := exact.2.1 _ marked
  subst child
  have eq : rank = out.rootOrdinal := count.trans exact.2.2.symm
  rw [eq] at no
  have physical := (TerminalWindow.window_has_exact_raw_line raw pre.length (pre.length+body.length)).mpr
    ⟨pre,body,shape,rfl,rfl⟩
  obtain ⟨lo,hi⟩ := Prod.mk.inj (Option.some.inj (grammar.1.2.1.symm.trans physical))
  refine ⟨raw,p,facts,unique,parsed,path,bytes,recovered,exact,?_⟩
  intro fact mem
  simpa only [lo,hi,HeldRoot.observeSpan] using no fact mem

#print axioms inspect_product_exact
#print axioms admit_original_exact
#print axioms same_parser_product_supplies_bytes_and_known_recovery
end Dots.I137.C670
