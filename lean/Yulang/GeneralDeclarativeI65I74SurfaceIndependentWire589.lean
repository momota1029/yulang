import Yulang.GeneralDeclarativeI65I74SurfaceIndependentMarks589

/-! Exact reference relation for the ordinary authored-source wire.
It never calls a Maker, a Bool gate, or any typed stage of the checker. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open InputCoordinates475 (registryAt rawAt)
open RetainedFull445 (FullProblem)

/-- The three physical constraints stronger than the original read predicates. -/
def FiniteWindow (p : FullProblem) (w : SurfaceWire) : Prop :=
  w.receiverRowOrdinal = 0 ∧ w.rawAddresses = List.range (rawAt p).equations.length ∧
    w.steps = []

def ExactReference (f : File) (q : Nat) (c : Call) (p : Packet)
    (r : SelectedReport) (w : SurfaceWire) : Prop :=
  SamePacket f q c p ∧ ReadsProblem p.problem q r w ∧ FiniteWindow p.problem w ∧
    ∃ sel, ExactSelectedReport f c sel r.dictionary r ∧ ReadsMarks f c sel w

theorem independent_wire_coordinates_agree
    {p : FullProblem} {q : Nat} {r : SelectedReport} {w w' : SurfaceWire}
    (a : ReadsProblem p q r w) (b : ReadsProblem p q r w') :
    w.rootOrdinal = w'.rootOrdinal ∧ w.childOrdinal = w'.childOrdinal ∧
      w.rootMarks.map Prod.fst = w'.rootMarks.map Prod.fst ∧
      w.childMarks.map Prod.fst = w'.childMarks.map Prod.fst := by
  obtain ⟨_,_,rk,d,ld,_,_,ord,ch⟩ := a
  obtain ⟨_,_,rk',d',ld',_,_,ord',ch'⟩ := b
  have oroot := ord.trans ord'.symm
  rw [oroot] at ld
  have e := Option.some.inj (ld.symm.trans ld')
  subst d'
  refine ⟨oroot,?_,rk.trans rk'.symm,?_⟩
  · cases rc : r.child <;> cases wc : w.childOrdinal <;> cases wc' : w'.childOrdinal <;>
      simp only [rc,wc,wc'] at ch ch'
    case none.none.none => rfl
    case some.some.some a i j =>
      obtain ⟨n,sp,b⟩ := a
      cases n with
      | zero =>
        obtain ⟨cl,cd,cds,_,_,_,_,index,_⟩ := ch
        obtain ⟨cl',cd',cds',_,_,_,_,index',_⟩ := ch'
        exact congrArg some (index.trans index'.symm)
      | succ k => contradiction
  · cases rc : r.child <;> cases wc : w.childOrdinal <;> cases wc' : w'.childOrdinal <;>
      simp only [rc,wc,wc'] at ch ch'
    case none.none.none => simp [ch.2,ch'.2]
    case some.some.some a i j =>
      obtain ⟨n,sp,b⟩ := a
      cases n with
      | zero =>
        obtain ⟨cl,cd,cds,_,_,_,_,_,keys⟩ := ch
        obtain ⟨cl',cd',cds',_,_,_,_,_,keys'⟩ := ch'
        have eq := (List.cons.inj (cds.symm.trans cds')).1
        subst cl'
        exact keys.trans keys'.symm
      | succ k => contradiction

theorem exact_reference_pair_is_unique
    {f : File} {q : Nat} {c : Call} {p : Packet} {r r' : SelectedReport} {w w' : SurfaceWire}
    (a : ExactReference f q c p r w) (b : ExactReference f q c p r' w') :
    r = r' ∧ w = w' := by
  obtain ⟨_,pr,⟨rec,addr,steps⟩,s,rep,m⟩ := a
  obtain ⟨_,pr',⟨rec',addr',steps'⟩,s',rep',m'⟩ := b
  obtain ⟨sameSel,sameReport⟩ := independent_reports_are_equal rep rep'
  subst s'
  subst r'
  obtain ⟨root,child,rootkeys,childkeys⟩ := independent_wire_coordinates_agree pr pr'
  have roots := independent_root_mark_sequences_agree rep.1 rootkeys m m'
  have children := independent_child_mark_sequences_agree rep.1 childkeys m m'
  refine ⟨rfl,?_⟩
  cases w
  cases w'
  simp_all

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
