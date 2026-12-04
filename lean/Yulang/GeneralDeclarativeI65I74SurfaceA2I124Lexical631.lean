import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Goal631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124

/-- A raw match supplies the matching seat only after its written declaration
has been inspected; conversely a matching seat identifies that declaration. -/
theorem headHit_iff (f : Source) (n : Request) (i : Nat) :
    HeadHit f n i ↔ ∃ s, SeatWritten f n s ∧ s.hit = true ∧ s.owner = i := by
  cases n with
  | root m =>
    constructor
    · rintro ⟨d,hd,ri,r,a,hr,hm,ha⟩
      refine ⟨⟨i,rowAt f i,true⟩,⟨rfl,d,hd,⟨ri,r,hr,hm⟩,?_⟩,rfl,rfl⟩
      simp [ha,HeadAt]
    · rintro ⟨s,⟨_,d,hd,⟨ri,r,hr,hm⟩,bh⟩,ht,rfl⟩
      have ha := bh.mp ht
      cases hd' : d.head with
      | listVar a => exact ⟨d,hd,ri,r,a,hr,hm,hd'⟩
      | named a => simp [hd',HeadAt] at ha
  | child r a =>
    constructor
    · rintro ⟨d,hd,hr,ha⟩
      exact ⟨⟨i,rowAt f i,true⟩,⟨rfl,d,hd,hr,by simp [ha]⟩,rfl,rfl⟩
    · rintro ⟨s,⟨_,d,hd,hr,bh⟩,ht,rfl⟩
      exact ⟨d,hd,hr,bh.mp ht⟩

theorem soleHead_iff (f : Source) (n : Request) (i : Nat) :
    SoleHead f n i ↔ Wins f n i := by
  constructor
  · rintro ⟨h,all⟩
    exact ⟨(headHit_iff f n i).mp h,fun s hs ht =>
      all _ ((headHit_iff f n _).mpr ⟨s,hs,ht,rfl⟩)⟩
  · rintro ⟨h,all⟩
    refine ⟨(headHit_iff f n i).mpr h,?_⟩
    intro j hj
    obtain ⟨s,hs,ht,rfl⟩ := (headHit_iff f n j).mp hj
    exact all _ hs ht

/-- Both possible origin records are manufactured from the written slots,
not passed as part of the authored premise. -/
theorem body_from_bytes_iff (f : Source) (i ri : Nat) (r : Role629) (d : Impl629) :
    RawBody r d ↔ ∃ b, BodyWritten f i ri r d b := by
  constructor
  · rintro ⟨ret,ds,⟨u,hd⟩ | ⟨emp,u,hr⟩⟩
    · exact ⟨⟨u,⟨i,implBodySite f i d r.method (.string u),false⟩⟩,ret,ds,Or.inl ⟨hd,rfl⟩⟩
    · exact ⟨⟨u,⟨ri,roleBodySite f ri r r.method (.string u),true⟩⟩,ret,ds,
        Or.inr ⟨emp,hr,rfl⟩⟩
  · rintro ⟨b,ret,ds,⟨hd,_⟩ | ⟨emp,hr,_⟩⟩
    · exact ⟨ret,ds,Or.inl ⟨b.text,hd⟩⟩
    · exact ⟨ret,ds,Or.inr ⟨emp,b.text,hr⟩⟩

/-- Restore the effective type and source provenance by the authored
explicit/omitted rule, with no externally provided adoption flag. -/
theorem type_from_bytes_iff (f : Source) (i ri : Nat) (r : Role629) (d : Impl629) (n a : String) :
    RawType f r d n a ↔
      ∃ t,TypeWritten f i ri r d n t ∧ t.nominal = a := by
  constructor
  · rintro ⟨⟨k,df,mem,closed,exp | ⟨empty,dfa⟩⟩,tag,j,enum⟩
    · let t : I122.TypeEvidence := ⟨a,tag,j,⟨i,rhsSite f i d 0 n (.ordinary (.named a)),false⟩⟩
      exact ⟨t,⟨⟨k,df,mem,closed,Or.inl ⟨exp,rfl⟩⟩,enum⟩,rfl⟩
    · let t : I122.TypeEvidence := ⟨a,tag,j,⟨ri,
        partSite (rowAt f ri) ([r.header] ++ (r.types.take k).map typeLine)
          (I122.assocPrefix n) a,true⟩⟩
      exact ⟨t,⟨⟨k,df,mem,closed,Or.inr ⟨empty,dfa,rfl⟩⟩,enum⟩,rfl⟩
  · rintro ⟨t,⟨⟨k,df,mem,closed,⟨exp,_⟩ | ⟨empty,dfn,_⟩⟩,enum⟩,rfl⟩
    · exact ⟨⟨k,df,mem,closed,Or.inl exp⟩,t.tag,t.enumRow,enum⟩
    · exact ⟨⟨k,df,mem,closed,Or.inr ⟨empty,dfn⟩⟩,t.tag,t.enumRow,enum⟩

/-- Construct a lexical assignment internally using only the written equations. -/
def lexicalEnvironment (l r : Rhs) (a b : String) (v : String) : Option String :=
  if l = .outVar v then some a else if r = .outVar v then some b else none

theorem authored_read_lifts {l r t : Rhs} {a b n : String} (agree : RawAgreement l r a b)
    (h : RawReads l r a b t n) : Reads (lexicalEnvironment l r a b) t n := by
  cases t with
  | named k => simpa [RawReads,Reads,eq_comm] using h
  | outVar v =>
    rcases h with ⟨hl,ha⟩ | ⟨hr,hb⟩
    · simp [Reads,lexicalEnvironment,hl,ha]
    · by_cases hl : l = .outVar v
      · have eq := agree v hl hr
        simp [Reads,lexicalEnvironment,hl,eq,hb]
      · simp [Reads,lexicalEnvironment,hl,hr,hb]

theorem lexical_environment_support (l r : Rhs) (a b v : String)
    (h : lexicalEnvironment l r a b v ≠ none) : l = .outVar v ∨ r = .outVar v := by
  by_cases hl : l = .outVar v
  · exact Or.inl hl
  · by_cases hr : r = .outVar v
    · exact Or.inr hr
    · simp [lexicalEnvironment,hl,hr] at h

theorem reads_recover_authored {l r t : Rhs} {a b n : String} {e : String → Option String}
    (hl : Reads e l a) (hr : Reads e r b)
    (supp : ∀ v, e v ≠ none → l = .outVar v ∨ r = .outVar v)
    (h : Reads e t n) : RawReads l r a b t n := by
  cases t with
  | named k => simpa [RawReads,Reads,eq_comm] using h
  | outVar v =>
    have he : e v = some n := h
    rcases supp v (by simp [he]) with eq | eq
    · have h' : e v = some a := by simpa [Reads,eq] using hl
      rw [he] at h'
      exact Or.inl ⟨eq,(Option.some.inj h').symm⟩
    · have h' : e v = some b := by simpa [Reads,eq] using hr
      rw [he] at h'
      exact Or.inr ⟨eq,(Option.some.inj h').symm⟩

theorem reads_recover_agreement {l r : Rhs} {a b : String} {e : String → Option String}
    (hl : Reads e l a) (hr : Reads e r b) : RawAgreement l r a b := by
  intro v lt rt
  have h₁ : e v = some a := by simpa [Reads,lt] using hl
  have h₂ : e v = some b := by simpa [Reads,rt] using hr
  exact Option.some.inj (h₁.symm.trans h₂)

def reserveFromHolder (f : Source) (p : ProjectionAt) (d : Impl629)
    (k : Nat) (w : Scope) (ri : Nat) : Reservation :=
  ⟨p,rhsSite f p.owner d p.outputOrdinal p.output (.project p.binder p.member),ri,k,
    scopeSite f p.owner d k w,w.role,8*f.size+p.owner,9*f.size+p.owner,
    ⟨w.binder,w.role,k,p.member,8*f.size+p.owner⟩⟩

/-- All physical reservation fields are derived from the one written
holder. The authored obligation supplies no expanded named equation. -/
theorem holder_builds_reservation {f : Source} {p : ProjectionAt} {d : Impl629}
    {k : Nat} {w : Scope} {ri : Nat} (h : RawHolder f p d k w ri) :
    ReservationWritten f p d (reserveFromHolder f p d k w ri) :=
  ⟨h.1,k,w,ri,h.2.1,h.2.2.1,h.2.2.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A successful old reservation gives the original holder and its raw
declaration equations; no expanded data appears in the recovered premise. -/
theorem reservation_recovers_holder {f : Source} {p : ProjectionAt} {d : Impl629}
    {q : Reservation} (h : ReservationWritten f p d q) :
    ∃ k w ri, RawHolder f p d k w ri ∧ q.whereOrdinal = k ∧ q.holder = ri := by
  obtain ⟨head,k,w,ri,seen,sole,shape,exactR⟩ := h
  exact ⟨k,w,ri,⟨head,seen,sole,shape⟩,exactR.2.2.2.1,exactR.2.2.1⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
