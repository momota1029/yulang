import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Reads626
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119CanonicalDecode623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Roster623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119TerminalChild623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Binder623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119PostRead623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
namespace I120
open SurfaceA1Goal570 (receiverType itemType)

/-- The report corresponding to independently authored rows. Its tapes
are the now verified enumeration of the authored eligible occurrences. -/
def report626 (f : File) (s : Claim) (x : OriginalRelease) : Wire :=
  let p := s.producer
  let q := s.consumer
  let a := I118.address f.length s.root .parent
  let i : Issuer := ⟨p,s.root⟩
  ⟨roster f (.root x.pCall.method),
   roster f (.child x.leftClause.role x.tokenName),
   roster f (.child x.rightClause.role x.tokenName),
   roster f (.next x.qCall.method x.outName),
   releasedPhysicalWrites623 f s.root x.rootImpl x.leftClause x.rightClause x.out
     x.rhs x.leftOut x.rightOut x.rootOut,
   i,true,⟨i,a,useSite f q x.qCall x.pCall.binding,1⟩,
   none,x.rootOut,⟨a,receiverType q,.equal⟩,
   [(receiverType p,.singletonList x.item),(itemType p,.nominal x.item),
    (receiverType q,.nominal x.rootOut)],[(receiverType p,itemType p)],[]⟩

theorem report_is_exact626 (f : File) (s : Claim) (x : OriginalRelease) :
    ExactReleaseWire622 f s x (report626 f s x) :=
  ⟨roster_matches_authored_order623 _ _,roster_matches_authored_order623 _ _,
   roster_matches_authored_order623 _ _,roster_matches_authored_order623 _ _,
   rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem authored_literal_realizes626 {bytes : ByteArray} {f : File} {q : Nat}
    {s : Claim} {x : OriginalRelease} (src : CanonicalSource bytes f q)
    (orig : AuthoredCompletedRelease120 f q s x) (next : OriginalAfterRead622 f s x) :
    realize f q = some (s,report626 f s x) := by
  obtain ⟨base,⟨ls,hlit⟩,⟨rs,hrlit⟩⟩ := orig
  obtain ⟨hp,hq,hpCall,hqCall,hpRecv,hqRecv,hbind,hitem,hroot,hleft,hright,
    hi,hil,hir,hhead,hchildren,hlb,hrb,houtput,hrole,ha,hrt,hm,hlrole,hrrole,hla,hra,
    hlrt,hrrt,hlm,hrm,hlshape,hrshape,hlout,hrout,hlenum,hrenum,hreads,hout,hbody⟩ := base
  obtain ⟨hnext,hk,hkrole,hka,hkrt,hkm,hko,hkc,hkb⟩ := next
  have item := (enum_lookup_matches_authored_position623 _ _ _ _).mpr hitem
  have out := (enum_lookup_matches_authored_position623 _ _ _ _).mpr hout
  have rr := (role_lookup_matches_authored_position623 _ _ _).mpr hrole
  have kr := (role_lookup_matches_authored_position623 _ _ _).mpr hkrole
  have root := (selected_roster_matches_source623 _ _ _).mpr hroot
  have left := (selected_roster_matches_source623 _ _ _).mpr hleft
  have right := (selected_roster_matches_source623 _ _ _).mpr hright
  have after := (selected_roster_matches_source623 _ _ _).mpr hnext
  have lchild : child f s.left x.leftClause = some (x.leftOut,x.leftName) :=
    (terminal_child_iff_written_literal623 _ _ _ _ _).mpr
      ⟨x.leftImpl,x.leftRole,x.leftTag,ls,hil,hlrole,hlshape,hlm,hla,hlrt,hlit,hlout,hlenum⟩
  have rchild : child f s.right x.rightClause = some (x.rightOut,x.rightName) :=
    (terminal_child_iff_written_literal623 _ _ _ _ _).mpr
      ⟨x.rightImpl,x.rightRole,x.rightTag,rs,hir,hrrole,hrshape,hrm,hra,hrrt,hrlit,hrout,hrenum⟩
  have b := (no_conflicting_binder_matches_original623 _ _ _).mpr hbind
  obtain ⟨vl,vr,vo⟩ := authored_reads_execute626 _ _ _ _ _ _ hreads
  have hpq : s.producer < q := by have h := src.2.1; omega
  have hqf : q < f.length := by have h := src.2.2.1; omega
  have hif : s.root < f.length := by
    by_cases lt : s.root < f.length
    · exact lt
    ·
      have nope : f[s.root]? = none := List.getElem?_eq_none (by omega)
      rw [ImpAt,nope] at hi
      contradiction
  obtain ⟨before,_,solved,solve,read,edge,_,returns⟩ :=
    post_write_ground_replay623 f s.root s.producer q x.item x.leftOut x.rightOut
      x.rootOut x.rootImpl x.leftClause x.rightClause x.out x.rhs hif hpq hqf
  have ret := returns [receiverType s.producer,itemType s.producer,receiverType q]
  have hg : ¬(q = 0) := Nat.ne_of_gt src.2.1
  have he : q+1 = f.length := src.2.2.1
  have pre : (f.take s.producer).all sourceDecl = true := by rw [hp]; exact src.2.2.2.2.1
  have hre : f[x.rootOut]? = some (.enum x.outName x.outTag) := hout.1
  change f[s.root]? = some (.impl x.rootImpl) at hi
  change f[s.downstream]? = some (.impl x.nextImpl) at hk
  rw [hp] at hpCall b pre before solve edge ret
  change (f.take (q-1)).all (fun row => match row with | .call _ => false | _ => true) = true at pre
  unfold realize
  simp only [hg,he,bne_self_eq_false,Bool.false_or]
  simp only [Bool.not_true,hpCall,hqCall,hpRecv,hqRecv,b,
    bne_self_eq_false,Bool.false_or,item,root,hi,hhead,rr,hchildren,houtput,
    hlb,hrb,ha,hrt,hm,left,right,lchild,rchild,vl,vr,vo,out,hbody,
    Option.bind_eq_bind,Option.bind_some,Bool.or_self] 
  simp only [releasedPhysicalWrites623] at solve
  rw [solve]
  simp only [Option.bind_some,read,hre,after,hk,kr,hkc,hko,hkm,hka,hkrt,hkb,
    List.isEmpty_nil,Bool.not_true,Option.isSome_none,bne_self_eq_false,Bool.false_or,
    Bool.or_false,edge,before]
  cases s
  simp_all [report626,releasedPhysicalWrites623]
  exact pre

theorem scoped_literal_terminal_forward626 (bytes : ByteArray) (q : Nat) :
    ∀ f, CanonicalSource bytes f q → ∀ claim x,
      AuthoredCompletedRelease120 f q claim x → OriginalAfterRead622 f claim x →
      ∃ w, ExactReleaseWire622 f claim x w ∧ checkOriginal bytes q claim w = true := by
  intro f src claim x old next
  refine ⟨report626 f claim x,report_is_exact626 _ _ _,?_⟩
  rw [checkOriginal,canonical_original_byte_ingress_holds623 bytes f q src]
  simp only [Option.bind_eq_bind,Option.bind_some,authored_literal_realizes626 src old next,
    decide_true]

end I120
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
