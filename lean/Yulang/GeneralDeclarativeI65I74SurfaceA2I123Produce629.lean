import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Child629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Projection629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Substitution622

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

def expectedRelease (f : Source) (x : ProducerOrigin) (l r : GroundChild) : GroundRelease :=
  ⟨⟨x.root,x.left.row,x.right.row,x.seed,tape f (.root f.producer.method),l.tape,r.tape,
     [⟨I118.address f.size x.root .first,scopeSite f x.root x.impl 0 x.l,x.left.ty.enumRow⟩,
      ⟨I118.address f.size x.root .second,scopeSite f x.root x.impl 1 x.r,x.right.ty.enumRow⟩,
      ⟨I118.address f.size x.root .parent,
        rhsSite f x.root x.impl 0 x.output (.ordinary x.nominalRhs),x.outputEnum⟩],
     ⟨f.producerRow,x.root⟩,true⟩,l,r,x.projected,ExtraWrites x⟩

theorem authored_producer_replays {f : Source} {p : ProjectionAt} {x : ProducerOrigin}
    (h : ProducerWritten f p x) :
    ∃ b, produce f p = some b ∧ ExactRelease f x b := by
  obtain ⟨shape,seed,roots,row,head,role,scopes,lb,rb,ret,nd,body,lw,rw,reads,eOut,proj⟩ := h
  have en := (enum_lookup_iff f x.seedName x.seedTag x.seed).mpr seed
  have win := (selected_iff f (.root f.producer.method) x.root).mpr roots
  have rf := (role_lookup_iff f x.impl.role x.rootRoleAt x.role).mpr role
  have out := (enum_lookup_iff f x.outputName x.outputTag x.outputEnum).mpr eOut
  obtain ⟨lc,runL,exL⟩ := authored_child_replays lw
  obtain ⟨rc,runR,exR⟩ := authored_child_replays rw
  have ln := lw.1
  have rn := rw.1
  have ⟨lseat,lh,lt,ls,lty,lbody⟩ := exL
  have ⟨rseat,rh,rt,rs,rty,rbody⟩ := exR
  let l : Clause := ⟨x.parameter,x.l.role,x.left.slot,x.left.expectation⟩
  let r : Clause := ⟨x.parameter,x.r.role,x.right.slot,x.right.expectation⟩
  have rd := (authored_two_children_output_iff_produced
    l r x.left.ty.nominal x.right.ty.nominal x.nominalRhs x.outputName).mp reads
  dsimp [l,r] at rd
  have expected : ExactRelease f x (expectedRelease f x lc rc) :=
    ⟨rfl,rfl,rfl,rfl,tape_exact f _,exL,exR,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨expectedRelease f x lc rc,?_,expected⟩
  cases px : x.projected with
  | none =>
    have pp : p.owner ≠ x.root ∧ x.impl.outputs = [(x.output,.ordinary x.nominalRhs)] ∧
      x.role.types = [(x.output,none)] := by simpa [ProducerProjectionWritten,px] using proj
    obtain ⟨away,outputs,types⟩ := pp
    simp [produce,shape,en,win,row,head,rf,scopes,ln,rn,outputs,body,lb,rb,ret,nd,runL,runR,
      lty,rty,out,rd.1,rd.2.1,rd.2.2,away,types,
      expectedRelease,lseat,rseat,ExtraWrites,px,l,r] 
  | some q =>
    have pp := proj
    rw [ProducerProjectionWritten,px] at pp
    obtain ⟨owner,ord,distinct,outputs,types,rr,link⟩ := pp
    have reserveEq := (reservation_iff f p x.impl q).mpr rr
    obtain ⟨_,j,w,ri,_,_,_,exactR⟩ := rr
    have namedEq : q.namedEquation.target = q.generated := by
      obtain ⟨_,_,_,_,_,_,gen,_,he⟩ := exactR
      simp [he,gen]
    rcases link with ⟨where0,member,holder⟩ | ⟨where1,member,holder⟩
    · have ok1 := ls.trans member
      have ok2 := holder.trans lh.symm
      simp [produce,shape,en,win,row,head,rf,scopes,ln,rn,outputs,body,lb,rb,ret,nd,runL,runR,
        lty,rty,out,rd.1,rd.2.1,rd.2.2,owner,ord,distinct,types,reserveEq,where0,
        ok1,ok2,namedEq,known,expectedRelease,lseat,rseat,ExtraWrites,px,l,r]
    · have ok1 := rs.trans member
      have ok2 := holder.trans rh.symm
      simp [produce,shape,en,win,row,head,rf,scopes,ln,rn,outputs,body,lb,rb,ret,nd,runL,runR,
        lty,rty,out,rd.1,rd.2.1,rd.2.2,owner,ord,distinct,types,reserveEq,where1,
        ok1,ok2,namedEq,known,expectedRelease,lseat,rseat,ExtraWrites,px,l,r]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
