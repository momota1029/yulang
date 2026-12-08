import Goal.MixedMonoLocality

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical LexicalLocality SharedMono SharedMonoCoverage

def FrameStability {n : Nat} (frames : List (Frame n)) (base : Assignment n) (limit : Nat) : Prop :=
  ∀ a b, Kept base a limit → Kept base b limit → SameFrames a b frames

theorem FrameStability.shift {n : Nat} {frames : List (Frame n)} {base : Assignment n} {limit : Nat}
    (h : FrameStability frames base limit) :
    FrameStability (pushInput frames) base limit :=
  fun a b ka kb => sameFrames_shift (h a b ka kb)

theorem FrameStability.adjoinValue {n : Nat} {env : Env} {bank : Nat} {frames : List (Frame n)}
    {base : Assignment n} {limit : Nat} (h : FrameStability frames base limit) (rhs : Expr) (sig : Frame n)
    (selected : valueFrame env bank frames rhs = some sig) :
    FrameStability (sig::frames) base limit := by
  intro a b ka kb u seen
  rcases List.mem_cons.mp seen with impossible | tail
  · exact False.elim (valueFrame_noMono env bank frames rhs sig selected u impossible)
  · exact h a b ka kb u tail

theorem kept_trans {n : Nat} {base middle a : Assignment n} {limit cut : Nat}
    (first : Kept base middle limit) (second : Kept middle a cut) (later : limit ≤ cut) :
    Kept base a limit := by
  intro p i hi
  exact (second p i (by omega)).trans (first p i hi)

theorem FrameStability.afterRhs {n : Nat} (env : Env) (bank : Nat)
    (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    {frames : List (Frame n)} {base model : Assignment n} {limit start : Nat}
    (stable : FrameStability frames base limit) (kept : Kept base model limit)
    (later : limit ≤ start) (rhs : Expr) (source : Packet n)
    (found : MixedMono.emit env bank frames start rhs = some source) :
    FrameStability (.mono source.body::frames) model (start+width bank rhs) := by
  intro a b ka kb
  have prefixA := kept_trans kept ka (by omega)
  have prefixB := kept_trans kept kb (by omega)
  have older := stable a b prefixA prefixB
  apply sameFrames_extend older
  exact (locality env bank capacity a b rhs frames start source found older
    (fun p i _ hi => (ka p i hi).trans (kb p i hi).symm)).result

theorem concatenate {n : Nat} {base a : Assignment n} {limit : Nat} {left right : Packet n}
    {locals : List Demand} (l : Model base a limit left locals)
    (r : Model base a limit right locals) : Model base a limit (joinLet left right) locals := by
  refine ⟨r.compatible,?_,r.kept,?_⟩
  · intro c mem
    rcases List.mem_append.mp mem with inLeft | inRight
    · exact l.bounds c inLeft
    · exact r.bounds c inRight
  · intro d mem
    rcases List.mem_append.mp mem with inLeft | inRight
    · exact l.needs d inLeft
    · exact r.needs d inRight

theorem projectModel (env : Env) (bank n limit : Nat) (base a : Assignment n)
    (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank) (frames : List (Frame n))
    (stable : FrameStability frames base limit)
    (source : Expr) (locals : List Demand) (start label : Nat) (widthOk : limit≤start) (room : start<n)
    (prior : Packet n) (found : MixedMono.emit env bank frames (start+1) source = some prior)
    (old : Model base a limit prior locals) (field : MonoTy)
    (lower : Subtype (prior.body.subst a) (.record (.cons label field .nil))) :
    ∃ b, Model base b limit (projection label ⟨start,room⟩ prior) locals ∧
      (projection label ⟨start,room⟩ prior).body.subst b = field := by
  let key : Fin n := ⟨start,room⟩
  let b := setView a key .never field
  have ok := set_ok a key .never field old.compatible (fun c k q _ => FunctionOrder.neverProbe c k q)
  have saved := set_kept key .never field widthOk old.kept
  have same : InterpretEq a b prior := locality env bank bankEnough a b source frames (start+1) prior found (stable a b old.kept saved) (by
      intro p i low high
      have diff : i≠key := fun eq => by rw [eq] at low; change start+1≤start at low; omega
      simp [b,setView,diff])
  have now := transfer old ok saved same
  have out : b .producer key = field := by simp [b,setView]
  refine ⟨b,⟨ok,?_,saved,now.needs⟩,out⟩
  intro bound mem
  rcases List.mem_cons.mp mem with rfl | carried
  · change Subtype (prior.body.subst b) (.record (.cons label (b .producer key) .nil))
    rw [out,← same.result]
    exact lower
  · exact now.bounds _ carried

theorem applicationModel (env : Env) (bank n limit : Nat) (base left right : Assignment n)
    (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank) (frames : List (Frame n))
    (stable : FrameStability frames base limit)
    (fn arg : Expr) (locals : List Demand) (start : Nat) (widthOk : limit≤start) (space : start+1<n)
    (fp ap : Packet n)
    (emittedF : MixedMono.emit env bank frames (start+2) fn = some fp)
    (emittedA : MixedMono.emit env bank frames (start+2+width bank fn) arg = some ap)
    (oldF : Model base left limit fp locals) (oldA : Model base right limit ap locals)
    (d : Demand) (out : MonoTy)
    (headLow : Subtype (fp.body.subst left) (.arrow d out))
    (argFits : Accepts CastTable.empty (ap.body.subst right) d) :
    let input : Fin n := ⟨start,by omega⟩
    let output : Fin n := ⟨start+1,space⟩
    let packet := call fp input output (.accepts ap.body (.param input)::ap.bounds) ap.needs
    ∃ final, Model base final limit packet locals ∧ packet.body.subst final = out := by
  let input : Fin n := ⟨start,by omega⟩
  let output : Fin n := ⟨start+1,space⟩
  let cut := start+2+width bank fn
  let joined := splice left right cut
  let step := setView joined input d .any
  let final := setView step output .never out
  have joinedOk := splice_compatible left right cut oldF.compatible oldA.compatible
  have stepOk := set_ok joined input d .any joinedOk (anyFor d)
  have finalOk := set_ok step output .never out stepOk (fun c k q _ => FunctionOrder.neverProbe c k q)
  have joinedSafe := keptSplice cut oldF.kept oldA.kept
  have stepSafe := set_kept input d .any widthOk joinedSafe
  have finalSafe := set_kept output .never out (by change limit≤start+1; omega) stepSafe
  have read_eq (p : Polarity) (i : Fin n) (later : start+2≤i.val) : final p i = joined p i := by
    have f : i≠input := fun eq => by rw [eq] at later; change start+2≤start at later; omega
    have g : i≠output := fun eq => by rw [eq] at later; change start+2≤start+1 at later; omega
    simp [final,step,setView,f,g]
  have leftSame : InterpretEq left final fp := locality env bank bankEnough _ _ fn frames _ fp emittedF (stable left final oldF.kept finalSafe) (by
      intro p i low high
      change left p i = final p i
      rw [read_eq p i low]
      simp [joined,splice,cut,high])
  have rightSame : InterpretEq right final ap := locality env bank bankEnough _ _ arg frames _ ap emittedA (stable right final oldA.kept finalSafe) (by
      intro p i low high
      change right p i = final p i
      rw [read_eq p i (by omega)]
      have over : ¬i.val<cut := Nat.not_lt_of_ge low
      simp [joined,splice,over])
  have inputIs : final .demand input = d := by
    have diff : input ≠ output := by
      intro eq
      have e := congrArg Fin.val eq
      change start=start+1 at e
      omega
    simp [final,step,setView,diff]
  have outputIs : final .producer output = out := by simp [final,setView]
  have keptF := transfer oldF finalOk finalSafe leftSame
  have keptA := transfer oldA finalOk finalSafe rightSame
  refine ⟨final,⟨finalOk,?_,finalSafe,?_⟩,outputIs⟩
  · intro bound mem
    rcases List.mem_cons.mp mem with rfl | other
    · change Subtype (fp.body.subst final) (.arrow (final .demand input) (final .producer output))
      rw [← leftSame.result,inputIs,outputIs]
      exact headLow
    · rcases List.mem_append.mp other with inF | inA
      · exact keptF.bounds _ inF
      · rcases List.mem_cons.mp inA with rfl | older
        · change Accepts CastTable.empty (ap.body.subst final) (final .demand input)
          rw [← rightSame.result,inputIs]
          exact argFits
        · exact keptA.bounds _ older
  · intro need used
    rcases List.mem_append.mp used with inA | inF
    · exact keptA.needs _ inA
    · exact keptF.needs _ inF

theorem localApplicationModel (env : Env) (bank n limit : Nat)
    (base old : Assignment n) (frames : List (Frame n))
    (bankEnough : ∀ x ∈ env.locals, x.parameters≤bank)
    (stable : FrameStability frames base limit)
    (fn arg : Expr) (locals : List Demand) (start index : Nat) (widthOk : limit≤start)
    (room : start+1<n) (fp : Packet n)
    (built : MixedMono.emit env bank frames (start+2) fn = some fp)
    (ready : Model base old limit fp locals) (d owner : Demand) (out : MonoTy)
    (sub : Subtype (fp.body.subst old) (.arrow d out))
    (found : locals[index]? = some owner)
    (need : ∀ (c : CastTable) (k : Nat) (q : Probe),
      q.holdsAt c k (FieldDemand.pull arg d) → q.holdsAt c k owner) :
    let ik : Fin n := ⟨start,by omega⟩
    let ok : Fin n := ⟨start+1,room⟩
    let made := call fp ik ok [] [(index,FieldDemand.pull arg (.param ik))]
    ∃ new, Model base new limit made locals ∧ made.body.subst new = out := by
  let ik : Fin n := ⟨start,by omega⟩
  let ok : Fin n := ⟨start+1,room⟩
  let step := setView old ik d .any
  let newer := setView step ok .never out
  have stepOK := set_ok old ik d .any ready.compatible (anyFor d)
  have finalOK := set_ok step ok .never out stepOK (fun c k q _ => FunctionOrder.neverProbe c k q)
  have safe := set_kept ok .never out (by change limit≤start+1; omega)
    (set_kept ik d .any widthOk ready.kept)
  have eq : InterpretEq old newer fp := locality env bank bankEnough old newer fn frames (start+2) fp built (stable old newer ready.kept safe) (by
      intro p i later hi
      have left : i≠ik := fun e => by rw [e] at later; change start+2≤start at later; omega
      have right : i≠ok := fun e => by rw [e] at later; change start+2≤start+1 at later; omega
      simp [newer,step,setView,left,right])
  have retained := transfer ready finalOK safe eq
  have inEq : newer .demand ik=d := by
    have diff : ik≠ok := by
      intro h
      have s := congrArg Fin.val h
      change start=start+1 at s
      omega
    simp [newer,step,setView,diff]
  have outEq : newer .producer ok=out := by simp [newer,setView]
  refine ⟨newer,⟨finalOK,?_,safe,?_⟩,outEq⟩
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | oldBound
    · change Subtype (fp.body.subst newer) (.arrow (newer .demand ik) (newer .producer ok))
      rwa [← eq.result,inEq,outEq]
    · have keep : b ∈ fp.bounds := by simpa using oldBound
      exact retained.bounds b keep
  · intro which mem
    rcases List.mem_cons.mp mem with rfl | oldNeed
    · refine ⟨owner,found,?_⟩
      intro c k q seen
      change q.holdsAt c k ((FieldDemand.pull arg (.param ik)).subst newer) at seen
      rw [FieldDemand.pull_subst] at seen
      change q.holdsAt c k (FieldDemand.pull arg (newer .demand ik)) at seen
      rw [inEq] at seen
      exact need c k q seen
    · exact retained.needs which oldNeed


end Yulang.Goal.MixedMono
