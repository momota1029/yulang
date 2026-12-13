import Fresh.UnionInstanceRun
import Fresh.UnionOrder

/-! Export all admissible calling conventions at once. Unlike the
    single-entry reference compiler, the artifact is independent of
    which client, if any, will call it. -/
namespace Fresh.Interval.UnionFlow.Specialize

def query (m : Module) (i : Nat) (a : Base) :=
  (compile m).bind fun file => (load file).read (key i a)

theorem projection (m : Module) (i a) :
    (query m i a).map Entry.returns =
    (m.build i a).program.map (fun p => atoms.filter p.returns) := by
  by_cases closed : m.deps.closed = true
  · by_cases mem : i ∈ m.names
    · rw [m.projection (m.closed.mp closed) mem]
      simp only [query,compile,analyze,closed,↓reduceIte,UnionFlow.compile,output]
      cases infer m.defs empty m.groups with
      | none => rfl
      | some b =>
        simp only [Option.map_some,Option.bind_some,lookup_entry,mem,↓reduceIte,
          instanceOf,Option.map_map,Function.comp_def]
    · simp only [query,compile,analyze,closed,Module.build,mem,decide_false,
        Bool.and_false,↓reduceIte]
      cases infer m.defs empty m.groups <;> simp [lookup_entry,mem]
  · simp [query,compile,analyze,Module.build,closed]

theorem exact_result (m : Module) (i a r) :
    m.Supports i a r ↔ ∃ e, query m i a = some e ∧ ∀ k ∈ e.returns, r k := by
  rw [m.exact_result]
  have same := projection m i a
  cases h : query m i a <;> cases j : (m.build i a).program <;>
    simp only [h,j,Option.map_none,Option.map_some] at same <;> try contradiction
  · simp
  · rw [Option.some.injEq] at same
    simp [same,Sub,all]

theorem complete (m i a) :
    (∃ file e, compile m = some file ∧ (load file).read (key i a) = some e) ↔
      ∃ r, m.Supports i a r := by
  constructor
  · rintro ⟨file,e,ok,hit⟩
    exact ⟨_,(exact_result m i a _).mpr ⟨e,Option.bind_eq_some_iff.mpr ⟨file,ok,hit⟩,
      fun _ => id⟩⟩
  · rintro ⟨r,ok⟩
    obtain ⟨e,h,_⟩ := (exact_result ..).mp ok
    obtain ⟨file,ok,hit⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨file,e,ok,hit⟩

theorem principal {m file i a e} (ok : compile m = some file)
    (hit : (load file).read (key i a) = some e) (r) :
    m.Supports i a r ↔ ∀ k ∈ e.returns, r k := by
  have h : query m i a = some e := Option.bind_eq_some_iff.mpr ⟨file,ok,hit⟩
  simp only [exact_result,h,Option.some.injEq,exists_eq_left']

theorem reorder {xs ys : List Nat} (same : ∀ k, k ∈ xs ↔ k ∈ ys) (d i a) :
    (query ⟨xs,d⟩ i a).map Entry.returns = (query ⟨ys,d⟩ i a).map Entry.returns := by
  rw [projection,projection,Module.reorder same]

/-- Only compare the effect of schemes on legal inputs. The copy bit
    alone need not be observable, e.g. for an empty upper bound. -/
theorem apply_exact {b i a r u} (offered : read b i a r) (sub : Sub (den u) a) (t) :
    read b i (den u) t ↔ Sub (den (apply b i u)) t := by
  obtain ⟨q,hit,hi,_⟩ := offered
  simp only [read,hit,Option.some.injEq,exists_eq_left',Scheme.Offers,apply,frozen]
  constructor
  · rintro ⟨_,lo,copy⟩ k h
    simp only [den,Bool.or_eq_true,Bool.and_eq_true] at h
    exact h.elim (lo k) fun h => copy h.1 k h.2
  · intro h
    exact ⟨fun k hk => hi k (sub k hk),fun k hk => h k (by simp [den,hk]),
      fun c k hk => h k (by simp [den,c,show u k = true from hk])⟩

theorem apply_congr {b c i a r u} (same : read b i = read c i)
    (offered : read b i a r) (sub : Sub (den u) a) :
    apply b i u = apply c i u ∧ Sub (den (apply b i u)) r := by
  have eq (t) : Sub (den (apply b i u)) t ↔ Sub (den (apply c i u)) t := by
    have other : read c i a r := same ▸ offered
    rw [← apply_exact offered sub,← apply_exact other sub,same]
  have fwd := (eq _).mpr (fun _ => id)
  have back := (eq _).mp (fun _ => id)
  refine ⟨funext fun k => Bool.eq_iff_iff.mpr ⟨fwd k,back k⟩,?_⟩
  apply (apply_exact offered sub r).mp
  obtain ⟨q,hit,hi,lo,copy⟩ := offered
  exact ⟨q,hit,fun k h => hi k (sub k h),lo,fun h k x => copy h k (sub k x)⟩

/-- The narrowing done inside a specialized body stays within a source
    assignment even for branches that are never taken. Therefore every
    call operand is determined by the relation offered to the caller. -/
theorem plan_congr {b c : Bank} {use : Accept} {s ns e l}
    (agree : ∀ i a r, use i a r → read b i a r ∧ read b i = read c i)
    (typed : Typed use s ns e)
    (env : ∀ i ∈ ns, Sub (den (lookup l i)) (s i)) :
    plan b l e = plan c l e ∧ Sub (den (plan b l e).out) (s e.slot) := by
  have atomSub (i k) (h : s i k) : Sub (den (singleton k)) (s i) := by
    intro j e
    rw [of_decide_eq_true e]
    exact h
  induction e generalizing ns l with
  | lit => exact ⟨rfl,atomSub _ _ typed⟩
  | action _ x =>
    obtain ⟨u,h,sub⟩ := (Action.exact ..).mp typed
    exact ⟨rfl,by simpa only [Expr.slot,plan,Action.out,h,Option.getD_some,Sub,den] using sub⟩
  | read i => exact ⟨rfl,env i typed⟩
  | bind i x y ix iy =>
    obtain ⟨tx,bound,ty⟩ := typed
    obtain ⟨eq,sub⟩ := ix tx env
    have next (j) (mem : j ∈ i::ns) :
        Sub (den (lookup (l.write i (plan b l x).out) j)) (s j) := by
      by_cases h : j = i
      · subst j
        simpa only [lookup,Fresh.Mono.Index.read_write,↓reduceIte,Option.getD_some] using
          (show Sub (den (plan b l x).out) (s i) from fun k h => bound k (sub k h))
      · simpa [lookup,h] using env j ((List.mem_cons.mp mem).resolve_left h)
    obtain ⟨body,out⟩ := iy ty next
    exact ⟨by simp only [plan,← eq,body],out⟩
  | call x i a ih =>
    obtain ⟨eq,sub⟩ := ih typed.1 env
    obtain ⟨offer,same⟩ := agree _ _ _ typed.2
    obtain ⟨result,out⟩ := apply_congr same offer sub
    exact ⟨by simp only [plan,← eq,result],out⟩
  | binary _ _ _ _ ix iy =>
    obtain ⟨tx,ty,_,_,out⟩ := typed
    exact ⟨by simp only [plan,(ix tx env).1,(iy ty env).1],atomSub _ _ out⟩
  | branch _ _ _ _ ic ix iy =>
    obtain ⟨tc,_,tx,ty,bound⟩ := typed
    obtain ⟨hx,sx⟩ := ix tx env
    obtain ⟨hy,sy⟩ := iy ty env
    refine ⟨by simp only [plan,(ic tc env).1,hx,hy],?_⟩
    intro k h
    simp only [den,plan,frozen,Bool.or_eq_true] at h
    exact bound k (h.imp (sx k) (sy k))
  | index _ r _ ih =>
    refine ⟨by simp only [plan,(ih typed.1 env).1],?_⟩
    intro k h
    obtain ⟨j,m,v⟩ := (elements_exact ..).mp h
    have use := typed.2.2 j m
    exact use.2 k (env j use.1 k v)
  | display _ _ ih =>
    exact ⟨by simp only [plan,(ih typed.1 env).1],atomSub _ _ typed.2⟩
  | ascribe _ ks _ ih =>
    obtain ⟨eq,sub⟩ := ih typed.1 env
    refine ⟨by simp only [plan,eq],?_⟩
    intro k m
    obtain ⟨j,h,rfl⟩ := (converted_iff ..).mp m
    exact typed.2.2 _ ((cast_exact ks j).mp (typed.2.1 j (sub j h)))
  | cover _ _ _ ih =>
    obtain ⟨eq,sub⟩ := ih typed.1 env
    exact ⟨by simp only [plan,eq],fun k h => typed.2.1 k (sub k h)⟩
  | abort _ _ ih =>
    exact ⟨by simp only [plan,(ih typed.1 env).1],by intro _ h; contradiction⟩

theorem query_source {m i a e} (hit : query m i a = some e) :
    ∃ b, analyze m = some b ∧ i ∈ m.names ∧
      (∃ r, read b i (atom a) r) ∧
      e.code = emit (plan b (start (m.defs i) a) (m.defs i).body).body .ret := by
  obtain ⟨file,ok,entry⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,solved,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [lookup_entry] at entry
  split at entry
  next mem =>
    obtain ⟨out,h,rfl⟩ := Option.map_eq_some_iff.mp entry
    obtain ⟨q,found,allowed⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨b,solved,mem,⟨den out,q,found,(entry_exact ..).mp ⟨_,allowed,fun _ => id⟩⟩,rfl⟩
  contradiction

theorem reorder_entry {xs ys : List Nat} (same : ∀ k, k ∈ xs ↔ k ∈ ys) (d i a) :
    query ⟨xs,d⟩ i a = query ⟨ys,d⟩ i a := by
  have types := reorder same d i a
  cases h : query ⟨xs,d⟩ i a <;> cases g : query ⟨ys,d⟩ i a <;>
    simp only [h,g,Option.map_some,Option.map_none,Option.some.injEq] at types <;>
    try first | rfl | contradiction
  rename_i e f
  obtain ⟨b,first,mem,⟨r,offer⟩,left⟩ := query_source h
  obtain ⟨c,second,_,_,right⟩ := query_source g
  obtain ⟨closed,_,sol⟩ := import_ok first
  have other := (Module.solution_congr same _).mpr (import_ok second).2.2
  obtain ⟨s,group,input,_⟩ := ((sol i mem).2 _ _).mp offer
  have agree (j u v) (use : localUse d ((Module.mk xs d).deps.members i) (read b) s j u v) :
      read b j u v ∧ read b j = read c j := by
    have ok := local_instance sol group j u v use
    refine ⟨ok,?_⟩
    obtain ⟨q,found,_⟩ := ok
    exact (Module.mk xs d).unique closed sol other (declared first found)
  have env (j) (here : j ∈ [(d i).param]) :
      Sub (den (lookup (start (d i) a) j)) (s j) := by
    rw [List.mem_singleton] at here
    subst j
    simpa [start,lookup,den,singleton,atom,Sub] using input
  have eq := (plan_congr agree (group i (Scc.Program.self mem)) env).1
  have codes := left.trans ((congrArg (fun t : Draft => emit t.body .ret) eq).trans right.symm)
  cases e; cases f
  simp only at types codes
  rw [types,codes]

end Fresh.Interval.UnionFlow.Specialize
