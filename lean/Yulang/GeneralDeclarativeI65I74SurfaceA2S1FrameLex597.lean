import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Frame597
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileScope596

/-! Justify the independent framing rule over every statement in the fixed
canonical scope. This uses written spellings, not success of a lexer. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located Head Operand word quoted spelling operandText)
open File596

def Clean (s : String) : Prop := Interior s.toList

theorem clean_append {a b : String} (h : Clean a) (k : Clean b) : Clean (a++b) := by
  unfold Clean at *
  rw [String.toList_append]
  exact interior_append h k

local macro "clean_lit" : tactic => `(tactic|
  (change Interior _; repeat
    first
    | exact Interior.empty
    | (apply Interior.line <;> try decide)
    | (apply Interior.atom <;> try decide)))

theorem clean_word {s : String} (h : word s = true) : Clean s := by
  apply interior_no_lf
  intro c mem eq
  subst c
  exact Bool.noConfusion (all_word_chars h '\n' mem)

theorem clean_type {t : TypePiece} (h : rhsWord t) : Clean t.spell := by
  cases t with
  | named n => exact clean_word h
  | outVar n => exact clean_append (by clean_lit) (clean_word h)

theorem clean_nat (n : Nat) : Clean (toString n) := by
  apply interior_no_lf
  change ∀ c ∈ (Nat.repr n).toList, c ≠ '\n'
  simp only [Nat.toList_repr]
  intro c mem e
  subst c
  exact Bool.noConfusion (Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem)

theorem clean_quoted {s : String} (h : s.toList.all inBody = true) : Clean (quoted s) := by
  have a : Clean s := by
    apply interior_no_lf
    intro c mem eq
    subst c
    exact Bool.noConfusion (List.all_eq_true.mp h '\n' mem)
  exact clean_append (clean_append (by clean_lit) a) (by clean_lit)

theorem clean_head {h : Head} (ok : LexHead h) : Clean (spelling h) := by
  cases h with
  | named n => exact clean_word ok
  | list n => exact clean_append (clean_append (by clean_lit) (clean_word ok)) (by clean_lit)

theorem clean_operand {o : Operand} (ok : LexOperand o) : Clean (operandText o) := by
  cases o with
  | variant n t =>
    exact clean_append (clean_append (clean_word ok.1) (by clean_lit)) (clean_word ok.2)
  | recCall n a =>
    exact clean_append (clean_append (clean_word ok) (by clean_lit)) (clean_nat a)

theorem clean_role_prefix (o : Option String) (ok : ∀ n, o = some n → word n = true) :
    Clean (outNamePrefix o) := by
  cases o with
  | none => clean_lit
  | some n =>
    have nOK := ok n rfl
    unfold outNamePrefix
    exact clean_append (clean_append (by clean_lit) (clean_word nOK)) (by clean_lit)

theorem clean_role (r : Role) (h : LexRole r) : Clean (Stmt.role r).spell := by
  obtain ⟨n,b,r',m,o⟩ := h
  have headPart := clean_role_prefix r.out o
  change Clean ("role " ++ r.name ++ " '" ++ r.binder ++ ":\n    " ++
    outNamePrefix r.out ++ "our " ++ r.receiver ++ "." ++ r.method ++ ": () -> str")
  exact clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (by clean_lit) (clean_word n)) (by clean_lit)) (clean_word b)) (by clean_lit)) (headPart)) (by clean_lit)) (clean_word r')) (by clean_lit)) (clean_word m)) (by clean_lit)

theorem clean_where_text (w : Where) (h : LexWhere w) :
    Clean (whereText w) := by
  obtain ⟨a,r,n,t⟩ := h
  unfold whereText
  exact clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (by clean_lit) (clean_word a)) (by clean_lit)) (clean_word r)) (by clean_lit)) (clean_word n)) (by clean_lit)) (clean_type t)) (by clean_lit)

theorem clean_where_prefix (d : Impl) (h : ∀ w, d.whereClause = some w → LexWhere w) :
    Clean (implWherePrefix d) := by
  unfold implWherePrefix
  cases k : d.whereClause with
  | none => clean_lit
  | some w => exact clean_append (clean_where_text w (h w k)) (by clean_lit)

theorem clean_out_prefix (d : Impl) (h : ∀ o, d.output = some o → LexOutput o) :
    Clean (implOutPrefix d) := by
  unfold implOutPrefix
  cases k : d.output with
  | none => clean_lit
  | some o =>
    obtain ⟨n,t⟩ := h o k
    unfold outputText
    exact clean_append (clean_append (clean_append (clean_append (by clean_lit) (clean_word n)) (by clean_lit)) (clean_type t)) (by clean_lit)

theorem clean_impl (d : Impl) (h : LexImpl d) : Clean (Stmt.impl d).spell := by
  obtain ⟨n,head,w,o,r,m,a,b⟩ := h
  have wh := clean_where_prefix d w
  have out := clean_out_prefix d o
  unfold Stmt.spell implLead bodyLead
  exact clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (by clean_lit) (clean_word n)) (by clean_lit)) (clean_head head)) (by clean_lit)) (wh)) (out)) (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (by clean_lit) (clean_word r)) (by clean_lit)) (clean_word m)) (by clean_lit)) (clean_word a)) (by clean_lit))) (clean_quoted b)

theorem clean_rec (r : Rec) (h : LexRec r) : Clean (Stmt.recursive r).spell := by
  obtain ⟨n,p,f,c,a⟩ := h
  unfold Stmt.spell
  exact clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (by clean_lit) (clean_word n)) (by clean_lit)) (clean_word p)) (by clean_lit)) (clean_word f)) (by clean_lit)) (clean_word c)) (by clean_lit)) (clean_word a)) (by clean_lit)

theorem clean_call (c : Call) (h : LexCall c) : Clean (Stmt.call c).spell := by
  obtain ⟨n,o,m⟩ := h
  unfold Stmt.spell
  exact clean_append (clean_append (clean_append (clean_append (clean_append (clean_append (by clean_lit) (clean_word n)) (by clean_lit)) (clean_operand o)) (by clean_lit)) (clean_word m)) (by clean_lit)

theorem all_scoped_original_statement_interiors {f : File} {r : Located Stmt} {i : Nat}
    (sc : SyntaxScope f) (src : f.rows[i]? = some r) : Clean r.value.spell := by
  have yes := syntax_scope_checks_original_statement sc src
  cases k : r.value with
  | enum n tag =>
    simp only [k,scopedStmt,Bool.and_eq_true_iff] at yes
    obtain ⟨hn,ht⟩ := yes
    unfold Stmt.spell
    exact clean_append (clean_append (clean_append (by clean_lit) (clean_word hn)) (by clean_lit)) (clean_word ht)
  | role d =>
    apply clean_role
    apply scope_roles_are_lexical sc
    exact List.mem_filterMap.mpr ⟨r,List.mem_of_getElem? src,by simp [k]⟩
  | impl d => exact clean_impl d (scope_impl_tokens_are_lexical sc src k)
  | recursive d =>
    apply clean_rec
    simp only [k,scopedStmt,Bool.and_eq_true_iff,beq_iff_eq] at yes
    exact ⟨yes.1.1.1.1.1,yes.1.1.1.1.2,yes.1.1.1.2,
      yes.1.2.symm ▸ yes.1.1.1.1.1,yes.2.symm ▸ yes.1.1.1.1.2⟩
  | call d =>
    apply clean_call
    simp only [k,scopedStmt,Bool.and_eq_true_iff] at yes
    refine ⟨yes.1.1.1,?_,yes.1.1.2⟩
    cases arg : d.operand with
    | variant n t =>
      exact scope_enum_tokens_are_lexical sc (by simpa only [arg] using yes.2)
    | recCall n a =>
      exact scope_earlier_recursive_name_is_lexical sc (by simpa only [arg] using yes.2)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
