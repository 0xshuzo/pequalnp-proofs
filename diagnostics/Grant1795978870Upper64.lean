import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18810.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity.NestedCover
abbrev I := Fin 13
def OR (a b : Bool) := GateOp.or.eval [a,b]
def AND (a b : Bool) := GateOp.and.eval [a,b]
theorem oeq (a b : Bool) : OR a b = (a || b) := by cases a <;> cases b <;> rfl
theorem aeq (a b : Bool) : AND a b = (a && b) := by cases a <;> cases b <;> rfl
def inp (P L : I → Bool) := List.ofFn P ++ List.ofFn L
def tailC : Circuit := ⟨[⟨.or,[26,27]⟩,⟨.and,[13,28]⟩,⟨.or,[4,10]⟩,⟨.or,[2,30]⟩,⟨.or,[1,31]⟩,⟨.and,[14,32]⟩,⟨.or,[5,11]⟩,⟨.or,[3,34]⟩,⟨.or,[2,35]⟩,⟨.and,[15,36]⟩,⟨.or,[6,12]⟩,⟨.or,[4,38]⟩,⟨.or,[3,39]⟩,⟨.and,[16,40]⟩,⟨.or,[5,7]⟩,⟨.or,[4,42]⟩,⟨.or,[0,43]⟩,⟨.and,[17,44]⟩,⟨.or,[6,8]⟩,⟨.or,[5,46]⟩,⟨.or,[1,47]⟩,⟨.and,[18,48]⟩,⟨.or,[7,9]⟩,⟨.or,[6,50]⟩,⟨.or,[2,51]⟩,⟨.and,[19,52]⟩,⟨.or,[8,10]⟩,⟨.or,[7,54]⟩,⟨.or,[3,55]⟩,⟨.and,[20,56]⟩,⟨.or,[9,11]⟩,⟨.or,[8,58]⟩,⟨.or,[4,59]⟩,⟨.and,[21,60]⟩,⟨.or,[10,12]⟩,⟨.or,[9,62]⟩,⟨.or,[5,63]⟩,⟨.and,[22,64]⟩,⟨.or,[10,11]⟩,⟨.or,[6,66]⟩,⟨.or,[0,67]⟩,⟨.and,[23,68]⟩,⟨.or,[11,12]⟩,⟨.or,[7,70]⟩,⟨.or,[1,71]⟩,⟨.and,[24,72]⟩,⟨.or,[8,12]⟩,⟨.or,[2,74]⟩,⟨.or,[0,75]⟩,⟨.and,[25,76]⟩,⟨.or,[73,77]⟩,⟨.or,[69,78]⟩,⟨.or,[65,79]⟩,⟨.or,[61,80]⟩,⟨.or,[57,81]⟩,⟨.or,[53,82]⟩,⟨.or,[49,83]⟩,⟨.or,[45,84]⟩,⟨.or,[41,85]⟩,⟨.or,[37,86]⟩,⟨.or,[33,87]⟩,⟨.or,[29,88]⟩], 89⟩
def C : Circuit := ⟨⟨.or,[0,1]⟩ :: ⟨.or,[3,9]⟩ :: tailC.gates,tailC.output⟩
def groups : List (I × List I) := [(0,[0, 1, 3, 9]),(1,[1, 2, 4, 10]),(2,[2, 3, 5, 11]),(3,[3, 4, 6, 12]),(4,[0, 4, 5, 7]),(5,[1, 5, 6, 8]),(6,[2, 6, 7, 9]),(7,[3, 7, 8, 10]),(8,[4, 8, 9, 11]),(9,[5, 9, 10, 12]),(10,[0, 6, 10, 11]),(11,[1, 7, 11, 12]),(12,[0, 2, 8, 12])]
def expanded (P L : I → Bool) := (OR (AND (L 0) (OR (OR (P 0) (P 1)) (OR (P 3) (P 9)))) (OR (AND (L 1) (OR (P 1) (OR (P 2) (OR (P 4) (P 10))))) (OR (AND (L 2) (OR (P 2) (OR (P 3) (OR (P 5) (P 11))))) (OR (AND (L 3) (OR (P 3) (OR (P 4) (OR (P 6) (P 12))))) (OR (AND (L 4) (OR (P 0) (OR (P 4) (OR (P 5) (P 7))))) (OR (AND (L 5) (OR (P 1) (OR (P 5) (OR (P 6) (P 8))))) (OR (AND (L 6) (OR (P 2) (OR (P 6) (OR (P 7) (P 9))))) (OR (AND (L 7) (OR (P 3) (OR (P 7) (OR (P 8) (P 10))))) (OR (AND (L 8) (OR (P 4) (OR (P 8) (OR (P 9) (P 11))))) (OR (AND (L 9) (OR (P 5) (OR (P 9) (OR (P 10) (P 12))))) (OR (AND (L 10) (OR (P 0) (OR (P 6) (OR (P 10) (P 11))))) (OR (AND (L 11) (OR (P 1) (OR (P 7) (OR (P 11) (P 12))))) (AND (L 12) (OR (P 0) (OR (P 2) (OR (P 8) (P 12)))))))))))))))))

def target (P L : I → Bool) := groups.any fun e => L e.1 && e.2.any P

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem compute (P L : I → Bool) : C.eval (inp P L) = target P L := by
  calc
    _ = expanded P L := by rfl
    _ = _ := by simp only [expanded, groups, target, oeq, aeq, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_assoc, Bool.and_self]


def Inc (p l : I) : Prop := p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9
instance (p l : I) : Decidable (Inc p l) := by unfold Inc; infer_instance
theorem witnesses : ∀ p l : I, Inc p l ↔ ∃ e ∈ groups, e.1=l ∧ p∈e.2 := by decide +kernel
theorem evalAll (a b : I → Bool) :
    C.eval (List.ofFn fun j : Fin (13+13) => Fin.addCases a b j) =
      decide (∃ p l, Inc p l ∧ a p=true ∧ b l=true) := by
  have append_eq : (List.ofFn fun j : Fin (13+13) => Fin.addCases a b j) = inp a b := by
    exact List.ofFn_fin_append a b
  rw [append_eq,compute]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [target,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨e,eg,hl,p,hp,ap⟩
    exact ⟨p,e.1,(witnesses p e.1).mpr ⟨e,eg,rfl,hp⟩,ap,hl⟩
  · rintro ⟨p,l,i,ap,bl⟩
    obtain ⟨e,eg,rfl,hp⟩ := (witnesses p l).mp i
    exact ⟨e,eg,bl,p,hp,ap⟩

theorem fullUpper : ∃ D : Circuit, D.size ≤ 64 ∧ PEqualNP.TopForm.IsAO2 26 D ∧
    (∀ g∈D.gates,g.inputs.Nodup) ∧ D.output<26+D.size ∧
    ∀ (a b : I → Bool), D.eval (List.ofFn fun j : Fin (13+13) => Fin.addCases a b j) =
      decide (∃ p l, Inc p l ∧ a p=true ∧ b l=true) := by
  refine ⟨C, by decide +kernel, by decide +kernel, ?_, by decide +kernel, evalAll⟩
  have ok : C.gates.all (fun g => decide g.inputs.Nodup)=true := by decide +kernel
  intro g hg
  exact of_decide_eq_true (List.all_eq_true.mp ok g hg)
end PEqualNP.Outside.L_meta_18810.Control
