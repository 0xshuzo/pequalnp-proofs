import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8935.BankCollision
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
abbrev G := edgeGraph 10 [(0,6),(1,5),(1,7),(2,6),(0,7),(2,5),(0,8),(3,5),(3,9),(4,8),(0,9),(4,5)]
theorem squareFree : NoFourCycle G := by decide +kernel
def marks : Fin 6 → (Fin 5 × Fin 5) := ![(0,1),(1,2),(0,2),(0,3),(3,4),(0,4)]
def select (pick : Fin 6 → Bool) (k : Fin 6) : Fin 5 :=
  if pick k then (marks k).1 else (marks k).2
theorem collision (pick : Fin 6 → Bool) : ¬Function.Injective (select pick) := by
  intro inj
  have h := Fintype.card_le_of_injective _ inj
  simp at h
def cut (l r : Fin 5→Bool) (i j : Fin 5) :=
  (((l i || l j) && (r i || r j)) && ((l i || r i) && (l j || r j)))
theorem correlated (l r : Fin 5→Bool) (i j : Fin 5) :
    cut l r i j = ((l i && r j) || (l j && r i)) := by
  unfold cut
  cases l i <;> cases l j <;> cases r i <;> cases r j <;> rfl
theorem allPairs (l r : Fin 5→Bool) :
    (∃ k, cut l r (marks k).1 (marks k).2=true) ↔
    (∃ k, l (marks k).1=true ∧ r (marks k).2=true ∨ l (marks k).2=true ∧ r (marks k).1=true) := by
  simp only [correlated,Bool.or_eq_true_iff,Bool.and_eq_true_iff]
end PEqualNP.Outside.L_meta_8935.BankCollision
