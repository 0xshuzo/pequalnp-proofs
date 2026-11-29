import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9792.PartialBoard
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.ReadK
set_option maxRecDepth 32768
set_option maxHeartbeats 0
abbrev V := Fin 24
def edges : List (Nat × Nat) := [(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
def rel (a b : V) := (a.val,b.val) ∈ edges ∨ (b.val,a.val) ∈ edges
instance (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance
def G : SimpleGraph V where
  Adj := rel
  symm := ⟨fun a b h => Or.symm h⟩
  loopless := by
    have h : ∀ a : V, ¬rel a a := by decide +kernel
    exact ⟨h⟩
instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (rel a b))
theorem c4 : NoFourCycle G := by decide +kernel
theorem edgeCount : G.edgeFinset.card = 44 := by decide +kernel


def A (i : Fin 11) : V := ([2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8] : List V).getD i.val 0
def B (i : Fin 11) : V := ([3, 4, 5, 6, 2, 8, 9, 10, 0, 1, 12] : List V).getD i.val 0
def Y (i : Fin 11) : V := ⟨13+i.val,by omega⟩
def hits (a b : V) : Bool := (List.finRange 11).any (fun i=>
  ((A i==a && Y i==b) || (A i==b && Y i==a)))
def Z (a b : V) (i : Fin 11) : V := if hits a b then B i else A i
theorem chosen (a b : V) (i : Fin 11) :
  G.Adj (Z a b i) (Y i) ∧ ((Z a b i ≠ a ∨ Y i ≠ b) ∧ (Z a b i ≠ b ∨ Y i ≠ a)) := by
  revert i b a
  decide +kernel
theorem sep (a b : V) : ∀ i j : Fin 11,i≠j →
  Z a b i≠Z a b j ∧ Z a b i≠Y j ∧ Y i≠Z a b j ∧ Y i≠Y j := by
  cases h : hits a b
  · have ha : ∀i j : Fin 11,i≠j → A i≠A j ∧ A i≠Y j ∧ Y i≠A j ∧ Y i≠Y j := by decide +kernel
    simpa only [Z,h,Bool.false_eq_true,ite_false] using ha
  · have hb : ∀i j : Fin 11,i≠j → B i≠B j ∧ B i≠Y j ∧ Y i≠B j ∧ Y i≠Y j := by decide +kernel
    simpa only [Z,h,ite_true] using hb
def avoid (a b : V) := G.deleteEdges {s(a,b)}
theorem mcover (a b : V) (S : Finset V)
    (cov : ∀u v : V,(avoid a b).Adj u v → u∈S ∨ v∈S) : 11≤S.card := by
  let x (i : Fin 11) := Z a b i
  let pick (i : Fin 11) : V := if x i∈S then x i else Y i
  have hit (i : Fin 11) : (avoid a b).Adj (x i) (Y i) := by
    obtain ⟨edge,normal,rev⟩ := chosen a b i
    rw [avoid,SimpleGraph.deleteEdges_adj]
    refine ⟨edge,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    change ¬((Z a b i=a ∧ Y i=b) ∨ (Z a b i=b ∧ Y i=a))
    tauto
  have mem (i : Fin 11) : pick i∈S := by
    by_cases h : x i∈S
    · simpa [pick,h] using h
    · simpa [pick,h] using (cov _ _ (hit i)).resolve_left h
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    obtain ⟨a',b',c',d'⟩:=sep a b i j ne
    by_cases hi : x i∈S <;> by_cases hj : x j∈S <;> simp only [pick,hi,hj,ite_true,ite_false] at eq
    · exact a' eq
    · exact b' eq
    · exact c' eq
    · exact d' eq
  let f (i : Fin 11) : {v // v∈S} := ⟨pick i,mem i⟩
  have h := Fintype.card_le_of_injective f (fun i j h=>inj (congrArg Subtype.val h))
  simpa only [Fintype.card_fin,Fintype.card_coe] using h

theorem redCount (a b : V) (adj : G.Adj a b) [DecidableRel (avoid a b).Adj] :
    (avoid a b).edgeFinset.card+1=G.edgeFinset.card := by
  have eq : (avoid a b).edgeFinset=G.edgeFinset.erase s(a,b) := by
    ext e
    simp only [avoid,SimpleGraph.mem_edgeFinset,Finset.mem_erase,SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff,Set.mem_singleton_iff]
    tauto
  rw [eq,Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr adj),edgeCount]


end PEqualNP.Outside.L_meta_9792.PartialBoard
