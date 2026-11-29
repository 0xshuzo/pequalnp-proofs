import PEqualNP.MetaComplexity.Helpers.EdgeFnFinal

namespace PEqualNP.Outside.L_meta_9838.GirthPrice
open PEqualNP.MetaComplexity
theorem matchedCover {n k : Nat} (G : SimpleGraph (Fin n)) (a b : Fin k → Fin n)
    (edges : ∀ i, G.Adj (a i) (b i))
    (parts : ∀ i j, i≠j → ∀ v, v=a i ∨ v=b i → v≠a j ∧ v≠b j)
    (T : Finset (Fin n)) (cover : ∀ i j, G.Adj i j → i∈T ∨ j∈T) :
    k ≤ T.card := by
  classical
  let pick (i : Fin k) : ↥T :=
    if h : a i ∈ T then ⟨a i,h⟩ else ⟨b i,(cover _ _ (edges i)).resolve_left h⟩
  have side (i : Fin k) : (pick i).val = a i ∨ (pick i).val = b i := by
    dsimp only [pick]
    split <;> simp
  have inj : Function.Injective pick := by
    intro i j e
    by_contra ne
    obtain ⟨na,nb⟩ := parts i j ne _ (side i)
    have ve : (pick i).val = (pick j).val := congrArg Subtype.val e
    rcases side j with h | h
    · exact na (ve.trans h)
    · exact nb (ve.trans h)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective pick inj

theorem signedPrice {n k s : Nat} (G : SimpleGraph (Fin n)) (a b : Fin k → Fin n)
    (girth : ∀ v : Fin n, ∀ c : G.Walk v v, c.IsCycle → 7 ≤ c.length)
    (degree : ∀ v : Fin n, (G.neighborSet v).ncard ≤ 2)
    (edges : ∀ i, G.Adj (a i) (b i))
    (parts : ∀ i j, i≠j → ∀ v, v=a i ∨ v=b i → v≠a j ∧ v≠b j)
    (present : ∃ i j : Fin n, G.Adj i j)
    (C : HasCircuitSize n
      (fun x => @decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)
        (Classical.propDecidable _)) s) :
    G.edgeSet.ncard + k ≤ s + 1 := by
  classical
  have result := EdgeFn.stmtLB_final n k s G ∅ girth
    (fun u _ _ hi _ _ => False.elim (by have := degree u; omega))
    (by simp) (Or.inr present)
    (matchedCover G a b edges parts)
  simpa using result (by simpa using C)
end PEqualNP.Outside.L_meta_9838.GirthPrice
