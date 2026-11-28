import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9341.TightCenters
open Finset

abbrev V := Fin 21
def tight (ordinary oval : V → Nat) :=
  Finset.univ.filter (fun i => ordinary i ≤ 1 ∧ oval i = 3)

theorem singleShore (ordinary oval fee : V → Nat)
    (localFees : ∀ i, fee i ≤ oval i + (if ordinary i ≤ 1 ∧ oval i = 3 then 1 else 0))
    (spent : ∑ i, oval i ≤ 66) (demand : 68 ≤ ∑ i, fee i) :
    2 ≤ (tight ordinary oval).card := by
  classical
  have total := Finset.sum_le_sum (s := (univ : Finset V)) (fun i _ => localFees i)
  simp only [Finset.sum_add_distrib] at total
  have cardEq : (∑ i : V, (if ordinary i ≤ 1 ∧ oval i = 3 then 1 else 0 : Nat)) =
      (tight ordinary oval).card := by
    simp [tight, Finset.sum_ite]
  rw [cardEq] at total
  omega

theorem eitherShore (rowUn colUn rowCt colCt rowFee colFee : V → Nat)
    (rowLocal : ∀ i, rowFee i ≤ rowCt i + (if rowUn i ≤ 1 ∧ rowCt i = 3 then 1 else 0))
    (colLocal : ∀ i, colFee i ≤ colCt i + (if colUn i ≤ 1 ∧ colCt i = 3 then 1 else 0))
    (rowSpent : ∑ i, rowCt i ≤ 66) (colSpent : ∑ i, colCt i ≤ 66)
    (demand : 68 ≤ max (∑ i, rowFee i) (∑ i, colFee i)) :
    2 ≤ (tight rowUn rowCt).card ∨ 2 ≤ (tight colUn colCt).card := by
  rcases (le_max_iff.mp demand) with h|h
  · exact Or.inl (singleShore _ _ _ rowLocal rowSpent h)
  · exact Or.inr (singleShore _ _ _ colLocal colSpent h)

end PEqualNP.Outside.L_meta_9341.TightCenters
