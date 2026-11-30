import PEqualNP.Defs
namespace Excess8949
open Finset
-- Zero-slack carriers with two excess edges must contain a dense induced set of at most four vertices.
theorem four {V : Type*} [DecidableEq V] (U T : Finset V) (outside inside deg : V → Nat)
    (edges : Nat) (sub : T ⊆ U)
    (sz : edges = 2*U.card)
    (account : 2*edges = (∑ x ∈ T,inside x) + 2*(∑ x ∈ U,outside x))
    (cap : ∀ x∈U, outside x + (if x∈T then 1 else 0) ≤ 2)
    (privateN : ∀ x∈T, inside x+1 ≤ deg x)
    (mass : (∑ x∈T,deg x) ≤ 2*T.card+4) :
    T.card ≤ 4 ∧ 2*T.card ≤ ∑ x∈T,inside x := by
  classical
  have eq : U.filter (fun x => x∈T) = T := by ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have a := sum_le_sum cap
  rw [sum_add_distrib] at a
  simp only [sum_boole,eq,Nat.cast_id,sum_const,smul_eq_mul] at a
  have b := sum_le_sum privateN
  rw [sum_add_distrib] at b
  simp only [sum_const,smul_eq_mul,Nat.mul_one] at b
  omega

-- One unmatched surplus unit on a whole shore cannot pay its two excess incidences.
theorem shore {V : Type*} [DecidableEq V] (S : Finset V) (deg : V → Nat)
    (cap : ∀ x∈S, deg x ≤ 3)
    (single : ∀ x∈S,∀ y∈S,3 ≤ deg x → 3 ≤ deg y → x=y) :
    (∑ x∈S,deg x) ≤ 2*S.card+1 := by
  classical
  by_cases existsBig : ∃ x∈S,3≤deg x
  · obtain ⟨x,hx,big⟩ := existsBig
    have small : (∑ y∈S.erase x,deg y) ≤ ∑ _y∈S.erase x,2 := by
      apply sum_le_sum
      intro y hy
      have h := mem_erase.mp hy
      by_contra! three
      exact h.1 (single y h.2 x hx three big)
    have all := sum_erase_add S deg hx
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at small
    have pos := card_pos.mpr ⟨x,hx⟩
    have last := cap x hx
    omega
  · have uniform : (∑ y∈S,deg y) ≤ ∑ _y∈S,2 := by
      apply sum_le_sum
      intro y hy
      by_contra! wrong
      exact existsBig ⟨y,hy,wrong⟩
    simp only [sum_const,smul_eq_mul] at uniform
    omega
end Excess8949
