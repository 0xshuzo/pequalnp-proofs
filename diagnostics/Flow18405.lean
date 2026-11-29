import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18405.Flow
open scoped BigOperators

/-- Empty-support gates choose one later use, with the possible exception of the output. -/
theorem edgeAccounting {n : Nat} (empty birth fresh : Finset (Fin n))
    (tail : Fin n → Nat)
    (rootLoss : empty.card ≤ (∑ g, tail g) + 1)
    (dis : Disjoint birth fresh)
    (noneBirth : ∀ g∈birth,tail g=0)
    (noneFresh : ∀ g∈fresh, g∉empty ∧ tail g=0)
    (normal : ∀ g, tail g ≤ 1 + if g∈empty then 1 else 0) :
    birth.card + (birth∩empty).card + fresh.card ≤ n+1 := by
  classical
  let killed := birth∩empty
  have localBound (g : Fin n) :
      tail g + (if g∈birth then 1 else 0) + (if g∈killed then 1 else 0) +
        (if g∈fresh then 1 else 0) ≤ 1 + (if g∈empty then 1 else 0) := by
    by_cases h:g∈birth
    · have nf : g∉fresh := Finset.disjoint_left.mp dis h
      by_cases e:g∈empty <;> simp [h,e,killed,nf,noneBirth g h]
    · by_cases f:g∈fresh
      · obtain ⟨e,z⟩ := noneFresh g f
        simp [h,e,killed,f,z]
      · simpa [h,killed,f] using normal g
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun g _=>localBound g
  have count (A : Finset (Fin n)) : (∑ g : Fin n, if g∈A then 1 else 0)=A.card := by
    rw [← Finset.card_filter]
    simp
  simp only [Finset.sum_add_distrib,count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at sum
  change birth.card + killed.card + fresh.card ≤ n+1
  omega

/-- One chosen consumer per live empty gate gives precisely the input-port ledger. -/
theorem consumerCount {n : Nat} (empt : Finset (Fin n)) (out : Fin n)
    (route : Fin n → Fin n) :
    empt.card ≤ (∑ g : Fin n, ((empt.erase out).filter fun w=>route w=g).card)+1 := by
  classical
  have count (w : Fin n) : (∑ g : Fin n, if route w=g then 1 else 0)=1 := by simp
  have sums : (∑ g : Fin n, ((empt.erase out).filter fun w=>route w=g).card) = (empt.erase out).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp [count]
  rw [sums]
  by_cases mem : out∈empt
  · exact (Finset.card_erase_add_one mem).ge
  · rw [Finset.erase_eq_of_notMem mem]; omega
end PEqualNP.Outside.L_meta_18405.Flow
