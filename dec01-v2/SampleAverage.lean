import Mathlib

namespace MatchingRectangleFloor.SampleAverage
open Finset

/-- An integer mean proved on every k-vertex restriction holds on the entire vertex set. -/
theorem transfer {m k : ℕ} (q : ℕ) (f : Fin m → ℕ) (hk : 0<k) (hm : k≤m)
    (localFloor : ∀ e : Fin k ↪ Fin m, k*q ≤ ∑ i, f (e i)) :
    m*q ≤ ∑ j, f j := by
  classical
  have on_set (S : Finset (Fin m)) (size : S.card=k) : k*q ≤ ∑ j ∈ S, f j := by
    let e : Fin k ≃ S := (S.equivFinOfCardEq size).symm
    let i : Fin k ↪ Fin m := ⟨fun x => (e x).val, fun x y h => e.injective (Subtype.ext h)⟩
    calc k*q ≤ ∑ x : Fin k, f (i x) := localFloor i
         _ = ∑ x : S, f x.val := Equiv.sum_comp e _
         _ = ∑ x ∈ S, f x := Finset.sum_coe_sort S f
  let A := (univ : Finset (Fin m)).filter (fun i => f i < q)
  have few : A.card≤k := by
    by_contra h
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq (s:=A) (n:=k) (by omega)
    have each : ∀ j ∈ S, f j + 1 ≤ q := by
      intro j hj
      exact (mem_filter.mp (sub hj)).2
    have sum := sum_le_sum each
    simp only [sum_add_distrib,sum_const,size,nsmul_eq_mul,mul_one] at sum
    have := on_set S size
    omega
  obtain ⟨S,sub,size⟩ := exists_superset_card_eq (s:=A) few
    (by simpa using hm : k ≤ Fintype.card (Fin m))
  have base := on_set S size
  have rest : ∑ _j ∈ Sᶜ, q ≤ ∑ j ∈ Sᶜ, f j := by
    apply sum_le_sum
    intro j hj
    by_contra low
    have hA : j ∈ A := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact (mem_compl.mp hj) (sub hA)
  rw [sum_const,card_compl,size,Fintype.card_fin,nsmul_eq_mul] at rest
  have part := sum_add_sum_compl S f
  have decomp : (m-k)*q+k*q=m*q := by rw [←Nat.add_mul, Nat.sub_add_cancel hm]
  omega

end MatchingRectangleFloor.SampleAverage
