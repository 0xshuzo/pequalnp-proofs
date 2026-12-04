import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.OrderedLift
open scoped BigOperators

theorem ordered_kernel {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A : Matrix I I K) (h : I → ℕ) (diag : ∀ i, A i i ≠ 0)
    (raises : ∀ i j, i ≠ j → A i j ≠ 0 → h i < h j)
    (v : I → K) (zero : A.mulVec v=0) : v=0 := by
  classical
  by_contra vne
  have some : ∃ i,v i ≠ 0 := by
    by_contra! h
    exact vne (funext h)
  obtain ⟨i,hi⟩ := some
  let S := Finset.univ.filter fun q => v q ≠ 0
  have si : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S h ⟨i,si⟩
  have vk := (Finset.mem_filter.mp hk).2
  have one : (A.mulVec v) k = A k k*v k := by
    change (∑ j, A k j*v j)=_
    apply Finset.sum_eq_single k
    · intro j hj ne
      by_cases av : A k j=0
      · simp [av]
      by_cases vv : v j=0
      · simp [vv]
      have js : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,vv⟩
      exact False.elim ((not_lt_of_ge (hmax j js)) (raises k j ne.symm av))
    · simp
  rw [zero] at one
  exact (mul_ne_zero (diag k) vk) one.symm

theorem transfer {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact (Nat.Prime p)] (A : Matrix I I ℤ) (h : I → ℕ)
    (diag : ∀ i, (A i i : ZMod p) ≠ 0)
    (raises : ∀ i j, i ≠ j → (A i j : ZMod p) ≠ 0 → h i < h j)
    (v : I → ℝ) (zero : (A.map (Int.castRingHom ℝ)).mulVec v = 0) : v=0 := by
  let B := A.map (Int.castRingHom (ZMod p))
  have bn : B.det ≠ 0 := by
    intro z
    obtain ⟨w,nw,zw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    exact nw (ordered_kernel B h diag raises w zw)
  have dn : A.det ≠ 0 := by
    intro z
    apply bn
    have e := (Int.castRingHom (ZMod p)).map_det A
    rw [z,map_zero] at e
    exact e.symm
  have rn : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have e : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    rw [e]
    exact_mod_cast dn
  by_contra vn
  exact rn (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,vn,zero⟩)

end PEqualNP.Outside.L_gct_238.OrderedLift
