import PEqualNP.Outside.L_meta_10006

namespace PEqualNP.Outside.L_meta_10008.PackedAxes
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators

def fee (d h : ℕ) : ℤ := 356300 + 3520*(d:ℤ) + 535600*(h:ℤ)

def limit (d h : ℕ) : ℕ := if h=0 then d else min (d*d) (16*d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem prices : ∀ (d : Fin 246) (h : Fin 2),
    fits d.val (limit d.val h.val) (fee d.val h.val) = true := by decide +kernel

theorem square_bound (f : V → ℕ) (H : Finset V) (i : V)
    (cap : ∀ j, f j ≤ 16) (cold : i ∉ H → ∀ j, f j ≤ 1) :
    (∑ j, (f j)^2) ≤ limit (∑ j, f j) (if i ∈ H then 1 else 0) := by
  classical
  by_cases hi : i ∈ H
  · simp only [hi,if_true,limit,one_ne_zero,if_false,le_min_iff]
    constructor
    · calc
        (∑ j, (f j)^2) ≤ ∑ j : V, (∑ u : V, f u) * f j := by
          apply sum_le_sum
          intro j _
          have hj : f j ≤ ∑ u : V, f u := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ j)
          simpa only [pow_two] using Nat.mul_le_mul_right (f j) hj
        _ = _ := (mul_sum ..).symm
    · calc
        (∑ j, (f j)^2) ≤ ∑ j : V, 16 * f j := by
          apply sum_le_sum
          intro j _
          simpa only [pow_two] using Nat.mul_le_mul_right (f j) (cap j)
        _ = _ := (mul_sum ..).symm
  · simp only [hi,if_false,limit,if_true]
    apply sum_le_sum
    intro j _
    have h := cold hi j
    rcases (by omega : f j = 0 ∨ f j = 1) with a|a <;> simp [a]

set_option maxHeartbeats 2000000 in
theorem bank_price {k : ℕ} (R : Fin k → Box) (H : Finset V)
    (good : ∀ t, Area.Moments.EmptyRectangle matrix (R t).1 (R t).2)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (cap : ∀ i j, extra matrix R i j ≤ 16)
    (light : ∀ i ∉ H, ∀ j, extra matrix R i j ≤ 1)
    (area : (∑ i, rowLoad matrix R i) ≤ 245) :
    (1000000 : ℝ)*(31-k) ≤ 11907700 + 535600*H.card := by
  classical
  have goodT (t : Fin k) : Area.Moments.EmptyRectangle (transposeMatrix matrix) (flip R t).1 (flip R t).2 :=
    fun j hj i hi => good t i hi j hj
  have coverT (j i : V) (h : transposeMatrix matrix j i = false) :
      ∃ t, j ∈ (flip R t).1 ∧ i ∈ (flip R t).2 := by
    obtain ⟨t,hi,hj⟩ := covers i j h
    exact ⟨t,hj,hi⟩
  have onesT (j i : V) (h : transposeMatrix matrix j i = false) : code i j = 1 := by
    change matrix i j = false at h
    simp [PEqualNP.Outside.L_meta_10006.code,h]
  obtain ⟨den,proj⟩ := row_loss_data R (fun j i => code i j) goodT coverT row_counts onesT signedData_transpose
  have one (i : V) : 1000000 * projectionLoss (rowLoad matrix R i) (∑ j, (extra matrix R i j)^2) ≤
      (356300 : ℝ) + 3520 * rowLoad matrix R i + 535600 * (if i ∈ H then (1:ℝ) else 0) := by
    let d := rowLoad matrix R i
    let u := ∑ j, (extra matrix R i j)^2
    let h : ℕ := if i ∈ H then 1 else 0
    have dlt : d < 246 := by
      have hh : d ≤ ∑ y : V, rowLoad matrix R y := single_le_sum (f:=rowLoad matrix R) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have hlt : h < 2 := by unfold h; split <;> decide
    have hcap : u ≤ limit d h := square_bound _ H i (cap i) (light i)
    have pos := den i
    have pn : (0 : ℤ) ≤ rationalDenom d u := by
      have hn : (0 : ℝ) ≤ (rationalDenom d u : ℝ) := by rw [rationalDenom_real]; exact pos.le
      exact_mod_cast hn
    have hx := loss_of_numeric_bound d u (fee d h)
      (fits_sound (prices ⟨d,dlt⟩ ⟨h,hlt⟩) hcap (le_refl _) pn) pos
    have hy : 1000000 * projectionLoss d u ≤ (356300 : ℝ) + 3520*d + 535600*h := by
      simpa only [fee,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using hx
    change 1000000 * projectionLoss d u ≤ (356300 : ℝ) + 3520*d + 535600*(if i ∈ H then 1 else 0)
    by_cases hi : i ∈ H
    · simpa only [h,hi,if_true,Nat.cast_one] using hy
    · simpa only [h,hi,if_false,Nat.cast_zero] using hy
  have every := sum_le_sum (s:=(univ : Finset V)) (fun i _ => one i)
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at every
  have card : (∑ i : V, (if i ∈ H then (1:ℝ) else 0)) = H.card := by simp
  rw [card] at every
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at every
  have a : (∑ i : V, (rowLoad matrix R i : ℝ)) ≤ 245 := by exact_mod_cast area
  linarith

end PEqualNP.Outside.L_meta_10008.PackedAxes
