import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_025_aux.Phase
open Finset
theorem prod_add_root_mul {S : Type*} [CommRing S] [IsDomain S] {ζ : S} {r : ℕ} (hr : 0 < r)
    (hζ : IsPrimitiveRoot ζ r) (x y : S) :
    ∏ l ∈ range r, (y + ζ ^ l * x) = y ^ r + (-1) ^ (r + 1) * x ^ r := by
  classical
  have himg : (range r).image (fun l => ζ ^ l) = Polynomial.nthRootsFinset r (1 : S) := by
    apply Finset.eq_of_subset_of_card_le
    · intro μ hμ
      obtain ⟨l, _, rfl⟩ := mem_image.1 hμ
      rw [Polynomial.mem_nthRootsFinset hr, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
        one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn, card_range]
      intro i hi j hj h
      exact hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) h
  have key := hζ.pow_sub_pow_eq_prod_sub_mul y (-x) hr
  rw [← himg, prod_image] at key
  · calc ∏ l ∈ range r, (y + ζ ^ l * x) = ∏ l ∈ range r, (y - ζ ^ l * -x) :=
        prod_congr rfl fun l _ => by ring
      _ = y ^ r - (-x) ^ r := key.symm
      _ = _ := by
        rw [neg_pow]
        ring
  · intro i hi j hj h
    exact hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) h

open Polynomial
theorem oneLayer {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι) (a : ι → R) {r : ℕ} (hr : 0 < r) :
    (∏ i ∈ s, (1 + C (a i) * X^r : R[X])).coeff 0 = 1 ∧
    (∏ i ∈ s, (1 + C (a i) * X^r : R[X])).coeff r = ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ne_of_gt hr,Ne.symm (Nat.ne_of_gt hr)]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    let p := ∏ j ∈ s, (1 + C (a j) * X^r : R[X])
    change ((1 + C (a i) * X^r) * p).coeff 0 = 1 ∧
      ((1 + C (a i) * X^r) * p).coeff r = a i + ∑ j ∈ s, a j
    have e : (1 + C (a i) * X^r) * p = p + X^r * (C (a i) * p) := by ring
    have h0 : p.coeff 0 = 1 := ih.1
    have hh : p.coeff r = _ := ih.2
    rw [e]
    simp [Polynomial.coeff_X_pow_mul',Polynomial.coeff_C_mul,h0,hh,hr,Nat.not_le_of_gt hr,add_comm]

theorem phaseIsolate {R ι : Type*} [CommRing R] [IsDomain R] [DecidableEq ι]
    (s : Finset ι) (a : ι → R) {r : ℕ} (hr : 0 < r) {ζ : R} (hζ : IsPrimitiveRoot ζ r) :
    (∏ i ∈ s, ∏ j ∈ range r, (1 + C (ζ^j * a i) * X : R[X])).coeff r =
      ∑ i ∈ s, (-1:R)^(r+1) * (a i)^r := by
  have hz : IsPrimitiveRoot (C ζ : R[X]) r := hζ.map_of_injective (Polynomial.C_injective (R:=R))
  have one (i : ι) : (∏ j ∈ range r, (1 + C (ζ^j * a i) * X : R[X])) =
      1 + C ((-1:R)^(r+1) * (a i)^r) * X^r := by
    have h := prod_add_root_mul hr hz (C (a i) * X) 1
    simpa only [one_pow,map_mul,map_pow,map_neg,map_one,mul_pow,mul_assoc] using h
  simp_rw [one]
  exact (oneLayer s _ hr).2

theorem band (k : ℕ) (lo : 128 ≤ k) (hi : k ≤ 9066) :
    let r := (k+2)/3
    let b := 11*k+r-16*r
    k ≤ 3*r ∧ r ≤ b ∧ 16*r + b - r = 11*k ∧ k^2 ≤ 100 * (16*(b-r+1)) + 100 := by
  dsimp only
  have pos : (k+2)/3 ≤ k := by omega
  have sub : 16*((k+2)/3) ≤ 11*k := by omega
  have a : k ≤ 3*((k+2)/3) := by omega
  have b : (k+2)/3 ≤ 11*k + (k+2)/3 - 16*((k+2)/3) := by omega
  refine ⟨a,b,by omega,?_⟩
  by_cases hk : k ≤ 9064
  · have hpos : 128 ≤ k := lo
    have hmul := Nat.mul_le_mul_left k hk
    have hstep : k * k ≤ 9064*k := by simpa [Nat.mul_comm] using hmul
    by_cases hsmall : k < 6000
    · have hm := Nat.mul_le_mul_left k (Nat.le_of_lt hsmall)
      have hs : k^2 ≤ 6000*k := by simpa [pow_two,Nat.mul_comm] using hm
      omega
    · rw [pow_two]
      omega
  · have hlast : k = 9065 ∨ k = 9066 := by omega
    rcases hlast with rfl | rfl <;> decide

end PEqualNP.Outside.L_gct_025_aux.Phase
