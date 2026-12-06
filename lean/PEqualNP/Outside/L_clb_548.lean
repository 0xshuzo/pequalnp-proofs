import PEqualNP.Defs
import Mathlib.Data.Nat.Nth

namespace PEqualNP.Outside.L_clb_548_aux

private lemma sum_pow_two_lt (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma val_lt (n : ℕ) (x : Finset (Fin n)) : ∑ k ∈ x, 2 ^ (k : ℕ) < 2 ^ n := by
  have h1 : ∑ k ∈ x, 2 ^ (k : ℕ) ≤ ∑ k : Fin n, 2 ^ (k : ℕ) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h2 : ∑ k : Fin n, 2 ^ (k : ℕ) = ∑ j ∈ Finset.range n, 2 ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) n
  have h3 := sum_pow_two_lt n
  omega

private lemma sum_filter_lt_bound (n : ℕ) (x : Finset (Fin n)) (m : Fin n) :
    ∑ k ∈ x.filter (fun k : Fin n => k < m), 2 ^ (k : ℕ) < 2 ^ (m : ℕ) := by
  let f : Fin n → ℕ := fun k => k.val
  have hinj : Set.InjOn f (x.filter (fun k : Fin n => k < m)) := fun a _ b _ h => Fin.ext h
  have himg : (x.filter (fun k : Fin n => k < m)).image f ⊆ Finset.range m.val := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  have h1 : ∑ k ∈ x.filter (fun k : Fin n => k < m), 2 ^ (k : ℕ) =
      ∑ j ∈ (x.filter (fun k : Fin n => k < m)).image f, 2 ^ j :=
    (Finset.sum_image hinj).symm
  have h2 : ∑ j ∈ (x.filter (fun k : Fin n => k < m)).image f, 2 ^ j ≤
      ∑ j ∈ Finset.range m.val, 2 ^ j :=
    Finset.sum_le_sum_of_subset himg
  have h3 := sum_pow_two_lt m.val
  omega

private lemma val_inj_aux (n : ℕ) (x y : Finset (Fin n)) (m : Fin n)
    (hmx : m ∈ x) (hmy : m ∉ y)
    (hgt : ∀ k : Fin n, m < k → (k ∈ x ↔ k ∈ y)) :
    ∑ k ∈ y, 2 ^ (k : ℕ) < ∑ k ∈ x, 2 ^ (k : ℕ) := by
  have split_sum : ∀ S : Finset (Fin n),
      ∑ k ∈ S, 2 ^ (k : ℕ) =
        (∑ k ∈ S.filter (fun k => m < k), 2 ^ (k : ℕ)) +
        (∑ k ∈ S.filter (fun k => ¬ m < k), 2 ^ (k : ℕ)) :=
    fun S => (Finset.sum_filter_add_sum_filter_not S (fun k => m < k) _).symm
  have hhi : x.filter (fun k => m < k) = y.filter (fun k => m < k) := by
    ext k; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hmk⟩; exact ⟨(hgt k hmk).mp hk, hmk⟩
    · rintro ⟨hk, hmk⟩; exact ⟨(hgt k hmk).mpr hk, hmk⟩
  have hlo_y : y.filter (fun k => ¬ m < k) = y.filter (fun k => k < m) := by
    ext k; simp only [Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨hk, hle⟩
      exact ⟨hk, lt_of_le_of_ne hle (fun heq => hmy (heq ▸ hk))⟩
    · rintro ⟨hk, hlt⟩; exact ⟨hk, le_of_lt hlt⟩
  have hlo_x : 2 ^ (m : ℕ) ≤ ∑ k ∈ x.filter (fun k => ¬ m < k), 2 ^ (k : ℕ) := by
    have hm_in : m ∈ x.filter (fun k => ¬ m < k) :=
      Finset.mem_filter.mpr ⟨hmx, lt_irrefl m⟩
    exact Finset.single_le_sum (f := fun k : Fin n => 2 ^ (k : ℕ)) (fun _ _ => Nat.zero_le _) hm_in
  have hlo_y_lt := sum_filter_lt_bound n y m
  rw [split_sum y, split_sum x, hhi, hlo_y]
  omega

private lemma val_inj (n : ℕ) : Function.Injective (fun x : Finset (Fin n) => ∑ k ∈ x, 2 ^ (k : ℕ)) := by
  intro x y heq
  by_contra hne
  let A := (x \ y) ∪ (y \ x)
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext k
    have hk : k ∉ A := hemp ▸ Finset.notMem_empty k
    simp only [A, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hk
    exact ⟨hk.1, hk.2⟩
  let m := A.max' hAne
  have hmA : m ∈ A := Finset.max'_mem A hAne
  have hgt : ∀ k : Fin n, m < k → (k ∈ x ↔ k ∈ y) := by
    intro k hmk
    have hkA : k ∉ A := fun hk => not_le_of_gt hmk (Finset.le_max' A k hk)
    simp only [A, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hkA
    exact ⟨hkA.1, hkA.2⟩
  simp only [A, Finset.mem_union, Finset.mem_sdiff] at hmA
  change (∑ k ∈ x, 2 ^ (k : ℕ)) = ∑ k ∈ y, 2 ^ (k : ℕ) at heq
  rcases hmA with ⟨hmx, hmy⟩ | ⟨hmy, hmx⟩
  · have := val_inj_aux n x y m hmx hmy hgt; omega
  · have := val_inj_aux n y x m hmy hmx (fun k hmk => (hgt k hmk).symm); omega

private lemma dvd_natAbs_of_mod_eq (a b p : ℕ) (h : a % p = b % p) :
    p ∣ ((a : ℤ) - (b : ℤ)).natAbs := by
  have h1 : (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have ha : (a : ℤ) = (p : ℤ) * (a / p : ℕ) + (a % p : ℕ) := by
      exact_mod_cast (Nat.div_add_mod a p).symm
    have hb : (b : ℤ) = (p : ℤ) * (b / p : ℕ) + (b % p : ℕ) := by
      exact_mod_cast (Nat.div_add_mod b p).symm
    refine ⟨(a / p : ℕ) - (b / p : ℕ), ?_⟩
    rw [ha, hb, h]; ring
  exact Int.natCast_dvd.mp h1

private lemma main_proof (n K : ℕ) (S : Finset (Finset (Fin n))) (hS : S.card ≤ K) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Nat.nth Nat.Prime (K ^ 2 * n - 1) ∧
      ∀ x ∈ S, ∀ x' ∈ S,
        (∑ k ∈ x, 2 ^ (k : ℕ)) % p = (∑ k ∈ x', 2 ^ (k : ℕ)) % p → x = x' := by
  have hinf := Nat.infinite_setOfPred_prime
  by_cases hdeg : K ≤ 1 ∨ n = 0
  · refine ⟨Nat.nth Nat.Prime 0, Nat.nth_mem_of_infinite hinf 0,
      Nat.nth_monotone hinf (Nat.zero_le _), ?_⟩
    intro x hx x' hx' _
    rcases hdeg with hK1 | hn0
    · exact Finset.card_le_one.mp (le_trans hS hK1) x hx x' hx'
    · subst hn0; ext k; exact Fin.elim0 k
  · push Not at hdeg
    rcases hdeg with ⟨hK2, hn1⟩
    let M := K ^ 2 * n
    have hMpos : 1 ≤ M := by
      have h1 : 4 ≤ K ^ 2 := by nlinarith
      have h2 : 1 ≤ n := Nat.pos_of_ne_zero hn1
      dsimp only [M]; nlinarith
    let Pairs := (S ×ˢ S).filter (fun e => e.1 ≠ e.2)
    have hPairs_lt : Pairs.card < K ^ 2 := by
      by_cases hS0 : S.card = 0
      · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
        have hPe : Pairs = ∅ := by simp [Pairs, hSe]
        rw [hPe, Finset.card_empty]; nlinarith
      · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
        rcases hSne with ⟨x0, hx0⟩
        have hss : Pairs ⊂ S ×ˢ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hmem : (x0, x0) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hx0, hx0⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2 rfl
        have hlt : Pairs.card < (S ×ˢ S).card := Finset.card_lt_card hss
        rw [Finset.card_product] at hlt
        have hsq : S.card * S.card ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul hS hS
        omega
    let val : Finset (Fin n) → ℕ := fun x => ∑ k ∈ x, 2 ^ (k : ℕ)
    let D : ℕ := ∏ e ∈ Pairs, ((val e.1 : ℤ) - (val e.2 : ℤ)).natAbs
    have hDpos : 0 < D := by
      apply Finset.prod_pos
      intro e he
      have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2
      have hvne : val e.1 ≠ val e.2 := fun h => hne (val_inj n h)
      have hz : ((val e.1 : ℤ) - (val e.2 : ℤ)) ≠ 0 := by omega
      exact Int.natAbs_pos.mpr hz
    have hDlt : D < 2 ^ M := by
      have h1 : D ≤ ∏ _e ∈ Pairs, 2 ^ n := by
        apply Finset.prod_le_prod
        intro e _
        have hv1 : val e.1 < 2 ^ n := val_lt n e.1
        have hv2 : val e.2 < 2 ^ n := val_lt n e.2
        omega
      rw [Finset.prod_const, ← pow_mul] at h1
      have hlt_exp : n * Pairs.card < M := by
        dsimp only [M]; rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hPairs_lt (by omega)
      exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) hlt_exp)
    have hex_ndvd : ∃ i ∈ Finset.range M, ¬ (Nat.nth Nat.Prime i ∣ D) := by
      by_contra hall
      push Not at hall
      have hprod_dvd : ∀ m : ℕ, m ≤ M → (∏ i ∈ Finset.range m, Nat.nth Nat.Prime i) ∣ D := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Finset.prod_range_succ]
          have hcop : Nat.Coprime (∏ i ∈ Finset.range m, Nat.nth Nat.Prime i) (Nat.nth Nat.Prime m) := by
            apply Nat.Coprime.prod_left
            intro i hi
            have hilt : i < m := Finset.mem_range.mp hi
            have hpi : Nat.Prime (Nat.nth Nat.Prime i) := Nat.nth_mem_of_infinite hinf i
            have hpm : Nat.Prime (Nat.nth Nat.Prime m) := Nat.nth_mem_of_infinite hinf m
            have hne : Nat.nth Nat.Prime i ≠ Nat.nth Nat.Prime m := by
              intro h; have := Nat.nth_injective hinf h; omega
            exact (Nat.coprime_primes hpi hpm).mpr hne
          exact hcop.mul_dvd_of_dvd_of_dvd (ih (by omega)) (hall m (Finset.mem_range.mpr (by omega)))
      have hprod_ge : 2 ^ M ≤ ∏ i ∈ Finset.range M, Nat.nth Nat.Prime i := by
        calc 2 ^ M = ∏ _i ∈ Finset.range M, 2 := by rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range M, Nat.nth Nat.Prime i :=
            Finset.prod_le_prod (fun i _ => (Nat.nth_mem_of_infinite hinf i).two_le)
      have hle : ∏ i ∈ Finset.range M, Nat.nth Nat.Prime i ≤ D :=
        Nat.le_of_dvd hDpos (hprod_dvd M le_rfl)
      omega
    rcases hex_ndvd with ⟨i, hi, hndvd⟩
    have hilt : i < M := Finset.mem_range.mp hi
    refine ⟨Nat.nth Nat.Prime i, Nat.nth_mem_of_infinite hinf i,
      Nat.nth_monotone hinf (by omega), ?_⟩
    intro x hx x' hx' hmod
    by_contra hne
    have hmem : (x, x') ∈ Pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx'⟩, hne⟩
    have hd1 : Nat.nth Nat.Prime i ∣ ((val x : ℤ) - (val x' : ℤ)).natAbs :=
      dvd_natAbs_of_mod_eq (val x) (val x') (Nat.nth Nat.Prime i) hmod
    have hd2 : ((val x : ℤ) - (val x' : ℤ)).natAbs ∣ D :=
      Finset.dvd_prod_of_mem (fun e : Finset (Fin n) × Finset (Fin n) =>
        ((val e.1 : ℤ) - (val e.2 : ℤ)).natAbs) hmem
    exact hndvd (dvd_trans hd1 hd2)

end PEqualNP.Outside.L_clb_548_aux

theorem PEqualNP.Outside.L_clb_548 : ∀ (n K : ℕ) (S : Finset (Finset (Fin n))), S.card ≤ K →
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ Nat.nth Nat.Prime (K ^ 2 * n - 1) ∧
    ∀ x ∈ S, ∀ x' ∈ S,
      (∑ k ∈ x, 2 ^ (k : ℕ)) % p = (∑ k ∈ x', 2 ^ (k : ℕ)) % p → x = x' := by
  exact PEqualNP.Outside.L_clb_548_aux.main_proof
