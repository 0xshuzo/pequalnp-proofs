import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_870_aux

def s (a b : Bool) : ℤ := if a = true ∧ b = true then -1 else 1

def chi {m : ℕ} (x y : Fin m → Bool) : ℤ := ∏ i, s (x i) (y i)

theorem chi_eq {m : ℕ} (x y : Fin m → Bool) :
    chi x y = (-1) ^ (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card := by
  unfold chi s
  rw [Finset.prod_ite]
  simp [Finset.prod_const]

theorem chi_odd {m : ℕ} (x y : Fin m → Bool)
    (h : Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card) : chi x y = -1 := by
  rw [chi_eq]; exact h.neg_one_pow

theorem chi_even {m : ℕ} (x y : Fin m → Bool)
    (h : ¬ Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card) : chi x y = 1 := by
  rw [chi_eq]; exact (Nat.not_odd_iff_even.mp h).neg_one_pow

theorem chi_pm {m : ℕ} (x y : Fin m → Bool) : chi x y = 1 ∨ chi x y = -1 := by
  by_cases h : Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card
  · exact Or.inr (chi_odd x y h)
  · exact Or.inl (chi_even x y h)

theorem sum_s (a b : Bool) : ∑ c : Bool, s c a * s c b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> simp [s]

theorem sum_chi_mul {m : ℕ} (y y' : Fin m → Bool) :
    ∑ x : Fin m → Bool, chi x y * chi x y' = if y = y' then 2 ^ m else 0 := by
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c => s c (y i) * s c (y' i))]
  simp_rw [sum_s]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ y' i := by
      by_contra hc; exact h (funext (fun i => not_not.mp (fun hi => hc ⟨i, hi⟩)))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem chi_zero {m : ℕ} (x : Fin m → Bool) : chi x (fun _ => false) = 1 := by
  unfold chi s; simp

theorem parseval {m : ℕ} (B : Finset (Fin m → Bool)) :
    ∑ x : Fin m → Bool, (∑ y ∈ B, chi x y) ^ 2 = 2 ^ m * B.card := by
  calc ∑ x : Fin m → Bool, (∑ y ∈ B, chi x y) ^ 2
      = ∑ y ∈ B, ∑ y' ∈ B, ∑ x : Fin m → Bool, chi x y * chi x y' := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]
    _ = 2 ^ m * B.card := by
        simp_rw [sum_chi_mul]
        simp [Finset.sum_ite_eq, Finset.sum_const, mul_comm]

theorem chi_xor {m : ℕ} (a b y : Fin m → Bool) :
    chi (fun i => xor (a i) (b i)) y = chi a y * chi b y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  beta_reduce
  generalize a i = p
  generalize b i = q
  generalize y i = r
  cases p <;> cases q <;> cases r <;> simp [s]

theorem rect {m : ℕ} (A B : Finset (Fin m → Bool)) (h : ∀ x ∈ A, ∀ y ∈ B, chi x y = -1) :
    2 * (A.card * B.card) ≤ 2 ^ m := by
  rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
  · simp [hA]
  rcases B.eq_empty_or_nonempty with hB | ⟨b0, hb0⟩
  · simp [hB]
  set A2 := A.image (fun x => fun i => xor (a i) (x i)) with hA2
  have hinj : Function.Injective (fun x : Fin m → Bool => fun i => xor (a i) (x i)) := by
    intro x x' hx
    funext i
    have := congrFun hx i
    simpa using this
  have hc2 : A2.card = A.card := Finset.card_image_of_injective _ hinj
  have hval2 : ∀ x ∈ A2, ∑ y ∈ B, chi x y = B.card := by
    intro x hx
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.sum_congr rfl (fun y hy => by rw [chi_xor, h a ha y hy, h x' hx' y hy])]
    simp
  have hval1 : ∀ x ∈ A, ∑ y ∈ B, chi x y = -(B.card : ℤ) := by
    intro x hx
    rw [Finset.sum_congr rfl (fun y hy => h x hx y hy)]
    simp
  have hBpos : (0 : ℤ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨b0, hb0⟩
  have hdisj : Disjoint A A2 := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    have h1 := hval1 x hx
    have h2 := hval2 x hx2
    rw [h1] at h2
    linarith
  have hsum : ∑ x ∈ A ∪ A2, (∑ y ∈ B, chi x y) ^ 2 = 2 * A.card * (B.card : ℤ) ^ 2 := by
    have e1 : ∑ x ∈ A, (∑ y ∈ B, chi x y) ^ 2 = ∑ x ∈ A, (B.card : ℤ) ^ 2 :=
      Finset.sum_congr rfl (fun x hx => by rw [hval1 x hx]; ring)
    have e2 : ∑ x ∈ A2, (∑ y ∈ B, chi x y) ^ 2 = ∑ x ∈ A2, (B.card : ℤ) ^ 2 :=
      Finset.sum_congr rfl (fun x hx => by rw [hval2 x hx])
    rw [Finset.sum_union hdisj, e1, e2]
    simp [hc2]
    ring
  have hle : ∑ x ∈ A ∪ A2, (∑ y ∈ B, chi x y) ^ 2 ≤ ∑ x : Fin m → Bool, (∑ y ∈ B, chi x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [hsum, parseval] at hle
  have : (2 * (A.card * B.card) : ℤ) ≤ 2 ^ m := by
    have h3 : (2 * A.card * B.card : ℤ) * B.card ≤ 2 ^ m * B.card := by nlinarith
    have := le_of_mul_le_mul_right h3 hBpos
    linarith
  exact_mod_cast this

theorem sum_all {m : ℕ} : ∑ p ∈ (Finset.univ : Finset (Fin m → Bool)) ×ˢ (Finset.univ : Finset (Fin m → Bool)), chi p.1 p.2 = 2 ^ m := by
  rw [Finset.sum_product_right]
  have : ∀ y : Fin m → Bool, ∑ x : Fin m → Bool, chi x y = if y = (fun _ => false) then 2 ^ m else 0 := by
    intro y
    rw [← sum_chi_mul y (fun _ => false)]
    simp [chi_zero]
  simp_rw [this]
  simp

theorem count_odd {m : ℕ} :
    2 * (((Finset.univ : Finset (Fin m → Bool)) ×ˢ (Finset.univ : Finset (Fin m → Bool))).filter (fun p => chi p.1 p.2 = -1)).card + 2 ^ m = 4 ^ m := by
  set U := (Finset.univ : Finset (Fin m → Bool)) ×ˢ (Finset.univ : Finset (Fin m → Bool))
  have hU : U.card = 4 ^ m := by
    simp [U, Finset.card_univ, ← mul_pow]
  have h1 : ∑ p ∈ U, chi p.1 p.2 = ∑ p ∈ U, (1 - 2 * (if chi p.1 p.2 = -1 then 1 else 0)) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rcases chi_pm p.1 p.2 with h | h <;> simp [h]
  rw [sum_all, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hU] at h1
  have : (2 * (U.filter (fun p => chi p.1 p.2 = -1)).card + 2 ^ m : ℤ) = 4 ^ m := by
    push_cast at h1 ⊢; linarith
  exact_mod_cast this

theorem main : ∀ (m n k : ℕ) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool),
    (∀ p : ℕ, (∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin m → Bool), (e x y).getD p false = (e x y').getD p false)) →
    (∀ (x y : Fin m → Bool),
      ((∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card)) →
    2 ^ m ≤ n.choose k + 1 := by
  intro m n k e he hiff
  set U := (Finset.univ : Finset (Fin m → Bool)) ×ˢ (Finset.univ : Finset (Fin m → Bool)) with hU
  set O := U.filter (fun p => chi p.1 p.2 = -1) with hO
  let good : Finset (Fin n) → (Fin m → Bool) → (Fin m → Bool) → Prop := fun S x y =>
    ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true
  classical
  let R : Finset (Fin n) → Finset ((Fin m → Bool) × (Fin m → Bool)) := fun S =>
    U.filter (fun p => good S p.1 p.2)
  have hsub : O ⊆ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion R := by
    intro p hp
    have hc : chi p.1 p.2 = -1 := (Finset.mem_filter.mp hp).2
    have hodd : Odd (Finset.univ.filter (fun i : Fin m => p.1 i = true ∧ p.2 i = true)).card := by
      by_contra hn
      rw [chi_even _ _ hn] at hc
      norm_num at hc
    obtain ⟨S, hS, hg⟩ := (hiff p.1 p.2).mpr hodd
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard_univ.mpr hS,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hg⟩⟩
  have hRO : ∀ S, S.card = k → ∀ p ∈ R S, chi p.1 p.2 = -1 := by
    intro S hS p hp
    exact chi_odd _ _ ((hiff p.1 p.2).mp ⟨S, hS, (Finset.mem_filter.mp hp).2⟩)
  have hrect : ∀ S x y x' y', good S x y → good S x' y' → good S x y' := by
    intro S x y x' y' h1 h2 i hi j hj hij
    rcases he ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) with hx | hy
    · rw [hx x x' y']; exact h2 i hi j hj hij
    · rw [hy x y' y]; exact h1 i hi j hj hij
  have hR : ∀ S, S.card = k → 2 * (R S).card ≤ 2 ^ m := by
    intro S hS
    have h1 : R S ⊆ (R S).image Prod.fst ×ˢ (R S).image Prod.snd := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_product] at h2
    have h3 := rect ((R S).image Prod.fst) ((R S).image Prod.snd) (by
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      have hg := hrect S p.1 p.2 q.1 q.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
      exact hRO S hS (p.1, q.2) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hg⟩))
    omega
  have hO1 := Finset.card_le_card hsub
  have hO2 := Finset.card_biUnion_le (s := Finset.powersetCard k (Finset.univ : Finset (Fin n))) (t := R)
  have hO3 : ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), 2 * (R S).card ≤
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), 2 ^ m :=
    Finset.sum_le_sum (fun S hS => hR S (Finset.mem_powersetCard_univ.mp hS))
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hO3
  have hcnt := @count_odd m
  have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have hpos : 0 < 2 ^ m := by positivity
  have key : 2 ^ m * 2 ^ m ≤ 2 ^ m * (n.choose k + 1) := by
    have : 2 * O.card ≤ n.choose k * 2 ^ m := by omega
    nlinarith
  exact Nat.le_of_mul_le_mul_left key hpos

end PEqualNP.Outside.L_clb_870_aux

theorem PEqualNP.Outside.L_clb_870 : (
  ∀ (m n k : ℕ) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool),
    (∀ p : ℕ, (∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin m → Bool), (e x y).getD p false = (e x y').getD p false)) →
    (∀ (x y : Fin m → Bool),
      ((∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card)) →
    2 ^ m ≤ n.choose k + 1
  ) := by
  exact PEqualNP.Outside.L_clb_870_aux.main
