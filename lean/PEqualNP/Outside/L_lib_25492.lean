import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25492_aux

open Finset

private abbrev Choice (n m : ℕ) := Fin n × Fin 10 → Fin m

private noncomputable def restricted {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    Finset (Choice n m) :=
  Fintype.piFinset fun z => if z ∈ S.product (univ : Finset (Fin 10)) then T else univ

private theorem restricted_card {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (restricted S T).card = T.card ^ (10 * S.card) * m ^ (10 * (n - S.card)) := by
  classical
  let Q := S.product (univ : Finset (Fin 10))
  have hQ : Q.card = 10 * S.card := by simp [Q, mul_comm]
  have hS : S.card ≤ n := by simpa using card_le_univ S
  have hFilter : ((univ : Finset (Fin n × Fin 10)).filter fun z => z ∈ Q) = Q := by
    ext z
    simp
  have hOther : ((univ : Finset (Fin n × Fin 10)).filter fun z => z ∉ Q) = univ \ Q := by
    ext z
    simp
  have hRest : ((univ : Finset (Fin n × Fin 10)) \ Q).card = 10 * (n - S.card) := by
    rw [card_sdiff_of_subset (subset_univ Q), hQ]
    simpa [Fintype.card_prod, mul_comm] using (Nat.mul_sub_left_distrib 10 n S.card).symm
  rw [restricted, Fintype.card_piFinset]
  change (∏ z : Fin n × Fin 10, (if z ∈ Q then T else univ).card) = _
  simp only [apply_ite Finset.card, card_univ, Fintype.card_fin]
  rw [prod_ite, hFilter, hOther]
  simp [hQ, hRest]

private noncomputable def badAt (n m s : ℕ) : Finset (Choice n m) := by
  classical
  exact ((univ : Finset (Fin n)).powersetCard s).biUnion fun S =>
    ((univ : Finset (Fin m)).powersetCard s).biUnion fun T => restricted S T

private theorem bad_card (n m s : ℕ) :
    (badAt n m s).card ≤ n.choose s * m.choose s * s ^ (10 * s) * m ^ (10 * (n - s)) := by
  classical
  unfold badAt
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _S ∈ (univ : Finset (Fin n)).powersetCard s,
        m.choose s * (s ^ (10 * s) * m ^ (10 * (n - s))) := by
      apply sum_le_sum
      intro S hS
      apply card_biUnion_le.trans
      have h (T) (hT : T ∈ (univ : Finset (Fin m)).powersetCard s) :
          (restricted S T).card = s ^ (10 * s) * m ^ (10 * (n - s)) := by
        rw [restricted_card, (mem_powersetCard.mp hS).2, (mem_powersetCard.mp hT).2]
      rw [sum_congr rfl h]
      simp [card_powersetCard]
    _ = _ := by simp [card_powersetCard, mul_assoc]

private theorem choose_bound (N s : ℕ) (hs : 0 < s) (hN : s ≤ N) :
    (N.choose s : ℝ) ≤ (3 * (N : ℝ) / (s : ℝ)) ^ s := by
  let x : ℝ := (s : ℝ) / (N : ℝ)
  have hp : (0 : ℝ) < N := by exact_mod_cast hs.trans_le hN
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : 0 < x := div_pos hsp hp
  have term : (N.choose s : ℝ) * x ^ s ≤ (x + 1) ^ N := by
    rw [add_pow]
    have hmem : s ∈ range (N + 1) := mem_range.mpr (by omega)
    have bound := single_le_sum (f := fun j => x ^ j * (1 : ℝ) ^ (N - j) * (N.choose j : ℝ))
      (fun _ _ => by positivity) hmem
    simpa only [one_pow, mul_one, mul_comm] using bound
  have upper : (x + 1) ^ N ≤ (3 : ℝ) ^ s := by
    have hscale : (N : ℝ) * x = s := by
      dsimp [x]
      field_simp
    calc
      _ ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
      _ = Real.exp (s : ℝ) := by rw [← Real.exp_nat_mul, hscale]
      _ = (Real.exp 1) ^ s := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
  have div := (le_div_iff₀ (pow_pos hx s)).mpr (term.trans upper)
  calc
    _ ≤ (3 : ℝ) ^ s / x ^ s := div
    _ = _ := by
      rw [← div_pow]
      congr 1
      dsimp [x]
      field_simp

private theorem bad_ratio (n m s : ℕ) (hm : 0 < m) (hs : 0 < s) (hsn : s ≤ n)
    (hsm : s ≤ m) (hnm : 3 * n ≤ 4 * m) (hsmall : 3 * s ≤ 2 * m) :
    ((badAt n m s).card : ℝ) / (m : ℝ) ^ (10 * n) ≤ (1 / 2 : ℝ) ^ s := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let x : ℝ := (s : ℝ) / m
  let y : ℝ := (n : ℝ) / m
  have hy : y ≤ (4 / 3 : ℝ) := by
    apply (div_le_div_iff₀ hmR (by norm_num : (0 : ℝ) < 3)).mpr
    exact_mod_cast (by simpa [mul_comm] using hnm : n * 3 ≤ 4 * m)
  have hx : x ≤ (2 / 3 : ℝ) := by
    apply (div_le_div_iff₀ hmR (by norm_num : (0 : ℝ) < 3)).mpr
    exact_mod_cast (by simpa [mul_comm] using hsmall : s * 3 ≤ 2 * m)
  have factored : (m : ℝ) ^ (10 * n) = (m : ℝ) ^ (10 * s) * (m : ℝ) ^ (10 * (n - s)) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ ((n.choose s : ℝ) * (m.choose s : ℝ) * (s : ℝ) ^ (10 * s) * (m : ℝ) ^ (10 * (n - s))) /
        (m : ℝ) ^ (10 * n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast bad_card n m s) (by positivity)
    _ = (n.choose s : ℝ) * (m.choose s : ℝ) * x ^ (10 * s) := by
      dsimp [x]
      rw [factored, div_pow]
      field_simp
    _ ≤ (3 * (n : ℝ) / s) ^ s * (3 * (m : ℝ) / s) ^ s * x ^ (10 * s) := by
      have left := choose_bound n s hs hsn
      have right := choose_bound m s hs hsm
      gcongr
    _ = (9 * y * x ^ 8) ^ s := by
      rw [pow_mul x 10 s, ← mul_pow, ← mul_pow]
      congr 1
      dsimp [x, y]
      field_simp
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by dsimp [x, y]; positivity) _ _
      calc
        _ ≤ 9 * (4 / 3 : ℝ) * (2 / 3 : ℝ) ^ 8 := by
          have hx0 : 0 ≤ x := by dsimp [x]; positivity
          have hy0 : 0 ≤ y := by dsimp [y]; positivity
          gcongr
        _ ≤ _ := by norm_num

private theorem half_sum (k : ℕ) :
    (∑ j ∈ range k, (1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ _ k]
    ring

theorem construction (n m : ℕ) (hm : 0 < m) (hnm : 3 * n ≤ 4 * m) :
    ∃ a : Fin n → Fin 10 → Fin m, ∀ S : Finset (Fin n), 2 * S.card ≤ n →
      S.card ≤ ((S.product (univ : Finset (Fin 10))).image (fun z => a z.1 z.2)).card := by
  classical
  let excluded := (range (n / 2)).biUnion fun j => badAt n m (j + 1)
  let total := (m : ℝ) ^ (10 * n)
  have htot : 0 < total := by
    dsimp [total]
    exact pow_pos (by exact_mod_cast hm) _
  have ratio : (excluded.card : ℝ) / total ≤ ∑ j ∈ range (n / 2), (1 / 2 : ℝ) ^ (j + 1) := by
    calc
      _ ≤ ((∑ j ∈ range (n / 2), (badAt n m (j + 1)).card : ℕ) : ℝ) / total :=
        div_le_div_of_nonneg_right (by exact_mod_cast (card_biUnion_le :
          excluded.card ≤ ∑ j ∈ range (n / 2), (badAt n m (j + 1)).card)) htot.le
      _ = ∑ j ∈ range (n / 2), ((badAt n m (j + 1)).card : ℝ) / total := by
        rw [Nat.cast_sum, sum_div]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have h := mem_range.mp hj
        exact bad_ratio n m (j + 1) hm (by omega) (by omega) (by omega) hnm (by omega)
  have fewer : (excluded.card : ℝ) < total := by
    rw [half_sum] at ratio
    have h := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n / 2)
    exact (div_lt_one htot).mp (ratio.trans_lt (by linarith))
  have not_all : ∃ f : Choice n m, f ∉ excluded := by
    by_contra! covered
    have all : (univ : Finset (Choice n m)) ⊆ excluded := fun f _ => covered f
    have count : m ^ (10 * n) ≤ excluded.card := by
      simpa [Fintype.card_fun, Fintype.card_prod, mul_comm] using card_le_card all
    exact (not_le_of_gt fewer) (by dsimp [total]; exact_mod_cast count)
  obtain ⟨f, hf⟩ := not_all
  refine ⟨fun i c => f (i, c), ?_⟩
  intro S hS
  let Q := S.product (univ : Finset (Fin 10))
  let R := Q.image f
  change S.card ≤ R.card
  by_contra! hBad
  have hsm : S.card ≤ m := by omega
  obtain ⟨T, hRT, _, hT⟩ := exists_subsuperset_card_eq (subset_univ R) hBad.le
    (show S.card ≤ (univ : Finset (Fin m)).card by simpa using hsm)
  have hs : S.card - 1 + 1 = S.card := by omega
  have jIn : S.card - 1 ∈ range (n / 2) := mem_range.mpr (by omega)
  have sIn : S ∈ (univ : Finset (Fin n)).powersetCard (S.card - 1 + 1) := by
    rw [hs]
    exact mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have tIn : T ∈ (univ : Finset (Fin m)).powersetCard (S.card - 1 + 1) := by
    rw [hs]
    exact mem_powersetCard.mpr ⟨subset_univ _, hT⟩
  have restricted_mem : f ∈ restricted S T := by
    apply Fintype.mem_piFinset.mpr
    intro z
    by_cases hz : z ∈ Q
    · simpa only [Q, ite_eq_left hz] using hRT (mem_image_of_mem f hz)
    · simp only [Q, ite_eq_right hz, mem_univ]
  apply hf
  exact mem_biUnion.mpr ⟨S.card - 1, jIn,
    mem_biUnion.mpr ⟨S, sIn, mem_biUnion.mpr ⟨T, tIn, restricted_mem⟩⟩⟩

end PEqualNP.Outside.L_lib_25492_aux

theorem PEqualNP.Outside.L_lib_25492 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ n : Nat, let m := (3*n+3)/4
      ∃ a : Fin n → Fin 10 → Fin m, ∀ S : Finset (Fin n), 2*S.card ≤ n →
        S.card ≤ ((S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)).card := by
  intro n m
  by_cases hn : n = 0
  · subst n
    refine ⟨fun i => i.elim0, ?_⟩
    intro S hS
    have h : S.card = 0 := by omega
    rw [h]
    exact Nat.zero_le _
  · have hm : 0 < m := by dsimp [m]; omega
    have hnm : 3 * n ≤ 4 * m := by dsimp [m]; omega
    obtain ⟨a, ha⟩ := PEqualNP.Outside.L_lib_25492_aux.construction n m hm hnm
    refine ⟨a, ?_⟩
    intro S hS
    have same : @Finset.image _ (Fin m) (fun x y => Classical.propDecidable (x = y))
        (fun z : Fin n × Fin 10 => a z.1 z.2) (S.product Finset.univ) =
        (S.product Finset.univ).image (fun z => a z.1 z.2) := by
      ext x
      simp
    rw [same]
    exact ha S hS
