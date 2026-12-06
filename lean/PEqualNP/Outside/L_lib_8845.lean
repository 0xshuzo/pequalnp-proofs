import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace PEqualNP.Outside.L_lib_8845

open Finset

variable {α : Type*}

/-- The members of the downward-closed family at one cardinality. -/
noncomputable def layer (S : Finset α) (D : Finset α → Prop) (j : ℕ) : Finset (Finset α) :=
  @Finset.filter _ D (fun A => Classical.propDecidable (D A)) (S.powersetCard j)

theorem mem_layer {S A : Finset α} {D : Finset α → Prop} {j : ℕ} :
    A ∈ layer S D j ↔ (A ⊆ S ∧ A.card = j) ∧ D A := by
  simp only [layer, Finset.mem_filter, Finset.mem_powersetCard]

/-- Count inclusions between the two layers, first by the larger set, then by the smaller. -/
theorem layer_bound (S : Finset α) (D : Finset α → Prop)
    (down : ∀ A B, A ⊆ B → D B → D A) {j r : ℕ} (hj : j ≤ r) :
    (layer S D r).card * S.card.choose j ≤ (layer S D j).card * S.card.choose r := by
  classical
  have count : (layer S D r).card * r.choose j ≤
      (layer S D j).card * (S.card - j).choose (r - j) := by
    apply Finset.card_mul_le_card_mul' (fun A B : Finset α => A ⊆ B)
    · intro B hB
      obtain ⟨⟨hBS, hBr⟩, hBD⟩ := mem_layer.mp hB
      rw [← hBr, ← Finset.card_powersetCard]
      apply Finset.card_le_card
      intro A hA
      obtain ⟨hAB, hAj⟩ := Finset.mem_powersetCard.mp hA
      exact Finset.mem_filter.mpr ⟨mem_layer.mpr ⟨⟨hAB.trans hBS, hAj⟩, down A B hAB hBD⟩, hAB⟩
    · intro A hA
      obtain ⟨⟨hAS, hAj⟩, _⟩ := mem_layer.mp hA
      rw [← hAj, ← Finset.card_filter_powersetCard_subset A S r hAS (hAj.trans_le hj)]
      apply Finset.card_le_card
      intro B hB
      obtain ⟨hB', hAB⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr (mem_layer.mp hB').1, hAB⟩
  refine le_of_mul_le_mul_right ?_ (Nat.choose_pos hj)
  calc
    _ = ((layer S D r).card * r.choose j) * S.card.choose j := by ac_rfl
    _ ≤ ((layer S D j).card * (S.card - j).choose (r - j)) * S.card.choose j :=
      Nat.mul_le_mul_right _ count
    _ = (layer S D j).card * (S.card.choose j * (S.card - j).choose (r - j)) := by ac_rfl
    _ = _ := by rw [← Nat.choose_mul hj, mul_assoc]

end PEqualNP.Outside.L_lib_8845

open PEqualNP.Outside.L_lib_8845

theorem PEqualNP.Outside.L_lib_8845 : ∀ {α : Type*} [DecidableEq α] (U C : Finset α) (H : Finset (Finset α)) (D : Finset α → Prop),
  (∀ A B, A ⊆ B → D B → D A) → ∀ m : ℕ,
  (∀ g ∈ H, g ⊆ U ∧ g.card = m) → H.Nonempty → C ⊆ U → m ≤ U.card →
  ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
  let N := U.card - C.card
  let r := m - C.card
  let w := fun j => q^j * (1-q)^(N-j)
  let tail := (Finset.range (r+1)).sum fun j => (N.choose j : ℝ) * w j
  let eps := (Finset.range (N+1)).sum fun j =>
    ((@Finset.filter _ D (fun S => Classical.propDecidable (D S)) ((U \ C).powersetCard j)).card : ℝ) * w j
  let rho := (H.card : ℝ) / (U.card.choose m : ℝ)
  let P := fun g => C ⊆ g ∧ D (g \ C)
  0 < tail → ((@Finset.filter _ P (fun g => Classical.propDecidable (P g)) H).card : ℝ) / H.card ≤
    (N.choose r : ℝ) / (U.card.choose m : ℝ) * (eps / (rho * tail)) := by
  intro α inst U C H D down m hH nonempty hCU hm q hq hq1
  let S := U \ C
  let N := U.card - C.card
  let r := m - C.card
  let w := fun j : ℕ => q^j * (1-q)^(N-j)
  let good := @Finset.filter _ (fun g => C ⊆ g ∧ D (g \ C))
    (fun _ => Classical.propDecidable _) H
  let tail := ∑ j ∈ Finset.range (r+1), (N.choose j : ℝ) * w j
  let eps := ∑ j ∈ Finset.range (N+1), ((layer S D j).card : ℝ) * w j
  change 0 < tail → (good.card : ℝ) / H.card ≤
    (N.choose r : ℝ) / (U.card.choose m : ℝ) * (eps / (((H.card : ℝ) / U.card.choose m) * tail))
  intro htail
  classical
  have hN : S.card = N := Finset.card_sdiff_of_subset hCU
  have hrN : r ≤ N := Nat.sub_le_sub_right hm _
  have good_mem {g : Finset α} (hg : g ∈ good) : g ∈ H ∧ C ⊆ g ∧ D (g \ C) := by
    simpa only [good, Finset.mem_filter] using hg
  have good_le : good.card ≤ (layer S D r).card := by
    apply Finset.card_le_card_of_injOn (fun g => g \ C)
    · intro g hg
      obtain ⟨hgH, hCg, hgD⟩ := good_mem hg
      obtain ⟨hgU, hgm⟩ := hH g hgH
      exact mem_layer.mpr ⟨⟨Finset.sdiff_subset_sdiff_left C hgU,
        by rw [Finset.card_sdiff_of_subset hCg, hgm]⟩, hgD⟩
    · intro a ha b hb hab
      have hCa := (good_mem ha).2.1
      have hCb := (good_mem hb).2.1
      simpa only [Finset.sdiff_union_of_subset hCa, Finset.sdiff_union_of_subset hCb]
        using congrArg (fun t : Finset α => t ∪ C) hab
  have w0 (j : ℕ) : 0 ≤ w j := mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hq1) _)
  have terms (j : ℕ) (hj : j ≤ r) :
      (good.card : ℝ) * N.choose j ≤ (N.choose r : ℝ) * (layer S D j).card := by
    have h := (Nat.mul_le_mul_right (S.card.choose j) good_le).trans (layer_bound S D down hj)
    rw [hN, Nat.mul_comm (layer S D j).card] at h
    exact_mod_cast h
  have partial_le : (∑ j ∈ Finset.range (r+1), ((layer S D j).card : ℝ) * w j) ≤ eps := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hrN))
    intro j _ _
    exact mul_nonneg (Nat.cast_nonneg _) (w0 j)
  have total : (good.card : ℝ) * tail ≤ (N.choose r : ℝ) * eps := by
    unfold tail
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (r+1), (N.choose r : ℝ) * (((layer S D j).card : ℝ) * w j) := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (terms j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (w0 j)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left partial_le (Nat.cast_nonneg _)
  have hHpos : (0 : ℝ) < H.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have hUpos : (0 : ℝ) < U.card.choose m := by exact_mod_cast Nat.choose_pos hm
  have rearrange : (N.choose r : ℝ) / U.card.choose m * (eps / (((H.card : ℝ) / U.card.choose m) * tail)) =
      ((N.choose r : ℝ) * eps / tail) / H.card := by
    field_simp [ne_of_gt hHpos, ne_of_gt hUpos, ne_of_gt htail]
  rw [rearrange]
  exact (div_le_div_iff_of_pos_right hHpos).2 ((le_div_iff₀ htail).2 total)
