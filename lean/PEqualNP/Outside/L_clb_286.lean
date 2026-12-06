import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_286

open Finset

lemma ratio_ge (N r : ℕ) (hr : r ≤ N) (c a : ℕ → ℝ) (t : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hc0 : ∀ j, 0 ≤ c j)
    (hD : 0 < ∑ j ∈ range (r+1), (N.choose j : ℝ) * a j)
    (hc : ∀ j ≤ r, t * N.choose j ≤ c j) :
    t ≤ (∑ j ∈ range (N+1), c j * a j) / (∑ j ∈ range (r+1), (N.choose j : ℝ) * a j) := by
  rw [le_div_iff₀ hD, mul_sum]
  calc ∑ j ∈ range (r+1), t * ((N.choose j : ℝ) * a j)
      ≤ ∑ j ∈ range (r+1), c j * a j := by
        apply sum_le_sum
        intro j hj
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc j (by simp at hj; omega)) (ha j)
    _ ≤ ∑ j ∈ range (N+1), c j * a j := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp at hj ⊢; omega
        · intro j _ _; exact mul_nonneg (hc0 j) (ha j)

lemma full_count {n : ℕ} (U C : Finset (Fin n)) (m j : ℕ) (e : Fin n)
    (h : C.card + j < m ∨ (e ∈ C ∧ C.card + j ≤ m)) :
    ((((U \ C).powersetCard j).filter (fun A => ((C ∪ A).erase e).card < m)).card)
      = (U \ C).card.choose j := by
  rw [filter_true_of_mem, card_powersetCard]
  intro A hA
  rw [mem_powersetCard] at hA
  have h1 := card_union_le C A
  have h2 := card_erase_le (s := C ∪ A) (a := e)
  rcases h with h | ⟨heC, h⟩
  · omega
  · have he : e ∈ C ∪ A := mem_union_left _ heC
    rw [card_erase_of_mem he]
    have : 0 < (C ∪ A).card := card_pos.mpr ⟨e, he⟩
    omega

lemma part_count {n : ℕ} (U C : Finset (Fin n)) (m r : ℕ) (e : Fin n)
    (hr : C.card + r = m) (hr1 : 1 ≤ r) (he : e ∈ U \ C) :
    (U \ C).card * ((U \ C).card - 1).choose (r - 1) ≤
      (U \ C).card * ((((U \ C).powersetCard r).filter
        (fun A => ((C ∪ A).erase e).card < m)).card) := by
  apply Nat.mul_le_mul_left
  have hcard : ((U \ C).erase e).card = (U \ C).card - 1 := card_erase_of_mem he
  rw [← hcard, ← card_powersetCard]
  apply card_le_card_of_injOn (fun B => insert e B)
  · intro B hB
    simp only [Finset.mem_coe, mem_powersetCard, mem_filter] at hB ⊢
    have heB : e ∉ B := fun h => by simpa using hB.1 h
    refine ⟨⟨insert_subset he (hB.1.trans (erase_subset _ _)), ?_⟩, ?_⟩
    · rw [card_insert_of_notMem heB, hB.2]; omega
    · have hsub : (C ∪ insert e B).erase e ⊆ C ∪ B := by
        intro x hx
        simp only [mem_erase, mem_union, mem_insert] at hx ⊢
        rcases hx with ⟨hxe, hx | hx | hx⟩
        · exact Or.inl hx
        · exact absurd hx hxe
        · exact Or.inr hx
      have := card_le_card hsub
      have := card_union_le C B
      omega
  · intro B1 hB1 B2 hB2 h
    simp only [Finset.mem_coe, mem_powersetCard] at hB1 hB2
    have h1 : e ∉ B1 := fun h => by simpa using hB1.1 h
    have h2 : e ∉ B2 := fun h => by simpa using hB2.1 h
    have := congrArg (fun s => Finset.erase s e) h
    simpa [erase_insert h1, erase_insert h2] using this

end PEqualNP.Outside.L_clb_286

theorem PEqualNP.Outside.L_clb_286 :
∀ (n : ℕ) (U C : Finset (Fin n)) (m : ℕ), C ⊆ U → C.card ≤ m → m ≤ U.card →
  ∀ q : Fin n → ℝ, (∀ e ∈ U, 0 < q e ∧ q e < 1) →
  let V := U \ C
  let r := m-C.card
  let w := fun e j => (q e)^j * (1-q e)^(V.card-j)
  (m : ℝ) ≤ ∑ e ∈ U,
    (∑ j ∈ Finset.range (V.card+1),
      ((((V.powersetCard j).filter (fun A => ((C ∪ A).erase e).card < m)).card : ℝ) * w e j)) /
    (∑ j ∈ Finset.range (r+1), (V.card.choose j : ℝ) * w e j) := by
  intro n U C m hCU hCm hmU q hq V r w
  open Finset PEqualNP.Outside.L_clb_286 in
  have hNc : V.card + C.card = U.card := card_sdiff_add_card_eq_card hCU
  have hrN : r ≤ V.card := by omega
  have key : ∀ e ∈ U, ∀ t : ℝ, (∀ j ≤ r, t * (V.card.choose j : ℝ) ≤
      ((((V.powersetCard j).filter (fun A => ((C ∪ A).erase e).card < m)).card : ℝ))) →
      t ≤ (∑ j ∈ Finset.range (V.card+1),
      ((((V.powersetCard j).filter (fun A => ((C ∪ A).erase e).card < m)).card : ℝ) * w e j)) /
      (∑ j ∈ Finset.range (r+1), (V.card.choose j : ℝ) * w e j) := by
    intro e he t ht
    obtain ⟨hq0, hq1⟩ := hq e he
    have ha : ∀ j, 0 ≤ w e j := fun j => by
      show 0 ≤ (q e)^j * (1-q e)^(V.card-j)
      exact mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (by linarith) _)
    apply ratio_ge V.card r hrN _ (fun j => w e j) t ha (fun j => by positivity) _ ht
    have h0 : 0 < (V.card.choose 0 : ℝ) * w e 0 := by
      show 0 < (V.card.choose 0 : ℝ) * ((q e)^0 * (1-q e)^(V.card-0))
      have : 0 < 1 - q e := by linarith
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      positivity
    exact lt_of_lt_of_le h0 (single_le_sum (f := fun j => (V.card.choose j : ℝ) * w e j)
      (fun j _ => mul_nonneg (by positivity) (ha j)) (by simp))
  rw [← sum_sdiff hCU]
  have hC : (C.card : ℝ) ≤ ∑ e ∈ C, (∑ j ∈ Finset.range (V.card+1),
      ((((V.powersetCard j).filter (fun A => ((C ∪ A).erase e).card < m)).card : ℝ) * w e j)) /
      (∑ j ∈ Finset.range (r+1), (V.card.choose j : ℝ) * w e j) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    apply sum_le_sum
    intro e heC
    apply key e (hCU heC) 1
    intro j hj
    rw [full_count U C m j e (Or.inr ⟨heC, by omega⟩)]
    simp [V]
  have hV : (r : ℝ) ≤ ∑ e ∈ V, (∑ j ∈ Finset.range (V.card+1),
      ((((V.powersetCard j).filter (fun A => ((C ∪ A).erase e).card < m)).card : ℝ) * w e j)) /
      (∑ j ∈ Finset.range (r+1), (V.card.choose j : ℝ) * w e j) := by
    rcases Nat.eq_zero_or_pos V.card with hN0 | hNpos
    · have : r = 0 := by omega
      rw [this, card_eq_zero.mp hN0]
      simp
    have hNR : (0 : ℝ) < V.card := by exact_mod_cast hNpos
    calc (r : ℝ) = ∑ e ∈ V, (r : ℝ) / V.card := by
          rw [sum_const, nsmul_eq_mul]; field_simp
      _ ≤ _ := by
        apply sum_le_sum
        intro e heV
        apply key e (sdiff_subset heV) _
        intro j hj
        have hc0 : (0 : ℝ) ≤ (V.card.choose j : ℝ) := by positivity
        rcases Nat.lt_or_ge j r with hjr | hjr
        · rw [full_count U C m j e (Or.inl (by omega))]
          have : (r : ℝ) / V.card ≤ 1 := by
            rw [div_le_one hNR]; exact_mod_cast hrN
          nlinarith
        · have hjr' : j = r := by omega
          rw [hjr']
          rcases Nat.eq_zero_or_pos r with hj0 | hj0
          · rw [hj0]; simp
          have hp := part_count U C m r e (by omega) hj0 heV
          have hid := Nat.add_one_mul_choose_eq (V.card - 1) (r - 1)
          rw [Nat.sub_add_cancel hNpos, Nat.sub_add_cancel hj0] at hid
          rw [hid] at hp
          have hp' : ((V.card.choose r : ℝ) * r) ≤ (V.card : ℝ) *
              ((((V.powersetCard r).filter (fun A => ((C ∪ A).erase e).card < m)).card : ℝ)) := by
            exact_mod_cast hp
          rw [div_mul_eq_mul_div, div_le_iff₀ hNR]
          linarith
  have hm : (m : ℝ) = (r : ℝ) + C.card := by
    have : r + C.card = m := by omega
    exact_mod_cast this.symm
  linarith
