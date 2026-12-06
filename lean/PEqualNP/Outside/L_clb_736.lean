import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_736_aux

theorem bits_inj {A a b : ℕ} (ha : a < 2 ^ A) (hb : b < 2 ^ A)
    (h : ∀ j, j < A → a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < A
  · exact h j hj
  · have hp : 2 ^ A ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hp)]

end PEqualNP.Outside.L_clb_736_aux

theorem PEqualNP.Outside.L_clb_736 : (
  ∀ (n l g M : ℕ) (f : Finset (Fin n) → Prop) (tm : Fin M → Finset (Fin n × Bool)), 1 ≤ n → 1 ≤ g →
    (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
    (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g →
      (f S ↔ ∃ a : Fin M, ∀ p ∈ tm a, (p.1 ∈ S ↔ p.2 = true))) →
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
      d ≤ Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1) ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) ∧
      ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
        o (τ x y) ∈ x ∧ o (τ x y) ∉ y
  ) := by
  intro n l g M f tm hn hg hmono hdnf
  classical
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    refine ⟨0, fun _ _ _ => false, fun _ => ⟨0, hn⟩, Nat.zero_le _, fun t => t.elim0, ?_⟩
    intro x y hx hy hfx hfy hxy
    exfalso
    obtain ⟨a, _⟩ := (hdnf x (by omega) (by omega)).1 hfx
    exact a.elim0
  · have hMA : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
    have hnK : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
    generalize Nat.clog 2 M = A at hMA ⊢
    generalize Nat.clog 2 (n + 1) = K at hnK ⊢

    let sat : Fin M → Finset (Fin n) → Prop := fun a S => ∀ p ∈ tm a, (p.1 ∈ S ↔ p.2 = true)
    let aOf : Finset (Fin n) → Fin M := fun x =>
      if h : ∃ a, sat a x then h.choose else ⟨0, hM⟩

    let sOf : Finset (Fin n) → ℕ := fun x => (∑ k ∈ x, k.val) % n

    let P : Fin M → Finset (Fin n) := fun a => Finset.univ.filter (fun i => (i, true) ∈ tm a)
    let N : Fin M → Finset (Fin n) := fun a => Finset.univ.filter (fun i => (i, false) ∈ tm a)

    let fl : Fin M → Finset (Fin n) → Bool := fun a y => decide ((y ∩ N a).card ≤ g)
    let nm : Fin M → ℕ → Finset (Fin n) → Fin n := fun a s y =>
      if fl a y = true then (if h : ∃ i, i ∈ P a \ y then h.choose else ⟨0, hn⟩)
      else (if h : ∃ i : Fin n, (∑ k ∈ y \ N a, k.val + i.val) % n = s then h.choose
        else ⟨0, hn⟩)
    let τ : Finset (Fin n) → Finset (Fin n) → Fin (A + 1 + 2 * K) → Bool := fun x y t =>
      if t.val < A then (aOf x).val.testBit t.val
      else if t.val = A then fl (aOf x) y
      else if t.val < A + 1 + K then (sOf x).testBit (t.val - (A + 1))
      else (nm (aOf x) (sOf x) y).val.testBit (t.val - (A + 1 + K))
    let o : (Fin (A + 1 + 2 * K) → Bool) → Fin n := fun w =>
      if h : ∃ i : Fin n, ∀ j (hj : j < K), w ⟨A + 1 + K + j, by omega⟩ = i.val.testBit j
      then h.choose else ⟨0, hn⟩
    have hsOf : ∀ x, sOf x < n := fun x => Nat.mod_lt _ (by omega)
    refine ⟨A + 1 + 2 * K, τ, o, le_refl _, ?_, ?_⟩
    ·
      intro t w

      have key1 : ∀ x x' y y', A ≤ t.val → (∀ u < t, τ x y u = w u) →
          (∀ u < t, τ x' y' u = w u) → aOf x = aOf x' := by
        intro x x' y y' ht h1 h2
        apply Fin.ext
        apply PEqualNP.Outside.L_clb_736_aux.bits_inj (A := A) (lt_of_lt_of_le (aOf x).isLt hMA)
          (lt_of_lt_of_le (aOf x').isLt hMA)
        intro j hj
        have hu : (⟨j, by omega⟩ : Fin (A + 1 + 2 * K)) < t := by
          show j < t.val; omega
        have e1 := h1 _ hu
        have e2 := h2 _ hu
        simp only [τ, ite_eq_left hj] at e1 e2
        rw [e1, e2]
      have key2 : ∀ x x' y y', A + 1 + K ≤ t.val → (∀ u < t, τ x y u = w u) →
          (∀ u < t, τ x' y' u = w u) → sOf x = sOf x' := by
        intro x x' y y' ht h1 h2
        apply PEqualNP.Outside.L_clb_736_aux.bits_inj (A := K) (by have := hsOf x; omega) (by have := hsOf x'; omega)
        intro j hj
        have hu : (⟨A + 1 + j, by omega⟩ : Fin (A + 1 + 2 * K)) < t := by
          show A + 1 + j < t.val; omega
        have e1 := h1 _ hu
        have e2 := h2 _ hu
        have c1 : ¬ (A + 1 + j < A) := by omega
        have c2 : ¬ (A + 1 + j = A) := by omega
        have c3 : A + 1 + j < A + 1 + K := by omega
        have c4 : A + 1 + j - (A + 1) = j := by omega
        simp only [τ, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, c4] at e1 e2
        rw [e1, e2]
      by_cases h1 : t.val < A
      · left
        intro x y y' _ _
        simp only [τ, ite_eq_left h1]
      by_cases h2 : t.val = A
      · right
        intro x x' y hx hx'
        have e := key1 x x' y y (by omega) hx hx'
        simp only [τ, ite_eq_right h1, ite_eq_left h2, e]
      by_cases h3 : t.val < A + 1 + K
      · left
        intro x y y' _ _
        simp only [τ, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      · right
        intro x x' y hx hx'
        have e := key1 x x' y y (by omega) hx hx'
        have e' := key2 x x' y y (by omega) hx hx'
        simp only [τ, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, e, e']
    ·
      intro x y hx hy hfx hfy hxy
      obtain ⟨a0, ha0⟩ := (hdnf x (by omega) (by omega)).1 hfx
      have hsat : sat (aOf x) x := by
        have h : ∃ a, sat a x := ⟨a0, ha0⟩
        simp only [aOf, dite_eq_left h]
        exact h.choose_spec

      have hP : ∀ k, (k, true) ∈ tm (aOf x) → k ∈ x := fun k hk => (hsat _ hk).2 rfl
      have hN : ∀ k, (k, false) ∈ tm (aOf x) → k ∉ x := by
        intro k hk hkx
        have := (hsat _ hk).1 hkx
        exact Bool.noConfusion this
      have hmP : ∀ k, k ∈ P (aOf x) ↔ (k, true) ∈ tm (aOf x) := by
        intro k; simp [P]
      have hmN : ∀ k, k ∈ N (aOf x) ↔ (k, false) ∈ tm (aOf x) := by
        intro k; simp [N]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hxy
      have hixy : i ∈ x \ y := by rw [hi]; exact Finset.mem_singleton_self i
      have hix : i ∈ x := (Finset.mem_sdiff.1 hixy).1
      have hiy : i ∉ y := (Finset.mem_sdiff.1 hixy).2

      have hname : nm (aOf x) (sOf x) y = i := by
        by_cases hb : fl (aOf x) y = true
        · have hcard : (y ∩ N (aOf x)).card ≤ g := by
            simpa [fl] using hb

          have hsub : P (aOf x) \ y ⊆ {i} := by
            intro k hk
            rw [← hi]
            rcases Finset.mem_sdiff.1 hk with ⟨hk1, hk2⟩
            exact Finset.mem_sdiff.2 ⟨hP k ((hmP k).1 hk1), hk2⟩
          have hne : P (aOf x) \ y ≠ ∅ := by
            intro hemp
            have hPy : ∀ k, (k, true) ∈ tm (aOf x) → k ∈ y := by
              intro k hk
              by_contra hky
              have : k ∈ P (aOf x) \ y := Finset.mem_sdiff.2 ⟨(hmP k).2 hk, hky⟩
              rw [hemp] at this
              exact Finset.notMem_empty k this
            let S := y \ N (aOf x)
            have hSsat : sat (aOf x) S := by
              rintro ⟨k, b⟩ hp
              cases b with
              | true =>
                simp only [S, Finset.mem_sdiff, hmN, iff_true]
                refine ⟨hPy k hp, fun hkN => hN k hkN (hP k hp)⟩
              | false =>
                simp only [S, Finset.mem_sdiff, hmN]
                simp [hp]
            have hc := Finset.card_sdiff_add_card_inter y (N (aOf x))
            have hSle : S.card ≤ y.card := Finset.card_le_card Finset.sdiff_subset
            have hSc : S.card = (y \ N (aOf x)).card := rfl
            have hfS : f S := (hdnf S (by omega) (by omega)).2 ⟨aOf x, hSsat⟩
            exact hfy (hmono S y Finset.sdiff_subset (by omega) (by omega) hfS)
          have hPy : P (aOf x) \ y = {i} := by
            rcases Finset.subset_singleton_iff.1 hsub with h | h
            · exact absurd h hne
            · exact h
          have h : ∃ j, j ∈ P (aOf x) \ y := ⟨i, by rw [hPy]; exact Finset.mem_singleton_self i⟩
          simp only [nm, ite_eq_left hb, dite_eq_left h]
          have hm : h.choose ∈ P (aOf x) \ y := h.choose_spec
          exact Finset.mem_singleton.1 (hsub hm)
        · have hcard : ¬ (y ∩ N (aOf x)).card ≤ g := by
            simpa [fl] using hb
          have hsub : y ∩ N (aOf x) ⊆ y \ x := by
            intro k hk
            rcases Finset.mem_inter.1 hk with ⟨hk1, hk2⟩
            exact Finset.mem_sdiff.2 ⟨hk1, hN k ((hmN k).1 hk2)⟩
          have c1 := Finset.card_sdiff_add_card_inter x y
          have c2 := Finset.card_sdiff_add_card_inter y x
          rw [Finset.inter_comm y x] at c2
          have heq : y ∩ N (aOf x) = y \ x :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have hz : y \ N (aOf x) = x ∩ y := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · rintro ⟨hky, hkN⟩
              refine ⟨?_, hky⟩
              by_contra hkx
              have : k ∈ y \ x := Finset.mem_sdiff.2 ⟨hky, hkx⟩
              rw [← heq] at this
              exact hkN (Finset.mem_inter.1 this).2
            · rintro ⟨hkx, hky⟩
              exact ⟨hky, fun hkN => hN k ((hmN k).1 hkN) hkx⟩
          have hsum : ∑ k ∈ x, k.val = ∑ k ∈ x ∩ y, k.val + i.val := by
            conv_lhs => rw [← Finset.sdiff_union_inter x y]
            rw [Finset.sum_union (Finset.disjoint_sdiff_inter x y), hi,
              Finset.sum_singleton, add_comm]
          have hiS : (∑ k ∈ y \ N (aOf x), k.val + i.val) % n = sOf x := by
            rw [hz]; simp only [sOf, hsum]
          have h : ∃ i' : Fin n, (∑ k ∈ y \ N (aOf x), k.val + i'.val) % n = sOf x := ⟨i, hiS⟩
          have hb' : ¬ (fl (aOf x) y = true) := hb
          simp only [nm, ite_eq_right hb', dite_eq_left h]
          have hc : (∑ k ∈ y \ N (aOf x), k.val + h.choose.val) % n = sOf x := h.choose_spec
          have hmod : (∑ k ∈ y \ N (aOf x), k.val + h.choose.val) ≡
              (∑ k ∈ y \ N (aOf x), k.val + i.val) [MOD n] := hc.trans hiS.symm
          have hm : h.choose.val % n = i.val % n := Nat.ModEq.add_left_cancel' _ hmod
          rw [Nat.mod_eq_of_lt h.choose.isLt, Nat.mod_eq_of_lt i.isLt] at hm
          exact Fin.ext hm

      have hblk : ∀ j (hj : j < K),
          τ x y ⟨A + 1 + K + j, by omega⟩ = (nm (aOf x) (sOf x) y).val.testBit j := by
        intro j hj
        have c1 : ¬ (A + 1 + K + j < A) := by omega
        have c2 : ¬ (A + 1 + K + j = A) := by omega
        have c3 : ¬ (A + 1 + K + j < A + 1 + K) := by omega
        have c4 : A + 1 + K + j - (A + 1 + K) = j := by omega
        simp only [τ, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, c4]
      have hout : o (τ x y) = nm (aOf x) (sOf x) y := by
        have h : ∃ i' : Fin n, ∀ j (hj : j < K),
            τ x y ⟨A + 1 + K + j, by omega⟩ = i'.val.testBit j :=
          ⟨nm (aOf x) (sOf x) y, hblk⟩
        simp only [o, dite_eq_left h]
        apply Fin.ext
        apply PEqualNP.Outside.L_clb_736_aux.bits_inj (A := K) (by have := h.choose.isLt; omega)
          (by have := (nm (aOf x) (sOf x) y).isLt; omega)
        intro j hj
        rw [← h.choose_spec j hj, hblk j hj]
      rw [hout, hname]
      exact ⟨hix, hiy⟩
