import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30202

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem C {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (hw : w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
  intro a b h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact hw
  · exact hE a b h

def okv (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A v : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || u == v || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

theorem stepOk {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {A : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hok : ok n N E A = true) :
    ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
  intro u hu hA
  have h1 := hok
  simp only [ok, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 u hu
  simp only [hA, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h2
  obtain ⟨w, hw, hAw, hm⟩ := h2
  exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩

theorem stepOkv {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {A v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n)
    (hwA : A.testBit w = true) (hok : okv n N E A v = true) :
    ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
  intro u hu hA
  by_cases huv : u = v
  · subst huv; exact ⟨w, hwl, hwA, hw⟩
  have h1 := hok
  simp only [okv, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 u hu
  simp only [hA, Bool.not_true, Bool.false_or, beq_iff_eq, huv, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, false_or] at h2
  obtain ⟨w, hw, hAw, hm⟩ := h2
  exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩

theorem walk (M : List (List ℕ)) (n : ℕ) (A s0 : ℕ)
    (step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [])
    (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  classical
  let f : ℕ → ℕ := fun u => if h : u < n ∧ A.testBit u = true then Classical.choose (step u h.1 h.2) else 0
  have hf : ∀ u, u < n → A.testBit u = true → f u < n ∧ A.testBit (f u) = true ∧ f u ∈ M.getD u [] := by
    intro u hu hA
    have h3 := Classical.choose_spec (step u hu hA)
    simp only [f, dif_pos (And.intro hu hA)]
    exact h3
  have inv : ∀ i, f^[i] s0 < n ∧ A.testBit (f^[i] s0) = true := by
    intro i
    induction i with
    | zero => exact ⟨hs0, hs⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf _ ih.1 ih.2).1, (hf _ ih.1 ih.2).2.1⟩
  refine ⟨fun i => f^[i] s0, rfl, inv, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hf _ (inv i).1 (inv i).2).2.2

theorem G {M : List (List ℕ)} {n : ℕ} {s0 t0 A B : ℕ}
    (sA : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [])
    (sB : ∀ u, u < n → B.testBit u = true → ∃ w, w < n ∧ B.testBit w = true ∧ w ∈ M.getD u [])
    (hall : (dj n A B && A.testBit s0 && B.testBit t0 && decide (s0 < n) && decide (t0 < n)) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M n A s0 sA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M n B t0 sB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  simp only [dj, List.all_eq_true, List.mem_range] at hd
  have h5 := hd (p i) (hpA i).1
  have h6 := (hpA i).2
  have h7 := (hqB j).2
  rw [hij] at h5 h6
  simp [h6, h7] at h5

theorem F {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : (ok n N E A && ok n N E B && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOk hN hE hall.1.1) (stepOk hN hE hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

theorem FA {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n) (A B : ℕ)
    (hwA : A.testBit w = true)
    (hall : (okv n N E A v && ok n N E B && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOkv hN hE hw hwl hwA hall.1.1) (stepOk hN hE hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

theorem FB {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n) (A B : ℕ)
    (hwB : B.testBit w = true)
    (hall : (ok n N E A && okv n N E B v && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOk hN hE hall.1.1) (stepOkv hN hE hw hwl hwB hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

end PEqualNP.Outside.L_lib_30202

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30202 : (let N : List (List ℕ) := [[2, 9], [0, 2], [4, 11], [8, 14], [5, 6], [6, 12], [7, 13], [1, 8], [1, 2], [4, 10], [2, 4], [4, 5], [6, 7], [3, 7], [7, 8]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 15 → ∀ w ∈ ([[2, 9], [0, 2], [4, 11], [8, 14], [5, 6], [6, 12], [7, 13], [1, 8], [1, 2], [4, 10], [2, 4], [4, 5], [6, 7], [3, 7], [7, 8]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([2, 4] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 1539 w = true
  · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1539 31228 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 7] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 32044 w = true
    · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 32044 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 25994 w = true
      · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 6181 25994 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7973 24794 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 27916 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4787 27916 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2053 30122 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26894 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26830 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26830 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29034 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7685 24938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6437 25802 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6437 26250 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 25998 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4657 25998 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5669 26970 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4787 25932 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1541 31146 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4357 27866 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 27916 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 27916 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2053 30122 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4657 27918 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4787 27980 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4657 27790 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29034 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 27948 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4819 27948 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 53 32714 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 32204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 53 32714 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 565 32074 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 721 w = true
      · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 721 32046 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 32554 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 213 32554 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7845 24922 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4789 25930 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([3, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 8277 w = true
          · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 8277 24490 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8787 23980 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 9841 16522 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 12133 16522 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 9809 16522 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 9809 16522 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 11857 16522 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13905 16522 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 8] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 26195 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 26195 6572 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 25173 1418 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16375 16392 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 25201 5514 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 28245 4522 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 29265 1418 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 32014 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 753 32014 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7943 24824 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5683 27084 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5683 27084 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7943 24824 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6967 25800 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 29998 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2769 29998 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 263 32504 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7731 25036 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7731 24972 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1541 30888 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3895 w = true
        · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 3895 28872 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4817 27948 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32076 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 691 32076 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3847 28920 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3847 28920 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5683 27084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3847 28920 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4817 27948 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4817 27948 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 513 w = true
      · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 513 32254 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 515 32236 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 26892 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 26892 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 30010 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2565 30010 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2565 30074 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2565 30138 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2053 30522 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 24844 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 24844 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7729 24846 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5797 w = true
              · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 5797 26970 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3847 28920 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 264 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 32503 264 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 5911 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 5911 26856 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([3, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 10071 w = true
                    · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 10071 22696 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13925 18714 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 11857 20910 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13925 18714 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 8] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 30309 w = true
                      · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 30309 2458 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 485 32282 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16375 16392 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 485 32282 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 485 32282 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 659 32108 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3603 29100 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 1879 w = true
                    · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1879 30888 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13971 18796 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 101 32666 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3667 29100 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5735 26776 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13971 18796 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 22163 8556 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3719 29032 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3591 29112 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2055 30632 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2759 30008 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5799 26968 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7859 24908 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7729 24782 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 517 32170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1029 31146 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 27948 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 27948 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 30028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26894 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5811 26956 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26766 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 30010 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2565 30010 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2565 30058 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2565 30122 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6197 26378 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4149 28426 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 723 27916 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 26924 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 26924 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 32204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1715 31052 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 26892 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 26892 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 30010 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2053 30010 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2053 30074 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2053 30138 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2053 30522 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 24844 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 24844 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7729 24846 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5797 w = true
              · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 5797 26970 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3847 28920 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 264 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 32503 264 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 5911 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 5911 26856 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([3, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 10071 w = true
                    · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 10071 22696 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13925 18714 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 11857 20910 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13925 18714 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 8] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 30309 w = true
                      · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 30309 2458 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 485 32282 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16375 16392 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 485 32282 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 485 32282 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 659 32108 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3603 29100 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 1879 w = true
                    · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1879 30888 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13971 18796 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 101 32666 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3667 29100 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5735 26776 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 13971 18796 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 22163 8556 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3719 29032 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3591 29096 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3271 29496 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2055 30120 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5799 26968 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3783 28984 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7859 24908 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7731 24972 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1541 31146 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1029 31658 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 27948 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 27948 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 30028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 30092 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26894 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5811 26956 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26766 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 28986 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3589 28986 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29002 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29066 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7477 25226 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6453 25738 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4149 28426 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 723 27916 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 26924 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 26924 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 32204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1715 31052 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4771 26972 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 707 32060 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 643 32108 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 24776 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 7991 24776 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 8] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16392 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 16375 16392 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 24842 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2277 24842 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7845 24922 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 27790 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4657 27790 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2245 30010 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2245 30010 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2821 29866 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2821 29866 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6277 25978 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6309 25930 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6705 26058 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2277 26378 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2277 25866 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 25868 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 25868 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6705 25742 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4261 26970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 197 32570 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 133 32618 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 773 31914 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4229 28010 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 29978 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2277 29978 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 21 32746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 21 32746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 149 32618 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 533 32170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2705 30058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 897 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 897 31854 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2279 25864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6309 24920 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5025 25694 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 961 31806 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 727 25864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7073 24670 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4993 26734 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2279 25864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2279 25864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 899 31852 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8103 24664 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 899 31848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8119 24648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 14839 17928 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 15351 17416 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 899 31848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 899 31848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8183 24584 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31980 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31992 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31976 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6455 26312 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6967 25800 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31976 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31976 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6819 25948 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4739 25948 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8899 23868 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 17091 7484 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 264 w = true
      · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 32503 264 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([2, 9] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3 32764 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 26892 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 26892 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 30058 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2053 30058 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28858 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29098 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3077 29498 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 25998 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4657 25998 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5669 26970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5811 24908 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1541 31146 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5637 26986 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26894 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5811 26956 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5937 26766 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 29034 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3589 29034 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28858 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29162 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 213 w = true
              · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 213 32554 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7943 24824 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([3, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 14711 w = true
                · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 14711 18056 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 9809 22702 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 9809 22702 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 8] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 26195 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 26195 6572 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 24661 8106 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16375 16392 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 469 32298 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 12791 19976 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 10743 22024 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6967 25800 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2277 30474 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3847 28920 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7991 24776 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6709 25866 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 25998 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4657 25998 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5669 26970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5811 24908 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1541 31082 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5637 26986 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 723 27916 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 26924 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 26924 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 817 31950 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 563 32204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 817 31950 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 817 31950 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1715 31052 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 211 32556 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4259 26460 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 195 32572 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 131 32636 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 257 22702 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 31532 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1235 31532 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 769 31982 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 515 32236 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 25884 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2787 25884 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 785 31982 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 531 32236 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 659 32108 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 785 31982 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 739 26908 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4755 26988 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 643 32108 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6307 25948 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4227 27996 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8403 24364 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 24787 7980 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24920 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6311 26440 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5683 24968 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5795 26972 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 26908 w = true
    · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5827 26908 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 529 31982 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 531 32236 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 659 32108 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 529 31982 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1553 30894 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5779 26988 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1667 31084 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 8] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 16392 w = true
    · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 16375 16392 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([8, 14] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([8, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16520 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1795 16520 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 7] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32044 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 32044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1793 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 22702 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 24968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 25048 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5921 24798 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 24968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7969 16606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5889 18670 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 24968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 24968 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 721 32046 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 25866 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2277 25866 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7333 24922 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3781 28986 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29034 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7813 24938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7333 24906 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7729 24714 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2277 26378 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 24844 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 24844 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6705 24718 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4261 26970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 197 32570 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 133 32618 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1541 31146 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1797 30890 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4261 26970 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 28954 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3813 28954 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 21 32746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 21 32746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 149 32618 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 533 32170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1553 30890 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3601 28842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32554 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 213 32554 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6309 24922 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7861 24906 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7973 24794 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30892 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30904 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30952 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 7] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32044 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 32044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7463 25304 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 721 32046 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([2, 9] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3 32764 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 25288 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 7479 25288 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 513 31982 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 515 32172 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26766 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26830 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 29034 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3717 29034 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28858 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4149 28490 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2821 29882 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4149 28618 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 26924 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5843 26924 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 689 32078 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1713 31054 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4769 26974 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26766 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3077 29368 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4659 27084 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 28986 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3781 28986 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29050 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29114 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6197 25354 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2821 29882 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4149 28618 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 26924 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5843 26924 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 689 32078 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1713 31054 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6819 24924 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4739 26988 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4787 26956 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3333 29368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4147 28300 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3079 29368 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26924 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4819 26924 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 49 32718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 51 32716 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 49 32718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 179 32588 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 32142 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1073 31118 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4259 25436 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 195 32572 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 131 32636 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 259 32504 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1283 31416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6307 25436 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4227 25436 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8387 22844 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16385 6572 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1793 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 22702 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6311 26456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4657 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 25048 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7969 16606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5889 18670 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 7] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32044 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 32044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6439 26328 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6439 26328 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 513 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 513 17624 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31980 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2823 29944 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27852 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2823 29944 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2823 29944 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27788 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 2855 w = true
                · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 2855 29912 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 723 26924 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1715 31052 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 723 26924 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 723 26924 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2311 30456 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27852 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2311 30456 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 28986 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3781 28986 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28906 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3301 25354 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4657 25866 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5173 27402 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27788 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26924 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5843 26924 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2343 30424 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2343 30424 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1715 31052 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4771 26972 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 707 32060 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 643 32108 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31980 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6819 24924 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6819 25948 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8899 22844 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16897 6572 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1793 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 22702 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6311 25944 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7733 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5683 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7969 16606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5889 18670 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1793 w = true
        · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 30974 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24840 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24920 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6049 8286 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24904 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1921 8286 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8097 8286 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6017 10350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24840 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 18177 6318 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 10348 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 24487 8280 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 14444 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 24503 8264 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 136 w = true
        · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1795 136 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 7] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32044 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 32044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1793 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 30974 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 24968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 25048 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5921 222 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 24968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7969 222 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5889 26846 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 24968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 18177 6318 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 721 32046 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 25866 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2277 25866 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7333 24922 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3781 28986 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29034 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7813 24938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7333 24906 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7729 24714 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2277 26378 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 24844 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 1747 24844 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5 32762 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6705 24718 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4261 26970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 197 32570 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 133 32618 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1541 31146 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1797 30890 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4261 26970 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 28954 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3813 28954 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 21 32746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 21 32746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 149 32618 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 533 32170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1553 30890 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3601 28842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32554 w = true
            · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 213 32554 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7717 24794 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7733 24778 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7973 24794 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30892 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30904 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 232 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 200 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 7] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32044 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 32044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7463 25304 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 721 32046 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([2, 9] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3 32764 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 25224 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4151 25224 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 513 31998 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 515 32172 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26766 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5681 26830 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 29034 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 2693 29034 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28858 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4149 28490 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2565 30122 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4149 28618 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 26924 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5843 26924 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 689 32078 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1713 31054 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4769 26974 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 705 32062 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26766 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3077 29368 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4659 27084 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 28986 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3781 28986 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29050 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3589 29114 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6197 25354 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2821 29882 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5173 27594 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 26924 w = true
                  · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5843 26924 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 689 32078 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 31950 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1713 31054 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6819 24924 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4739 26988 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3335 29368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4787 26956 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3333 29368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4147 28300 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3079 29368 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26924 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 4819 26924 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 49 32718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 51 32716 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 49 32718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 179 32588 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 561 32142 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1073 31118 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4259 25436 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 195 32572 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 131 32636 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 259 32504 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1283 31416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6307 25436 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6307 25436 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8387 22844 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16387 728 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1793 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 30974 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6311 25432 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5921 222 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4657 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7719 25048 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7969 222 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 18177 6318 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 7] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32044 w = true
          · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 723 32044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6439 25816 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1745 31022 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 513 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 513 32254 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31992 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2823 29880 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27852 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2823 29880 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2823 29880 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27788 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26924 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5843 26924 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1715 31052 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 26766 w = true
              · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5681 26766 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2053 29880 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27852 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 2311 29880 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([0, 2] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 28986 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 3781 28986 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28906 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3845 28842 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 3301 25354 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4657 25866 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5173 27402 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4915 27788 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 26924 w = true
                · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 5843 26924 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 691 32076 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 819 31948 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1715 31052 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 4771 26972 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 707 32060 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 643 32108 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 771 31992 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6819 24924 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6819 25948 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8899 22844 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 16897 1240 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1793 w = true
            · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 30974 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6311 26456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5921 222 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7733 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5683 25032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7969 222 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 215 32552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 18177 6318 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 30888 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7335 8792 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 22951 9816 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 10348 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1795 14444 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 24567 8200 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1793 w = true
      · exact PEqualNP.Outside.L_lib_30202.FA hN hE hwM hwlt 1793 30894 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24840 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24920 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6049 24670 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24904 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1921 30830 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8097 24670 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6017 26734 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24840 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7847 24840 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1923 30828 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8103 24664 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1923 30824 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8119 24648 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7591 25176 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 6567 26200 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1923 30824 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1923 30824 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 8183 24584 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 7843 24924 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 5763 26972 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30202.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30202.ex ([7, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 18780 w = true
    · exact PEqualNP.Outside.L_lib_30202.FB hN hE hwM hwlt 13987 18780 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 593 31918 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 595 32172 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 9859 18796 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 593 31918 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 1617 30894 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 9859 22876 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30202.F hN (PEqualNP.Outside.L_lib_30202.C hwM hE) 22179 10588 (by decide +kernel)
