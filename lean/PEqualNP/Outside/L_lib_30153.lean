import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30153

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

end PEqualNP.Outside.L_lib_30153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30153 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 15 → ∀ w ∈ ([[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([1, 2] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10921 21846 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 21842 w = true
    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 10925 21842 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 1] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 21840 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 10927 21840 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3 32764 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3 32764 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3 32764 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3 32764 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3 32764 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3 32764 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3 32764 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 1] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 21840 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 10927 21840 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 21852 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 21852 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 69 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 69 27312 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 71 32696 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13731 88 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32687 80 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15 32752 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 48 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32719 48 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 10928 w = true
                  · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21829 10928 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10930 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21835 10932 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10936 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21807 10960 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 45 13648 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 45 11600 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 45 15056 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 50 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11595 20532 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 56 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10951 21816 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 197 w = true
                  · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 197 27184 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 178 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 184 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32559 208 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 176 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11085 21682 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10439 22328 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11591 20664 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8391 24376 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 16568 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10951 21816 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 837 w = true
                  · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 837 26672 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 690 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 696 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11597 21170 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8903 23864 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 17080 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11591 20536 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 3397 w = true
                  · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3397 24624 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2738 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2744 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13645 19122 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11591 20536 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 26 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13995 20 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 24 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 101 32666 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10891 21876 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11149 21618 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10763 21940 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11917 20594 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10251 22452 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16013 16498 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8203 24500 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 30349 114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10821 21936 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 325 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 325 27312 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21573 434 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21573 440 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21573 432 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21573 432 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10567 22200 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11845 20922 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8519 24248 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11845 20922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10309 22192 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1351 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1351 31416 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14407 17848 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20549 1712 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20549 1712 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20549 1712 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9543 23224 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14405 17850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8261 23216 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5447 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5447 27320 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24647 5560 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16453 6832 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16453 6832 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16453 6832 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16453 6832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10887 21880 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 80 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32687 80 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15 32752 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 75 32692 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10891 21876 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 208 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21765 208 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 10960 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21765 10960 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21773 10930 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21771 10932 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21773 10930 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 11088 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 173 12112 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 173 14160 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11019 21748 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11021 21682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 773 w = true
                · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 773 31962 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 775 31992 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 781 31986 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 17082 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11533 21170 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8965 23770 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 17114 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 20698 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 2821 w = true
                · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 2821 29914 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3335 28920 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3341 28914 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3333 28890 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13581 19122 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 20698 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10827 21940 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 263 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 263 32504 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13987 344 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11917 20850 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11789 20978 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10567 22200 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11917 20850 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8519 24248 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13325 16818 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10315 22452 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1351 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1351 31416 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15011 1368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14347 18096 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14349 18162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14349 18162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9543 23224 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14349 18098 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8267 24500 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5447 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5447 27320 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27299 5464 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24587 5872 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24587 5840 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24587 6864 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24587 7504 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11173 21594 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13731 92 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11173 21594 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11141 21626 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 263 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 263 32504 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13987 344 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 421 32346 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 391 32376 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10503 22264 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1287 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1287 31480 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14727 18040 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31151 1616 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1445 31322 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31151 1616 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1415 31352 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31151 1616 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9479 23288 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14757 18010 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8455 24312 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5383 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5383 27384 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24967 6776 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16645 6736 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5541 27226 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16645 6736 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5511 27256 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16645 6736 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16645 6736 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11173 21594 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 933 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 933 31834 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 775 31864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 17082 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9125 23642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13575 17080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11173 21594 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2981 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 2981 29786 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2823 29816 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13575 19128 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4005 28762 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11173 21594 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10759 22008 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 336 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32431 336 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15 32752 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 331 32436 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10891 21876 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 267 32500 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 848 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 848 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 11088 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21517 10930 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21515 10932 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21517 10930 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21517 10930 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21165 11600 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 685 15696 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21338 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11275 21172 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21338 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11277 21170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21338 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 3408 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29530 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3087 29552 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29530 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3085 29554 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13325 19122 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13581 19122 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 17242 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1031 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1031 31736 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15011 1368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14989 17778 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14861 17906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14349 18290 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9221 23226 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14989 17778 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8461 24242 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5456 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5125 27322 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5127 27512 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5125 27482 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5468 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24587 6832 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24587 5552 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24589 6992 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24589 7504 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11941 20826 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13987 348 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11941 20826 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11909 20858 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 20954 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1031 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1031 31736 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15011 1368 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1701 31066 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1671 31096 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1543 31224 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9223 23544 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5127 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5127 27640 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5464 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26287 6480 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5797 26970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26287 6480 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5767 27000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26287 6480 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5639 27128 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26287 6480 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11941 20826 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3749 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3749 29018 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3079 29176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 19130 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11941 20826 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1360 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31407 1360 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1359 27312 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1355 31412 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10891 21876 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1291 31476 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1035 31732 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 3408 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 20485 3408 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 13648 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11610 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 13652 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 13656 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20493 11634 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20493 11728 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20493 12112 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19802 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12299 19124 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19802 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12301 19122 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19802 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5456 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4101 27994 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4103 28024 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4101 27994 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5468 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27275 5488 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27147 5552 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26635 5808 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24589 6834 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15013 17754 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15011 1372 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15013 17754 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14981 17786 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 17882 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 18266 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5456 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4103 28664 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4103 28664 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4103 28664 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5468 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6821 25946 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6791 25976 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6663 25976 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6151 26616 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15013 17754 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5456 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5455 27312 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5451 27316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10891 21876 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5387 27380 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5131 27636 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4107 28660 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16389 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16395 13684 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 10930 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 11634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27301 5466 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10923 5460 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5464 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27269 5498 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 5818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 6842 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 7514 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 35 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 35 32732 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 56 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 48 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10949 21810 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10787 21980 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10275 22492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8227 24540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 35 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 35 32732 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 56 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 48 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 208 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32559 208 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 10960 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21765 10960 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21795 10972 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 11088 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 173 12112 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 173 14160 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11043 21724 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21682 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 773 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 773 26832 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 775 31992 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 813 31952 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 813 31952 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8965 23730 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13575 17080 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21682 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 3333 w = true
              · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3333 24784 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3335 28920 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2861 29904 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2861 29904 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19122 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21682 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10787 21980 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11141 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10275 22492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11141 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8227 24540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11141 21562 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10759 22008 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 35 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 35 32732 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 56 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 48 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 291 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 291 32476 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 303 32464 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 299 32468 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11781 20922 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10531 22236 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11781 20952 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8483 24284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 16856 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10787 21980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 848 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 848 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 11088 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 11130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21539 11100 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 11130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 11130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21165 11600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 685 15696 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11299 21212 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 3408 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29562 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3399 29368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29562 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3117 29392 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3109 29530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13349 19290 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10275 22492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11909 20538 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8227 24540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11909 20538 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1360 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31407 1360 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 35 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 35 32732 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1327 27344 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 56 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 48 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1315 31452 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10797 21968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1059 31452 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10797 21968 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 3408 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 20485 3408 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 13648 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20515 11100 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19834 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12323 19164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19834 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19834 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19322 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19834 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8237 24016 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13957 16442 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15013 17754 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15011 1372 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15013 17754 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14981 17786 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 18106 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 18298 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5456 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4103 28664 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4103 28664 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4103 28664 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5468 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6821 25946 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6789 25978 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6661 25978 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6151 26616 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15013 17754 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5456 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5455 27312 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5451 27316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5387 27380 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5131 27636 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4107 28660 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16389 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16395 13684 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 10930 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 11634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27301 5466 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10923 5460 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5464 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27269 5498 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 5818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 6842 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 7514 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 35 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 35 32732 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 56 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 48 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10949 21810 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 197 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 197 27184 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 184 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21682 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10403 22364 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8355 24412 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10275 22492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8227 24540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 163 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 163 32604 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10403 22364 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8355 24412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10757 22010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 163 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 163 32604 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 208 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 848 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 11088 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 17059 13660 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21165 11600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 685 15696 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11429 21338 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11435 21332 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11429 21338 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11397 21370 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21170 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 3408 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29362 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3079 29688 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29362 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3245 29520 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3245 29520 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3205 29554 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19122 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21170 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10403 22364 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11781 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8355 24412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11781 20666 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 163 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 163 32604 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 208 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1199 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1199 27472 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14341 18264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9379 23388 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14341 18264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10403 22364 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3408 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 20485 3408 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20643 11100 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12453 19802 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12459 19284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12453 19802 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12421 19834 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19130 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12461 19280 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19152 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8355 24412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14853 16570 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5456 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5455 27312 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5451 27316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5387 27380 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5131 27636 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4107 28660 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16389 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16395 13684 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 10930 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 11634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27301 5466 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10923 5460 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5464 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27269 5498 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 5818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 5818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 7514 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 35 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 35 32732 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 56 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 48 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10949 21810 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 197 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 197 27184 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 184 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21682 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10437 22322 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8355 24412 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 837 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 837 26672 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 696 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 21170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9031 23608 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 17082 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8227 24540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 163 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 163 32604 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 773 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 773 26832 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8867 23900 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 17114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8355 24412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 20698 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10757 22010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 675 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 675 32092 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21210 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8867 23900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21210 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10245 22522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 675 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 675 32092 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 848 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3408 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 13652 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 13656 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 10970 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11098 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12965 19802 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12971 19796 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12965 19802 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12933 19834 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19130 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19130 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19122 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8867 23900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14341 17082 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5456 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 27311 5456 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5455 27312 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5451 27316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5387 27380 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5131 27636 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 4107 28660 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10893 21874 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16389 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16395 13684 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 13746 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 10930 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16397 11634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27301 5466 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10923 5460 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10915 5464 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27269 5498 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26629 5818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26629 5818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24581 7514 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 35 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 35 32732 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 56 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 48 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10949 21810 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 197 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 197 27184 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 184 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21682 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10437 22322 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8389 24370 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 837 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 837 26672 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 696 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 688 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 21170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9029 23610 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 17082 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3397 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3397 24624 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2738 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2744 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 2736 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 19122 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 163 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 163 32604 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 773 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 773 26832 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8965 23770 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 17114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3333 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3333 24784 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21722 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10757 22010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 675 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 675 32092 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21210 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3408 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2735 30032 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19122 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21210 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10245 22522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2723 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 2723 30044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2735 30032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19162 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8197 24570 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2735 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 2735 30032 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 3408 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13648 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 19109 13658 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 19115 13652 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 19109 13658 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 19077 13690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 10938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 10938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 11642 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 1] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 21840 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 10927 21840 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 21884 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 21884 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 21884 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 43 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 43 32724 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11715 56 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 301 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 301 27344 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 299 32468 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10949 21818 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 80 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32687 80 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 11 w = true
                  · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15 32752 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 75 32692 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 208 w = true
                    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32559 208 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 10960 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21765 10960 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21803 10964 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21679 11088 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 205 12080 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 205 14128 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 16562 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13611 16596 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 16570 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21690 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11079 21680 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 773 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 773 26832 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 839 31920 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 811 31956 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 811 31956 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11565 21202 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9031 23728 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 17072 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11591 20656 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 3333 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3333 24784 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3399 28848 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3371 28884 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3371 28884 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13613 19154 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 16560 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 208 w = true
                    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32559 208 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 10960 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21765 10960 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21837 10930 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21835 10932 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21837 10930 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21679 11088 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 195 12088 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 195 14136 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13645 16562 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13643 16564 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 16570 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11021 21682 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11083 21684 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 773 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 773 26832 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 843 31924 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 843 31924 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 811 31956 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31919 848 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 720 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11597 21170 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9035 23732 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13643 17076 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11595 20660 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 3333 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3333 24784 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3403 28852 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3403 28852 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3371 28884 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 2768 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13645 19122 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13643 16564 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10827 21940 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11789 20946 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10315 22196 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14861 16850 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10315 22196 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31245 466 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 26 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 20 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 24 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 111 32656 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 421 32346 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14979 124 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 421 32346 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 389 32378 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 389 32378 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 389 32378 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 389 32378 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 389 32378 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 389 32378 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 389 32378 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10759 21944 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11783 20920 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22200 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14853 16826 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24248 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31237 442 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10541 22224 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1325 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1325 27344 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20781 1746 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20781 1744 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20781 1744 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9515 23252 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14637 18130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8493 23248 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5419 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5419 27348 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5423 27344 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16685 6864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16685 6864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16685 6864 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10795 21972 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11205 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11141 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10759 22008 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 848 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 848 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 11088 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 11130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21547 11092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 11130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 11130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21123 11320 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 643 15416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11563 21204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 3408 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29562 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3399 29368 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3077 29562 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3117 29394 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3109 29530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19290 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21370 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1327 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1327 27344 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14343 18096 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14343 18384 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9259 23508 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14853 17914 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5163 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5163 27604 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 5167 27600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 6832 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26631 5968 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 7504 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10283 22484 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10949 21818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11141 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10759 22008 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12037 20538 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3408 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 20485 3408 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11098 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20523 11092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11098 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11130 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20525 11088 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19322 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13611 19156 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 19128 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 19128 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 19128 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13639 19128 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19322 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5423 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5423 27344 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 5552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 6704 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 7632 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8235 24532 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10949 21818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11141 21562 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10759 22008 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12037 20538 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15621 16442 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13648 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16389 13648 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16427 13780 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21829 10938 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 43 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 43 32724 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13763 48 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 131 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 131 32636 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 163 32604 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11053 21714 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10371 22396 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11053 21714 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8323 24444 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11053 21714 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10797 21970 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 451 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 451 32308 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13355 340 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13987 344 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32431 336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13955 368 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10691 22076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11821 20946 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8643 24124 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11821 20946 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10283 22484 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1475 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1475 31292 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14379 18260 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15011 1368 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14979 1392 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14381 18386 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9667 23100 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14381 17874 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8235 24532 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5571 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5571 27196 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27299 5464 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27267 5488 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24619 5968 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24619 7508 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 43 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 43 32724 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13763 48 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 131 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 131 32636 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 163 32604 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11053 21714 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 813 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 813 26832 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 722 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11565 21202 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8835 23932 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13613 17106 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11565 20690 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8323 24444 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11565 20690 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10797 21970 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 643 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 643 32124 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11309 21458 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9155 23612 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11309 21202 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10285 22482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1475 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1475 31292 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14379 1748 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15011 1368 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14979 1392 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1667 30780 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9667 23100 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14381 18386 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8235 24532 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5571 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5571 27196 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27299 5464 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27267 5488 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6083 26684 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24619 7892 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 43 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 43 32724 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 47 32720 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11203 48 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 131 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 131 32636 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 32596 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 163 32604 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 208 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11053 21714 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 813 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 813 26832 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 722 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11565 21202 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9005 23762 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13613 17106 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11565 20690 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3373 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3373 24784 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 2770 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21805 2768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13613 19154 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11565 20690 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10797 21970 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 643 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 643 32124 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 848 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11309 21458 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3117 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3117 25424 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3011 29756 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2691 30076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21549 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13357 19154 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13357 17362 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10285 22482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3011 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3011 29756 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2735 30032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20525 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20525 3408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12333 20434 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8237 24530 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5571 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5571 27196 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5496 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5488 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6083 26684 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6787 24636 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 1] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 21840 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 10927 21840 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 22012 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 22012 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 22012 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 22012 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 171 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 171 32596 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14083 176 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13827 208 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1197 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1197 27472 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1195 31572 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11077 21690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 21690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10757 21690 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 336 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32431 336 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 80 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32687 80 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 43 w = true
                    · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 43 32724 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1539 52 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 48 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 299 32468 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 11 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15 32752 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 75 32692 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 459 32308 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 267 32468 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        by_cases hwA : Nat.testBit 848 w = true
                        · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
                        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 11088 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21893 10810 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21675 11092 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21893 10810 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21893 10810 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21167 11600 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 781 15536 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11653 21042 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11435 21332 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11653 21050 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11653 21050 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 17082 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11653 21042 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 3408 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3461 29234 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3463 29232 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3461 29234 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3245 29522 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3245 29522 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3461 29234 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13485 19282 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13701 16946 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        by_cases hwA : Nat.testBit 848 w = true
                        · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
                        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 11088 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21901 10802 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21899 10804 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21893 10810 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21901 10802 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21773 10930 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21167 11600 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 771 15544 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11661 21042 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11659 21044 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11653 21050 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11661 21042 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11533 17074 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11661 21042 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 3408 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3469 29234 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3471 29232 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3469 29234 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3469 29234 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3245 29522 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3469 29234 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13709 18994 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13709 16946 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10637 22066 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14349 18258 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8589 23090 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26637 1874 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 11 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 11 32756 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15 32752 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 75 32692 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 459 32308 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 267 32468 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        by_cases hwA : Nat.testBit 848 w = true
                        · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
                        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 11088 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21803 10964 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21167 11600 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 909 15408 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21170 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11563 21204 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21178 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21178 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21178 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21170 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 3408 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3333 29362 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3335 29360 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3333 29362 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3373 29394 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3373 29394 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3205 29554 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13613 19154 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 17074 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        by_cases hwA : Nat.testBit 848 w = true
                        · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
                        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 11088 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21509 11088 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21773 10930 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21771 10932 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21773 10930 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21773 10930 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21167 11600 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 899 15416 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11533 21170 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11531 21172 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21178 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11533 21170 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11533 21170 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11533 21170 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                          by_cases hwA : Nat.testBit 3408 w = true
                          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
                          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3341 29362 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3343 29360 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3341 29362 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3341 29362 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3373 29394 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3213 29554 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 2896 (by decide +kernel)
                          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13581 19122 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13581 17074 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10637 22066 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14349 18258 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8461 23218 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26637 1874 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1925 30778 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1925 30778 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1925 30778 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1925 30778 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 26 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 20 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 24 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 495 32272 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 429 32338 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1957 30810 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1925 30842 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 431 32336 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1701 31066 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 380 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1701 31066 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1669 31098 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1541 31194 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1541 31226 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1541 31226 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1541 31226 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1541 31226 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10245 22202 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14343 18104 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8197 23226 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 26629 1722 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9389 23376 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5293 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5293 27472 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 17581 6994 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 17581 6992 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 17581 6992 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10411 22356 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 20730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12037 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11781 20730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3408 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 20485 3408 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 13648 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20651 11092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21765 10938 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13483 19284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 19962 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19122 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5295 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5295 27472 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 5808 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 6864 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8363 24404 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 20730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11013 20666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11781 20730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10247 22520 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15365 16634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13648 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16389 13648 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20653 11090 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20651 11092 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11002 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11002 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11002 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20653 11090 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20653 11090 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 171 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 171 32596 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14083 176 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13827 208 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 848 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 515 32252 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 643 32124 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11437 21330 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8707 24060 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11437 21330 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10413 22354 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1795 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 1795 30932 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14507 1876 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14851 1496 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14851 1520 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 31407 1360 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14851 1488 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 9987 22708 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14509 18258 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8363 24404 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5891 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5891 26804 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24747 5460 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5496 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5496 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 5584 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24747 6996 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 171 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 171 32596 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 175 32592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12035 176 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12035 208 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 848 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 515 32252 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 32084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 675 32092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 643 32124 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11437 21330 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3245 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3245 25424 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 2898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21677 2896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13485 19282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13485 17234 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10413 22354 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3408 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 20653 3408 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2735 30032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2691 30076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2563 30204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12461 20306 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8365 24402 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5891 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5891 26804 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 5556 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 5560 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 5552 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10755 5584 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7939 24756 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 1] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 21840 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 10927 21840 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10243 22524 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10243 22524 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10243 22524 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10243 22524 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10243 22524 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 683 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 683 32084 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15363 688 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14339 720 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14339 848 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4783 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 4783 27984 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5 w = true
            · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11589 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11525 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10757 21882 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11269 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10245 21178 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1360 w = true
              · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31407 1360 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 336 w = true
                · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32431 336 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 80 w = true
                  · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32687 80 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 3408 w = true
                      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                        by_cases hwA : Nat.testBit 13648 w = true
                        · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
                        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 19459 13172 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
                        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 11600 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12971 19796 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 26 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 20 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20485 24 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2031 30736 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 107 32660 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 429 32338 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7845 24666 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7813 24698 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1967 30800 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 427 32340 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1709 31058 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1707 31060 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7845 24922 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7813 24954 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7685 25050 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1707 31060 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1707 31060 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1711 31056 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 1707 31060 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6821 25946 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 1404 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6821 25946 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6789 25978 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6661 26042 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6149 26458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6149 26618 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 6149 26618 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10245 21178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 24583 6832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8875 23892 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 17082 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 17146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10757 21882 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 17402 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15365 17242 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14341 17402 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8199 24568 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13648 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16389 13648 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 17067 13652 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13754 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 14010 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21509 10938 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 683 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 683 32084 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 687 32080 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15363 688 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14339 720 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 14339 848 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3408 w = true
          · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2051 30716 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21165 3410 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2735 30032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 30036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2723 30044 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2691 30076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2563 30204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12973 19794 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8877 23890 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 7171 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 7171 25428 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5496 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10883 5488 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10243 6096 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 27311 5456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10243 5968 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 1] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 21840 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 10927 21840 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 24572 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 24572 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 24572 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 24572 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 24572 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 24572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 2735 w = true
        · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 2735 30032 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 3440 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 2896 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 2896 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8195 3408 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5 w = true
          · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 5 32762 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 7 32760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10917 21850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13637 19130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10885 21882 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13573 19130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10757 22010 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13317 19130 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10245 22522 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12293 20474 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8197 24570 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13648 w = true
            · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 19115 13652 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13690 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 13754 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 14010 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16389 10938 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10913 21850 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 62 w = true
    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 32705 62 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 10928 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21825 10928 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10932 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10936 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 43 13648 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 43 13648 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 43 11984 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 43 15056 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10945 21818 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 193 w = true
      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 193 32570 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 186 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 180 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 184 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 32559 208 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 176 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11073 21690 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10433 22330 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11073 21690 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8385 24378 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11073 21690 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10945 21818 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 705 w = true
      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 705 32058 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 698 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 692 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 696 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 688 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 688 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 833 31802 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11585 21178 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8897 23866 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11585 21178 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10945 21818 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 3393 w = true
      · exact PEqualNP.Outside.L_lib_30153.FA hN hE hwM hwlt 3393 24634 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 2746 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 2740 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 2744 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 2736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 2736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 2736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 2736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13633 19130 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10945 21818 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10881 21882 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 208 w = true
    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21761 208 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 10960 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21761 10960 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10942 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21675 11088 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20651 12112 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 171 14160 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11009 21754 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13633 16574 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11009 21754 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11009 21754 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11009 21754 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 848 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 31919 848 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 769 31994 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11521 21178 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11521 21182 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13569 17118 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 15617 17146 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21761 720 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11521 21178 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8961 23802 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11521 21178 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11009 21754 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2768 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21761 2768 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2817 29946 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13569 19130 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13569 19134 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13569 19166 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13569 19130 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2817 29946 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3329 28922 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13569 19130 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11009 21754 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10753 22010 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([10, 11] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 848 w = true
    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21505 848 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 11088 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 21505 11088 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10942 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21825 10938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 11600 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 683 15696 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11265 21498 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13633 17086 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11265 21498 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11265 21498 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11265 21498 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11265 21498 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 3408 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 29359 3408 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 3073 29690 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13313 19130 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13313 19134 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13313 19294 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13313 19322 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13313 19450 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 21505 2896 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13313 19130 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 11265 21498 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 10241 22522 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([12, 13] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([12, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 3408 w = true
    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 20481 3408 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 13648 w = true
      · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 19119 13648 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20481 11642 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 2731 13652 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20481 11642 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20481 11642 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20481 11728 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20481 11962 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 20481 11600 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12289 20474 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 13633 19134 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12289 20474 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12289 20474 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12289 20474 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12289 20474 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 12289 20474 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 8193 24570 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30153.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30153.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 13648 w = true
    · exact PEqualNP.Outside.L_lib_30153.FB hN hE hwM hwlt 16385 13648 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16385 16378 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16385 16382 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16385 16378 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16385 16378 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16385 16378 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16385 16378 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30153.F hN (PEqualNP.Outside.L_lib_30153.C hwM hE) 16385 16378 (by decide +kernel)
