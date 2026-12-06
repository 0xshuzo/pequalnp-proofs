import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30007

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

end PEqualNP.Outside.L_lib_30007

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30007 : (let N : List (List ℕ) := [[1, 3], [2, 9], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 13 → ∀ w ∈ ([[1, 3], [2, 9], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [0, 2], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 504 w = true
  · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 504 7683 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 505 7686 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2041 6150 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1529 6662 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2553 4614 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 248 w = true
    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 248 7943 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 249 7942 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 2] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 7682 w = true
      · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 509 7682 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 4101 w = true
        · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4090 4101 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3818 4373 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3722 4453 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3770 4421 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4545 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3834 4353 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3578 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 3578 4613 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 14 8177 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 30 8161 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 62 8129 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8065 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 190 7937 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 382 7681 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 764 7427 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3836 4355 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3836 4355 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 14 8177 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 30 8161 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 62 8129 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8065 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 252 7937 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 380 7681 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 764 7425 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 522 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 522 7669 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3324 4867 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 762 7425 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3549 4642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3357 4834 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3453 4738 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3325 4866 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2810 5377 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3581 4610 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2812 5377 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 14 8177 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 30 8161 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 62 8129 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8065 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 252 7937 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 380 7681 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 764 7425 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1594 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 1594 6597 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1790 6401 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2333 5858 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2429 5762 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2301 5890 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2557 5634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2300 5891 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4091 4100 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 4] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 461 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 461 7730 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 5] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([2, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 7698 w = true
            · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 493 7698 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 25 8166 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 25 8166 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 301 w = true
              · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 301 7890 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 56 8131 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([2, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7762 w = true
                · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 429 7762 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 89 8102 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 88 8099 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 120 8067 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 173 8018 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1577 6550 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1065 7062 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2089 5014 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 28 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 28 8163 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 4097 w = true
                  · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3834 4357 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 124 8067 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8099 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 236 7939 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 492 7683 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 4097 w = true
                  · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 718 7473 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 732 7457 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 540 7649 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 620 7553 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 748 7425 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 3578 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 3578 4613 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 748 7427 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 748 7425 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 748 7425 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 4097 w = true
                  · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3598 4401 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3802 4389 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4421 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4485 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 10 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 10 5633 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3612 4387 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 58 8129 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4061 4130 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3869 4322 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3965 4226 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3837 4354 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3130 4869 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2106 5889 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 522 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 522 7669 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3100 4899 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 762 7425 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3549 4642 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3357 4834 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3453 4738 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3325 4866 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2618 5569 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3581 4610 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 1546 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 1546 6645 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1774 6401 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1790 6401 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2525 5666 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2333 5858 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2429 5762 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2301 5890 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2557 5634 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2076 6051 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 365 7826 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 237 7954 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1545 6534 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1033 7046 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2057 4998 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 28 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 28 8163 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 4097 w = true
              · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3834 4357 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 124 8067 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8099 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 252 7939 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 380 7811 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 4097 w = true
              · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 526 7665 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 540 7649 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 574 7617 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7553 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 764 7425 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 3578 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 3578 4613 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 764 7427 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 764 7425 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 764 7425 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 4097 w = true
              · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3598 4593 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3614 4577 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4421 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4485 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 10 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 10 5633 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3708 4355 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 58 8129 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4061 4130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3869 4322 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3965 4226 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3837 4354 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3130 4869 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3130 4869 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 522 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 522 7669 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3196 4867 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 762 7425 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3549 4642 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3357 4834 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3453 4738 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3325 4866 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2618 5377 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3581 4610 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1594 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 1594 6597 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1790 6401 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2333 5858 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2429 5762 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2301 5890 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2557 5634 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2300 5891 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3599 4592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3615 4576 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3647 4544 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3711 4480 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3839 4352 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 15 8176 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 527 7664 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1551 6640 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 477 7714 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 285 7906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 381 7810 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 253 7938 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1785 6406 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1273 6918 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2297 4870 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 2] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 7682 w = true
      · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 509 7682 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 4101 w = true
        · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4090 4101 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3818 4373 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3722 4453 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3770 4421 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4545 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3834 4353 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3578 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 3578 4613 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 14 8177 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 30 8161 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 62 8129 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8065 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 190 7937 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 382 7809 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7427 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3708 4355 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3708 4355 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 14 8177 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 30 8161 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 62 8129 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8065 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 190 7937 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 380 7809 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7425 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 522 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 522 7669 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3196 4867 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 762 7425 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3549 4642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3357 4834 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3453 4738 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3197 4994 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2810 5377 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3581 4610 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2684 5377 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 14 8177 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 30 8161 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 62 8129 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8065 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 190 7937 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 380 7809 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7425 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1594 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 1594 6597 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1790 6401 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2333 5858 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2429 5762 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2173 6018 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2557 5634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2172 5891 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4091 4100 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 4] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 461 w = true
          · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 461 7730 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 5] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([2, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 7698 w = true
            · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 493 7698 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 25 8166 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 25 8166 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 301 w = true
              · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 301 7890 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 56 8131 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([2, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7762 w = true
                · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 429 7762 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 89 8102 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 88 8099 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 120 8067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 28 w = true
                  · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 28 8163 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 4097 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4026 4165 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 124 8067 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8099 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 492 7683 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 364 7811 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 4097 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4293 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 686 7505 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 796 7393 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 540 7489 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 876 7297 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 620 7553 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 3578 w = true
                      · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 3578 4613 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 940 7171 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 940 7169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 940 7169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 4097 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4293 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3598 4305 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3930 4261 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4293 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4293 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4549 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 10 w = true
                      · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 10 5633 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3612 4291 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 58 8129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4061 4130 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 234 7957 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3965 4226 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3709 4482 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3130 4805 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2234 5953 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 522 w = true
                      · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 522 7669 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3100 4803 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 954 7237 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3549 4642 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1002 7189 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3453 4738 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3197 4994 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2618 5441 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3581 4610 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 1546 w = true
                      · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 1546 6645 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1966 6145 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1982 6145 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2525 5666 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2030 6145 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2429 5762 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2173 6018 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2557 5634 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2332 5827 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1577 6422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1065 6934 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2089 4886 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 28 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 28 8163 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 4097 w = true
                  · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3834 4357 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 124 8067 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8099 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 492 7683 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 364 7811 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 4097 w = true
                  · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 718 7473 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 988 7201 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 540 7649 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 620 7553 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 620 7425 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 3578 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 3578 4613 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1004 7171 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1004 7169 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1004 7169 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 4097 w = true
                  · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3598 4401 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3802 4389 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4421 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4485 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 10 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 10 5633 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3612 4387 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 58 8129 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4061 4130 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3869 4322 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3965 4226 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3709 4482 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3130 4869 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2106 5633 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 522 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 522 7669 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3100 4899 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 762 7425 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3549 4642 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3357 4834 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3453 4738 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3197 4994 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2618 5569 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3581 4610 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 1546 w = true
                    · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 1546 6645 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1774 6401 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1790 6401 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2525 5666 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2333 5858 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2429 5762 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2173 6018 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2557 5634 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2076 6019 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 365 7826 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 109 8082 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1545 6534 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1033 7046 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2057 4998 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 12] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 28 w = true
            · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 28 8163 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 4097 w = true
              · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3834 4357 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 14 8177 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 124 8067 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 92 8099 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 508 7683 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 380 7811 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 4097 w = true
              · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 526 7665 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 540 7649 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 574 7617 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7553 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7425 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 3578 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 3578 4613 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7427 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7425 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 636 7425 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 4097 w = true
              · exact PEqualNP.Outside.L_lib_30007.FB hN hE hwM hwlt 4094 4097 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3598 4593 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3614 4577 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4421 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4485 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3642 4357 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 10 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 10 5633 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3708 4355 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 58 8129 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4061 4130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3869 4322 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3965 4226 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3709 4482 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3130 4869 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3130 4869 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 4093 4098 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([2, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 522 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 522 7669 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3196 4867 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 762 7425 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3549 4642 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3357 4834 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3453 4738 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3197 4994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2618 5377 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3581 4610 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30007.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30007.ex ([0, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1594 w = true
                · exact PEqualNP.Outside.L_lib_30007.FA hN hE hwM hwlt 1594 6597 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1790 6401 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2333 5858 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2429 5762 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2173 6018 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2557 5634 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 2172 6019 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3855 4336 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3871 4320 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3903 4288 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3967 4224 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 3839 4352 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 271 7920 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 783 7408 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 1807 6384 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 477 7714 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 285 7906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 381 7810 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30007.F hN (PEqualNP.Outside.L_lib_30007.C hwM hE) 125 8066 (by decide +kernel)
