import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30234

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

end PEqualNP.Outside.L_lib_30234

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30234 : (let N : List (List ℕ) := [[1, 5], [2, 8], [3, 6], [4, 9], [10, 11], [1, 7], [3, 4], [1, 2], [2, 6], [4, 10], [0, 12], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 13 → ∀ w ∈ ([[1, 5], [2, 8], [3, 6], [4, 9], [10, 11], [1, 7], [3, 4], [1, 2], [2, 6], [4, 10], [0, 12], [0, 10], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 2] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 2289 w = true
  · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2289 5902 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([0, 10] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2128 w = true
    · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2128 6063 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2386 5805 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2132 5801 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([3, 6] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5126 w = true
      · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 3065 5126 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2136 6055 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([4, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 584 w = true
        · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 584 7607 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 745 7446 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 842 7349 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([2, 6] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5378 w = true
          · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 2813 5378 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 588 7603 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2293 5898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2797 5394 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 588 7603 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 588 7603 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2301 5890 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 749 7442 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 744 7447 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 712 7479 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 840 7351 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2632 5301 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 4938 1205 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2136 6055 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2136 6055 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2136 6055 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2136 6055 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([10, 11] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 80 8111 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 249 7942 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 338 7853 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 84 7849 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 88 8103 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 248 7943 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 216 7975 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 336 7174 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 592 7591 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 4442 3749 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 5] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2129 w = true
      · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2129 6062 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2385 5646 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5673 w = true
      · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 2260 5673 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2514 5677 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2417 5774 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2384 5646 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([3, 6] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5126 w = true
      · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 3065 5126 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2648 5285 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([4, 9] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1039 w = true
        · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 2640 1039 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 232 7959 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 72 8119 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 200 7991 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 328 7863 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2281 5910 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2640 5390 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2648 5285 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2648 5285 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2297 5894 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2297 5894 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([10, 11] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 80 8111 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 249 7942 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 338 7853 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 84 7849 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 88 8103 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 248 7943 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 216 7975 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 336 7855 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 592 7591 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 4434 1705 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 6482 1705 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2545 5646 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([0, 10] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2128 w = true
    · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2128 6063 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2386 5805 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2132 5801 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2136 5793 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 5] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2129 w = true
      · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2129 6062 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2166 5769 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2385 5646 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5677 w = true
      · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 2514 5677 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2417 5646 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2384 5646 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([4, 9] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1039 w = true
      · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 2640 1039 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2896 5294 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 334 7857 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2896 5263 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 334 7857 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([10, 11] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([10, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 80 8111 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 753 7182 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 338 7853 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 84 7849 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 88 7841 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 1008 7182 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 976 7183 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 336 7855 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 592 7599 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 4446 1697 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2896 5293 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 6482 1709 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([0, 10] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2128 w = true
    · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2128 6063 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2386 5805 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2390 5801 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2142 5793 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 5] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2129 w = true
      · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2129 6062 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2166 5769 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2385 5806 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5677 w = true
      · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 2514 5677 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2417 5774 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2384 5646 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2908 5281 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 6482 1709 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([0, 10] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2128 w = true
    · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2128 6063 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2386 5805 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2390 5801 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2136 5793 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 5] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2129 w = true
      · exact PEqualNP.Outside.L_lib_30234.FA hN hE hwM hwlt 2129 6062 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2166 5769 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2385 5646 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2418 5773 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2292 5641 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30234.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30234.ex ([1, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5677 w = true
      · exact PEqualNP.Outside.L_lib_30234.FB hN hE hwM hwlt 2514 5677 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2417 5774 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2161 6030 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2384 5646 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 2908 5281 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30234.F hN (PEqualNP.Outside.L_lib_30234.C hwM hE) 6482 1709 (by decide +kernel)
