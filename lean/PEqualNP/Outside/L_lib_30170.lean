import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30170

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

end PEqualNP.Outside.L_lib_30170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30170 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 16 → ∀ w ∈ ([[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 48210 w = true
  · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 17325 48210 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 1] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 47184 w = true
    · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18351 47184 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63572 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63576 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63600 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 897 w = true
      · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 897 64638 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 48214 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46032 19499 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 47190 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33728 31795 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1921 63574 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 389 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 389 65146 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 65401 w = true
          · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 134 65401 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 16812 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 16812 48723 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18346 47189 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33734 18480 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18346 47189 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18346 47189 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 903 19512 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33734 23592 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33734 27688 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51114 14421 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46036 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17317 48218 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33732 19507 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 900 64595 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 64121 w = true
          · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 1412 64121 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 47186 w = true
            · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63579 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 130 65405 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64597 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64597 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1158 64337 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 47186 w = true
            · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63578 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 130 65405 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64593 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 642 64593 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46020 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41412 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17317 48218 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33668 19499 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46016 19507 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46032 19499 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 47190 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46032 19499 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1155 63828 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1155 64084 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 47186 w = true
      · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17323 48212 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17315 48216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64600 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 642 64600 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17315 48216 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63568 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 1] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 47184 w = true
    · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18351 47184 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18347 47188 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18339 47192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 47186 w = true
      · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 139 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 139 65396 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 397 65138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 388 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 65147 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 902 64624 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29109 36426 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29093 36426 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14352 w = true
            · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 51183 14352 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 49636 14875 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 47642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18339 14364 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 47642 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 65332 w = true
              · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 203 65332 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 461 65074 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 453 65082 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 14417 w = true
                · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 51118 14417 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17570 35405 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 30642 34889 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 32970 19505 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17570 35661 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17570 35405 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16554 48725 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33230 19505 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17570 35405 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18083 14620 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 47642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 48666 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33252 32283 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 48666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 900 64563 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1412 64059 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29093 36426 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 25013 36426 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16773 36426 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 460 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 460 65075 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 49541 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34183 30832 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 972 64563 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 49575 3144 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33158 19528 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 397 65138 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 651 64624 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1931 63600 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18339 2060 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12427 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 12427 52852 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12684 52275 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13195 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13195 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 14219 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29069 34928 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13260 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 13260 52275 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 61837 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45962 2160 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17323 15444 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46986 18548 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 8331 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 8331 57204 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8588 56371 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9099 55408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9099 55408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13708 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 24973 34928 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 9164 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 9164 56371 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 57741 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41866 2160 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17323 15444 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41357 19570 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16781 48242 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 388 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 65147 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 391 64624 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12757 36362 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12773 36362 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 36362 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64626 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1413 63578 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12741 34826 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8645 34826 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17893 34826 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 49572 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 49572 14427 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33165 31794 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34182 30776 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34190 30768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51108 14427 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 50596 14427 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34190 30768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34190 30768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34190 30768 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 396 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 396 2163 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 397 65138 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 399 64624 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 388 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 65147 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 902 64624 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 20917 44618 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16821 48714 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14352 w = true
            · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 51183 14352 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 49636 15387 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 48154 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17379 15388 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 48154 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 65074 w = true
              · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 461 65074 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1995 63540 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 453 65082 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 14417 w = true
                · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 51118 14417 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 28850 36429 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 28850 36429 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45526 19497 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 28850 36685 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 28850 36429 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 28850 36429 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45526 19497 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 28850 36429 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1739 63796 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16611 16156 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 48666 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 48154 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33252 31771 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 453 48154 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 900 64563 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1412 64051 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29093 36426 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 25013 36426 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16773 36426 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 460 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 460 65075 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 49541 15474 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33158 31856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 972 64563 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1484 64051 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33157 20042 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 909 64626 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1931 63600 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 227 2056 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 13451 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 13451 51828 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12687 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 14219 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 14219 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29069 34930 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13260 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 13260 51251 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 18546 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 18546 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13772 51251 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46986 18544 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 8589 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 8589 56946 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 10123 55408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 10123 55408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 10123 55408 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 24973 34930 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 9164 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 9164 55347 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 57741 2162 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41358 22640 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9676 55347 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51119 14416 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41357 18546 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16781 48242 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 388 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 65147 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 391 64624 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12757 35850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12773 35850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16869 36362 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64626 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1415 63600 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12741 35850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12757 35850 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16885 35850 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 49572 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 49572 15451 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33157 18474 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33157 18472 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33158 30768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 50084 15451 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45525 19496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33157 18472 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33158 30768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33221 26666 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 899 64624 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 643 64624 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17283 47216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 897 w = true
      · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 897 64638 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 47190 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46032 19499 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 47190 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33728 30775 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18345 47190 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 389 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 389 65146 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 65401 w = true
          · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 134 65401 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 396 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 396 65139 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 397 65138 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1930 63605 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34762 18485 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 62967 2568 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 62455 3080 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 63479 2056 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46028 19507 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41932 19507 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17293 48242 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33676 31795 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45524 20011 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17317 48218 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33732 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64626 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 64121 w = true
          · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 1412 64121 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 47186 w = true
            · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63571 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63611 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63603 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 130 65405 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64629 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 642 64629 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63571 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1158 64369 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 47186 w = true
            · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63571 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63610 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63602 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 130 65405 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64625 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 642 64625 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63570 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46020 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41924 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17285 48242 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33732 19499 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46016 18479 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41920 18479 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17281 47222 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33664 14423 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17579 47444 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17579 47700 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 47186 w = true
      · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17323 48212 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16555 48212 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 899 64624 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 643 64624 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17323 48212 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 47186 w = true
      · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 139 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 139 65396 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 397 65138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([6, 14] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1967 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 1967 63568 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1970 63560 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16845 48690 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 6051 59464 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 10163 51272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16845 48690 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 397 65138 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 651 64624 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1931 63572 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 2019 2056 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12427 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 12427 52852 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12684 52275 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13195 51316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13195 51316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 14219 51316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29069 35954 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13260 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 13260 52275 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 19570 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([6, 14] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1967 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 1967 63568 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1971 63560 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 25037 39986 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 6051 59468 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 388 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 63568 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65138 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 391 64624 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 21941 43594 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 21925 43594 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 453 44586 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64626 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1413 63568 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 20901 43082 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([5, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6160 w = true
              · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 59375 6160 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 55323 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 55323 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9130 55380 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 55323 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8620 55376 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 8331 w = true
                · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 8331 57204 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8580 55408 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8580 55408 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9092 55408 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 10123 55412 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29077 35946 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9156 w = true
                  · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 9156 55355 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 57741 3186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8652 52275 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13780 51243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41866 22640 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9668 51243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16813 14416 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12756 51243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45461 19560 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8362 56148 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 55835 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8620 55376 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8620 55376 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17797 34922 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34182 10288 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 25037 39986 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16781 35954 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 50060 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 50060 3187 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33165 31794 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33166 30768 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33166 30768 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33166 31792 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1251 51724 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33166 30768 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33166 30768 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 396 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 396 2163 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 397 65138 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 399 64624 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([6, 14] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1967 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 1967 63568 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 179 65356 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16845 47666 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 5027 60488 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9139 52296 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16845 47666 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 909 64626 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1163 63568 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 227 2056 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 13451 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 13451 51828 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12684 51251 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 14219 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13963 51312 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 30093 34930 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13260 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 13260 51251 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 2162 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 2162 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 2162 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13772 51251 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 3186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 18546 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([6, 14] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1967 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 1967 63568 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 179 65356 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9677 34866 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 4259 59464 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 388 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 63568 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 391 64624 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 20917 44106 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 20901 44106 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 453 44074 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64626 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1413 63576 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 20901 44106 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([5, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6160 w = true
              · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 59375 6160 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9122 56404 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9645 55376 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([5, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 8581 w = true
                · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 8581 56954 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 14218 51312 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 10123 55408 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 14218 51312 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 10123 55408 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51183 14352 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 30101 34922 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9164 w = true
                  · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 9164 55347 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 18546 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13780 51243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 3186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13780 51243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16813 14416 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13780 51243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45453 18546 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8354 56156 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56859 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8612 56347 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16773 34922 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 49604 11315 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9677 34866 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16781 47218 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 50060 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 50060 2163 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33165 19506 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33166 19504 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33166 19504 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 243 52748 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 243 52748 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33165 32306 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33165 32306 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 899 64624 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 643 64624 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([6, 14] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1967 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 1967 63568 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17283 6192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17283 14384 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 25539 6192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17283 14384 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 388 w = true
          · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 63568 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 391 64624 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29141 36394 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16805 48730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 12741 36402 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64626 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1415 63600 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29125 36410 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 25029 36410 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16805 48730 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 50084 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 50084 15451 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33157 31282 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33670 30776 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46022 19512 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33158 31792 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33669 30770 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33670 31792 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33670 31792 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 64125 w = true
    · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 1154 64125 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1154 64381 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 388 w = true
      · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 65147 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 390 64633 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45526 19497 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16805 48730 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33222 19497 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 900 64635 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 47186 w = true
        · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1412 63611 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1412 63578 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1412 63547 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 130 65405 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64633 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 642 64633 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1413 64122 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 45510 19497 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41414 19497 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16773 48762 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33222 19497 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 1] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 47184 w = true
    · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18351 47184 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63612 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63608 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63600 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 897 w = true
      · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 897 64638 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 47190 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46032 19499 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 47190 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33728 30775 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1921 63614 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 389 w = true
        · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 389 65146 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 65401 w = true
          · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 134 65401 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1922 63605 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46036 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17317 48218 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33732 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64634 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 63613 w = true
          · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 1922 63613 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1158 64369 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1412 64113 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 47186 w = true
            · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63610 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 130 65405 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64633 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 898 64633 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63539 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46036 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41924 19499 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17285 48250 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33732 19499 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 46032 18479 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 41920 18479 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17281 47230 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33664 2167 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17579 47444 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17579 47700 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 47186 w = true
      · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17323 48212 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16555 48468 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 131 65404 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 899 64632 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 643 64632 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17283 35960 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1923 63600 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16813 48722 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([6, 14] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 429 w = true
    · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 429 65106 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 897 w = true
      · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 897 64638 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 48214 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29649 35882 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 48214 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 961 35894 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18345 47190 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 1] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 47184 w = true
        · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18351 47184 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1963 63572 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18307 34936 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18307 34928 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 30801 w = true
          · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 34734 30801 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1962 63573 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 134 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 134 65401 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29141 36394 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 166 65369 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 965 39994 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 390 65145 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 900 64595 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63577 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29125 36410 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9157 35898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17285 35882 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34182 6777 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 134 w = true
            · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 134 65401 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65138 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29141 36394 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16805 48730 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13253 35882 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 390 65137 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 900 64595 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1924 63601 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29125 36410 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 8645 36410 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 16773 36410 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34182 14961 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 174 65361 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 174 65361 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 174 65361 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 174 65361 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17583 47952 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17839 47696 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 943 64592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1967 63568 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 29633 35894 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9153 35882 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17321 48214 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 50049 15414 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18371 2096 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 941 64594 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 388 w = true
      · exact PEqualNP.Outside.L_lib_30170.FA hN hE hwM hwlt 388 65147 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 389 65146 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17351 3112 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13269 35882 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17317 48218 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13253 35898 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 901 64594 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 47186 w = true
        · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 18349 47186 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1964 63571 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1925 63578 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1925 63602 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17347 3112 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17347 3112 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1453 64082 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 1965 63570 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 13253 35898 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 9157 35882 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17285 35962 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33669 15418 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18371 2088 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18371 6192 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18371 10280 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([0, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 14416 w = true
      · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 51119 14416 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33709 31826 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34731 30804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51107 14424 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 51075 14448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30170.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30170.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 30801 w = true
        · exact PEqualNP.Outside.L_lib_30170.FB hN hE hwM hwlt 34734 30801 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18370 34861 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18370 38969 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18370 47153 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17602 35629 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 17602 35373 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33198 31825 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 18370 34857 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34475 31060 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33197 32338 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 33711 31824 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30170.F hN (PEqualNP.Outside.L_lib_30170.C hwM hE) 34735 30800 (by decide +kernel)
