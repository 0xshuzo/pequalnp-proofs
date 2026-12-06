import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30152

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

end PEqualNP.Outside.L_lib_30152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30152 : (let N : List (List ℕ) := [[1, 3], [2, 11], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 15 → ∀ w ∈ ([[1, 3], [2, 11], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [0, 2], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 1984 w = true
  · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 1984 30779 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2041 30726 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2040 30723 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2032 30731 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2032 30731 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 8185 24582 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6137 26630 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16377 16390 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 960 w = true
    · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 960 31807 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1017 31750 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 2] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 14530 w = true
      · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 14530 17949 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 2037 w = true
        · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 2037 30730 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 11] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14330 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 14330 18437 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 68 w = true
            · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30730 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 94 32641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 116 32650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 246 32513 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 502 32257 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1012 31745 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1526 30721 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 3060 29707 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14836 17931 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 15348 17419 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16381 16386 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 68 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30730 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 94 32641 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 116 32650 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 246 32513 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 452 32314 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 964 31802 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1988 30778 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4084 28673 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([2, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2298 w = true
            · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 2298 30465 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14324 18443 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13437 19330 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13821 18946 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13309 19458 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6085 26682 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14333 18434 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10228 22539 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 68 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30730 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 94 32641 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 116 32650 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 246 32513 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 452 32314 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 964 31802 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1988 30778 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4084 28673 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4604 w = true
            · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 4604 26113 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10237 22530 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9725 23042 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9213 23554 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10237 22530 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10237 22530 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10228 22539 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16378 16385 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 68 w = true
        · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30770 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 4] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1997 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 1997 30770 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 5] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([2, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 30738 w = true
            · exact PEqualNP.Outside.L_lib_30152.FB hN hE hwM hwlt 2029 30738 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 70 32665 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 70 32665 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32697 w = true
              · exact PEqualNP.Outside.L_lib_30152.FB hN hE hwM hwlt 70 32697 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16338 16429 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1901 30866 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1133 31634 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1517 31250 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1005 31762 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 124 32643 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 484 32259 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 452 32314 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 964 31802 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1988 30778 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 11] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 194 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 194 16413 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 3044 29707 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 3044 29707 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 3012 29755 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16349 16418 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 15485 17282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 15869 16898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 15357 17410 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4036 28730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4036 28730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16381 16386 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([2, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2274 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 2274 30493 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14324 18443 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14324 18443 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14276 18491 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13437 19330 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13821 18946 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13309 19458 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 22530 w = true
            · exact PEqualNP.Outside.L_lib_30152.FB hN hE hwM hwlt 10237 22530 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6116 26635 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6140 26627 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6100 26667 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10205 22562 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 8162 24605 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10109 22658 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9341 23426 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9725 23042 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9213 23554 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14333 18434 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10228 22539 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2013 30754 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1149 31618 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1533 31234 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1021 31746 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2045 30722 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1016 31747 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1008 31755 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1008 31755 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 7161 25606 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 5113 27654 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 15353 17414 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 2] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 14530 w = true
      · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 14530 17949 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 2037 w = true
        · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 2037 30730 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 11] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14330 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 14330 18437 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 68 w = true
            · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30730 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 94 32641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 116 32650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 246 32513 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 502 32257 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 758 31745 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1526 31233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2548 30219 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14836 17931 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14836 17931 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16381 16386 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 68 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30730 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 94 32641 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 116 32650 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 246 32513 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 452 32314 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1014 31745 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1988 30778 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4084 28673 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([2, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2298 w = true
            · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 2298 30465 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14324 18443 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13437 19330 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13821 18946 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 12797 19970 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6085 26682 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14333 18434 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10228 22539 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 68 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30730 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 94 32641 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 116 32650 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 246 32513 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 452 32314 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1014 31745 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1988 30778 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4084 28673 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4604 w = true
            · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 4604 26113 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10237 22530 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9725 23042 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 8701 24066 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10237 22530 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10237 22530 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10228 22539 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16378 16385 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 68 w = true
        · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 68 30770 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 4] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1997 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 1997 30770 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 5] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([2, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 30738 w = true
            · exact PEqualNP.Outside.L_lib_30152.FB hN hE hwM hwlt 2029 30738 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 70 32665 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 70 32665 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([1, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([1, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32697 w = true
              · exact PEqualNP.Outside.L_lib_30152.FB hN hE hwM hwlt 70 32697 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16338 16429 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1901 30866 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1133 31634 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1517 31250 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 493 32274 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 86 32649 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 92 32675 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 84 32683 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 124 32643 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 484 32259 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 452 32314 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2020 30723 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1988 30778 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 11] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 194 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 194 16413 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2532 30219 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2532 30219 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2500 30267 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16349 16418 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 15485 17282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 15869 16898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14845 17922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4036 28730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 4036 28730 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 16381 16386 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([2, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([2, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2274 w = true
          · exact PEqualNP.Outside.L_lib_30152.FA hN hE hwM hwlt 2274 30493 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14324 18443 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14324 18443 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14276 18491 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13437 19330 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 13821 18946 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 12797 19970 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30152.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30152.ex ([0, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 22530 w = true
            · exact PEqualNP.Outside.L_lib_30152.FB hN hE hwM hwlt 10237 22530 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6116 26635 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6140 26627 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 6100 26667 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10205 22562 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 8162 24605 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10109 22658 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9341 23426 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 9725 23042 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 8701 24066 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 14333 18434 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 10228 22539 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2013 30754 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1149 31618 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 1533 31234 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 509 32258 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30152.F hN (PEqualNP.Outside.L_lib_30152.C hwM hE) 2045 30722 (by decide +kernel)
