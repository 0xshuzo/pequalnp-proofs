import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30136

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

end PEqualNP.Outside.L_lib_30136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30136 : (let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 11], [0, 12], [1, 8], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 13 → ∀ w ∈ ([[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 11], [0, 12], [1, 8], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 2469 w = true
  · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 5722 2469 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2453 w = true
    · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 5738 2453 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5208 w = true
      · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5208 2983 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([6, 11] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1963 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1963 6228 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 7115 w = true
          · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 1076 7115 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 3] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 7107 w = true
            · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 1084 7107 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1939 6252 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5746 2445 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1939 6252 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5204 2987 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1080 7111 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5674 2517 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1951 6240 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5600 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5600 2587 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1054 6561 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5592 2567 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5592 2055 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6104 2055 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1567 6624 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5464 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5464 2727 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1054 6561 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1695 6496 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1567 6624 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5992 2183 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1695 6496 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5720 2215 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1951 6240 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1048 2055 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1560 6214 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1040 2055 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 12] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1642 w = true
      · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1642 6549 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6041 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 6041 2150 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1110 6561 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5142 2497 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1126 7065 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1112 7079 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5137 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5137 2246 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 2026 6165 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1254 6681 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1238 6177 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5658 2145 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1770 6421 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1254 6681 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1254 6681 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6809 w = true
        · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 1382 6809 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1898 6293 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1366 6305 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5398 2241 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5265 2886 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6047 2144 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2453 w = true
    · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 5738 2453 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1562 6629 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1048 7143 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1560 6214 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1048 7143 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5658 2533 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2453 w = true
    · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 5738 2453 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5216 w = true
      · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5216 2949 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1435 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1435 6756 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5212 2211 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5202 2981 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5212 2211 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5138 2949 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5224 2199 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5240 2949 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5600 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5600 2587 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1054 6561 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5608 2071 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5592 2599 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6120 2071 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1567 6624 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5464 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5464 2727 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1054 6561 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1695 6496 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1567 6624 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5992 2071 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1695 6496 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5736 2199 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1951 6240 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1048 7143 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5218 w = true
      · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5218 2949 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1556 2051 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5226 2965 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5242 2949 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1560 6338 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1560 6466 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1949 6242 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1048 7143 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 12] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1642 w = true
      · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1642 6549 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5531 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5531 2660 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1108 6563 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5202 2981 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1108 6563 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1112 7079 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5137 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5137 3012 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 2026 6165 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1766 6169 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1238 6177 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5526 2145 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1770 6421 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5147 w = true
          · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5147 3044 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1274 6917 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1242 6949 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1242 6949 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1498 6693 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1492 6179 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1238 6177 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5275 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5275 2916 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1364 6307 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5202 2981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6821 w = true
          · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 1370 6821 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1378 6813 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1386 6805 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5398 2273 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5269 2402 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1364 6307 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6047 2144 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([6, 11] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 1445 w = true
    · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1445 6746 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1578 6613 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1064 7127 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 6730 w = true
      · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 1461 6730 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1072 7119 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1072 7119 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 3] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5714 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5714 2477 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1084 7107 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([4, 5] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1421 w = true
          · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1421 6770 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1546 6581 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5706 2485 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1544 6327 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5202 w = true
            · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5202 2477 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1084 6531 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5212 w = true
              · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5212 2979 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1951 w = true
                · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1951 6240 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5216 2453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 12] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 1642 w = true
                  · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1642 6549 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1124 7067 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1116 7075 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1508 6683 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1380 6811 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6079 2112 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5588 2091 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5460 2091 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5716 2219 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1983 6208 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5212 w = true
              · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5212 2979 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1951 w = true
                · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1951 6240 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5216 2453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 12] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 1642 w = true
                  · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1642 6549 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1124 7067 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1116 7075 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1508 6683 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1380 6811 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6079 2112 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5588 2091 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5460 2091 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5724 2211 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1983 6208 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1084 6531 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1084 6531 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1981 6210 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5642 2485 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1084 7107 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1084 7107 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1469 6722 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1072 7119 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1072 7119 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1576 6359 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5674 2517 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2453 w = true
    · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 5738 2453 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1562 6565 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1048 7143 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1560 6214 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1048 7143 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 12] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1658 w = true
      · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1658 6533 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([6, 11] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6059 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 6059 2132 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 7115 w = true
          · exact PEqualNP.Outside.L_lib_30136.FB hN hE hwM hwlt 1076 7115 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5521 w = true
            · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5521 2124 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5158 2521 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1108 6561 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1076 6593 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5158 3033 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1140 6529 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1108 7083 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1080 7111 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1504 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1504 6683 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5206 2465 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1496 6695 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1496 6695 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 2008 6183 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5663 2528 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([6, 11] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5675 w = true
          · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5675 2516 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1076 6529 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1080 7111 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5544 w = true
            · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5544 2647 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1979 6212 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1963 6228 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1983 6208 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6056 2135 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1983 6208 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5409 w = true
            · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5409 2778 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1754 6437 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5929 2262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1770 6421 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1460 6209 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5929 2262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1754 6433 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1368 w = true
        · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 1368 6823 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5738 2433 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5791 2400 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5663 2528 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1880 6311 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5791 2400 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([6, 11] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5803 w = true
          · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5803 2388 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1076 6529 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1080 7111 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30136.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30136.ex ([0, 1] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5416 w = true
            · exact PEqualNP.Outside.L_lib_30136.FA hN hE hwM hwlt 5416 2775 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1850 6212 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1324 6224 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1983 6208 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5536 2135 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 5928 2135 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 1983 6208 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30136.F hN (PEqualNP.Outside.L_lib_30136.C hwM hE) 6047 2144 (by decide +kernel)
