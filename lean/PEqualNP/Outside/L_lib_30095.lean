import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30095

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

end PEqualNP.Outside.L_lib_30095

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30095 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 15 → ∀ w ∈ ([[1, 7], [2, 10], [3, 4], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [6, 14], [0, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 389 32378 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 961 w = true
    · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 6 961 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 5097 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 977 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 993 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 8169 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 7145 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 5089 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 9153 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6 17345 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24997 7770 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 25493 w = true
    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 25493 7274 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 32745 w = true
      · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 22 32745 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32233 w = true
          · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 534 32233 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 31977 w = true
            · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 790 31977 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 24673 w = true
              · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 8094 24673 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 28716 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28716 977 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28718 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25524 7243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29740 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 30764 977 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 977 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 977 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 977 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 977 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 28716 w = true
                · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28716 81 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28718 81 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 81 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 81 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 81 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28844 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28972 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29228 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29740 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 30764 81 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 25524 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 25524 7243 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28846 849 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28844 849 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29868 849 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 30892 849 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28844 849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5262 25457 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4270 25425 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5294 25425 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5292 25425 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7342 25425 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5294 25425 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13486 17233 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13486 17233 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13486 17233 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 15534 17233 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13486 17233 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 28972 w = true
                · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28972 593 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28974 593 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5518 25201 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4526 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5550 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5548 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7598 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5550 25169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 15790 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29100 593 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5518 25201 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4526 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5550 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5548 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7598 25169 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5550 25169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 15790 16977 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13742 16977 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29996 593 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31020 593 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 28716 w = true
              · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28716 209 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28718 209 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 209 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24628 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32702 65 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25524 7243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28846 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28846 849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29100 593 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28972 209 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29228 209 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29740 209 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 30764 209 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 28972 w = true
              · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28972 721 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28974 721 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5390 25329 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24628 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4398 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5422 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5420 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7470 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5422 25297 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 15662 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32702 65 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25524 7243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5390 25329 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4398 25297 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5422 25297 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5420 25297 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7470 25297 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5422 25297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 15662 17105 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28846 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28846 849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29100 593 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5390 25329 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25140 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25269 7498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4398 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5422 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5420 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7470 25297 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5422 25297 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 15662 17105 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13614 17105 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29996 721 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31020 721 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 31977 w = true
            · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 790 31977 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 28716 w = true
              · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28716 465 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28718 465 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 465 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24628 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24757 8010 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32702 65 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25524 7243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24757 8010 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28844 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29356 337 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29100 593 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32702 65 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24757 8010 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28972 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25524 7243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5774 24945 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24757 8010 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4270 24913 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5806 24913 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5804 24913 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7854 24913 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5806 24913 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13998 16721 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13998 16721 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13998 16721 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 16046 16721 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13998 16721 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28972 593 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29228 465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29740 465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 30764 465 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 28716 w = true
              · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28716 209 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28718 209 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25396 7371 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 209 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24628 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24757 8010 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32702 65 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25524 7243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 209 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24757 8010 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 209 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 209 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 209 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28846 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29358 337 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29100 593 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28972 209 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29228 209 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29740 209 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 30764 209 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([0, 6] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 28716 w = true
              · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 28716 465 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28718 465 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7242 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25140 7371 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 465 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24628 7370 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24628 8010 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 17333 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9141 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65 w = true
                · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32702 65 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 7242 w = true
                  · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 25525 7242 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25268 7243 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4108 465 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25397 7370 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24629 8138 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25013 7754 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 17333 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 17333 15434 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4142 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5164 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 6188 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4140 465 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 9141 w = true
                    · exact PEqualNP.Outside.L_lib_30095.FA hN hE hwM hwlt 9141 23626 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12334 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 13356 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 14380 465 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12332 465 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28846 81 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29356 337 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29100 593 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 918 31849 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28972 721 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29228 465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29740 465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 30764 465 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28567 4200 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32687 80 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32671 96 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31791 976 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31919 848 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32175 592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25495 7272 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 26519 6248 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28575 4192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24479 8288 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 8095 24672 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([2, 3] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 3138 w = true
      · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 29629 3138 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28 32739 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29613 3154 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29597 3170 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28 32739 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28 32739 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29117 3650 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 25501 7266 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 21405 11362 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5021 27746 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 66 w = true
      · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32701 66 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1044 31723 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1044 4202 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32685 82 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32669 98 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1044 194 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1044 834 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32189 578 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1044 6250 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 28573 4194 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24477 8290 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 8093 24674 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([2, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1090 w = true
      · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 31677 1090 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2068 30699 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2068 5226 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31661 1106 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31645 1122 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2068 1218 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2068 1858 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31165 1602 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 27549 5218 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 23453 9314 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 7069 25698 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 3146 w = true
      · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 29621 3146 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4884 27883 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([2, 3] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3138 w = true
        · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 29629 3138 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12 32755 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29613 3154 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29597 3170 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4116 3266 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4116 3906 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29117 3650 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 12 32755 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 21405 11362 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 5021 27746 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4116 3178 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4116 3274 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4116 3914 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29109 3658 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4116 11338 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 4116 19530 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 388 7274 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 260 7274 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 516 7274 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 66 w = true
    · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 32701 66 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 31739 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 4202 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32685 82 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 98 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 194 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 834 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 32189 578 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 6250 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 4194 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 8258 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 1028 16450 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30095.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30095.ex ([2, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 1090 w = true
    · exact PEqualNP.Outside.L_lib_30095.FB hN hE hwM hwlt 31677 1090 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 30715 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 5226 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31661 1106 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 1122 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 1218 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 1858 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 31165 1602 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 5218 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 9282 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 2052 17474 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 29093 3674 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 24965 7802 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30095.F hN (PEqualNP.Outside.L_lib_30095.C hwM hE) 16773 15994 (by decide +kernel)
