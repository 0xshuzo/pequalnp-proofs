import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30347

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

end PEqualNP.Outside.L_lib_30347

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30347 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 13], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [4, 14], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 16 → ∀ w ∈ ([[1, 7], [2, 10], [3, 11], [4, 13], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [4, 14], [4, 5], [0, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([3, 4] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 6532 w = true
  · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 6532 58411 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6533 58474 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 7124 w = true
    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 7124 58411 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57448 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6535 58472 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39333 26202 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 6549 w = true
    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 6549 58474 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6597 25626 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6597 25626 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7060 58411 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6597 25626 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6597 25626 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40423 24600 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39317 25706 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7044 58411 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 7124 w = true
    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 7124 58411 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57448 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 6551 w = true
      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 6551 58472 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7620 24600 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7063 58472 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 57443 w = true
        · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 3996 57443 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7572 57387 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7620 57403 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 131 65404 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 899 64632 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 643 64632 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 388 w = true
          · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 388 65147 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 389 65146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 391 64632 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1428 63531 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 38309 10330 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1492 63531 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 901 64634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1476 63539 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 5524 59435 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 13] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1484 w = true
            · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 1484 64051 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1421 64114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2955 62580 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33197 31314 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1996 63539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2955 62580 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7051 58468 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 19434 13332 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39882 9236 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 16870 11288 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33157 26218 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 57377 w = true
          · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 8158 57377 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7122 57389 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7122 57385 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7622 57401 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3994 57441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6354 57645 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6354 57901 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7122 58409 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 5074 59433 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 64545 w = true
            · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 478 64545 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2002 63529 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1938 63593 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1986 63537 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63601 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1986 63537 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7620 24600 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7620 24600 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39317 25706 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7559 57440 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 57377 w = true
    · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 8158 57377 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2010 63525 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7638 57385 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([3, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2436 w = true
      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 2436 63099 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2437 62570 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3462 61553 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 57376 w = true
        · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 8159 57376 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2517 62506 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2011 63524 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3542 61480 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 24576 w = true
          · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 40959 24576 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 35252 29707 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2517 29706 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2010 30724 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2519 28680 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 35252 29771 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 13] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1162 w = true
            · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 1162 64373 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1931 63536 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1487 63536 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 174 w = true
              · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 174 8273 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65106 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 429 65106 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 63570 w = true
                  · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 941 63570 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 195 65340 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 24611 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 414 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 8241 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 963 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 706 64560 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 13394 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35245 13394 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 28754 w = true
                  · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35757 28754 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 131 8240 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 414 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 988 64547 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 8240 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 963 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 706 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34221 30802 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33667 28720 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63537 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1986 63537 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33197 31826 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 18306 45105 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34691 28720 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1962 63569 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1962 63569 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1962 63569 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34783 30752 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36831 28704 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1994 63537 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3535 61488 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7630 57392 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 18378 45105 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 24608 w = true
              · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 40927 24608 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34762 28721 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2517 29738 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 38858 26677 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2517 29738 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34762 28721 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 29794 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35213 29794 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39821 25682 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 37773 11346 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 29282 w = true
                  · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35213 29282 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 195 65340 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 413 65122 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 924 64547 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3476 61483 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2452 62563 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6548 58403 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34754 12305 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34691 28688 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36245 28778 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34189 28754 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 65405 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 963 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34701 14418 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 413 65122 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 988 64547 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 924 64547 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1436 63523 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2452 62499 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6548 58403 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33730 29721 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33730 29721 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 35220 29802 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 38090 26933 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2517 30250 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2517 29738 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34783 30752 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36831 28704 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1243 31492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2517 30218 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2519 29704 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34815 30720 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36863 28672 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2485 w = true
            · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 2485 62538 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2519 28712 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2996 62475 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2519 29736 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36831 28704 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 13] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1162 w = true
          · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 1162 64373 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 65138 w = true
            · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 397 65138 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 476 w = true
              · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63584 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 988 64547 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 63523 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 2012 63523 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 139 65396 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63602 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 194 65341 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 65405 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 898 64625 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 706 64561 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63537 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1422 63601 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34730 28753 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1994 63537 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3470 61553 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7630 57393 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 51114 12369 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34698 28785 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1243 63780 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1243 64036 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2518 62504 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2015 63520 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 4063 61472 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 35237 25690 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3526 61489 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3974 61553 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3462 61553 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 57376 w = true
        · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 8159 57376 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 58410 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2011 63524 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7638 57384 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 24576 w = true
          · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 40959 24576 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39348 25611 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25610 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34746 26628 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25610 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39348 25675 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 13] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1162 w = true
            · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 1162 64373 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1931 63536 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1487 63536 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 174 w = true
              · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 174 8273 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 65106 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 429 65106 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 63570 w = true
                  · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 941 63570 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 195 65340 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 24611 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 414 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 163 65372 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 8241 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 963 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 706 64560 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 9298 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35245 9298 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 24658 w = true
                  · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35757 24658 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 131 8240 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 234 65301 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 414 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 988 64547 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 226 65309 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 8240 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 963 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 706 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34221 26706 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36269 28754 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33667 24624 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63537 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1986 63537 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33197 27730 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33197 31826 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 18306 41009 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34754 24625 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1962 63569 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1962 63569 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1962 63569 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 38879 26656 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36831 28704 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1994 63537 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3535 61488 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7631 57392 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 18378 41009 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 24608 w = true
              · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 40927 24608 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34762 24625 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34699 26676 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34699 24624 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 29794 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35213 29794 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33677 25714 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 63536 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 37773 11346 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 29282 w = true
                  · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 35213 29282 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 195 65340 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 413 65122 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 155 65380 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 924 64547 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7572 57387 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2460 62499 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6556 58403 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34691 24592 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34691 24592 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39316 25706 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 35213 28786 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 65405 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 963 64560 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34701 10322 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 412 w = true
                    · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 412 65059 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 413 65122 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 476 w = true
                      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 988 64547 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 415 64608 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 924 64547 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1436 63523 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2460 62499 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6548 58403 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33730 25625 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33730 25625 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39316 25706 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 33931 26932 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 26154 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 38879 26656 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36831 28704 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 38075 27396 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 26122 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25610 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 38911 26624 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36863 28672 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 6581 w = true
            · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 6581 58442 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7092 58379 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 25642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 13] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1162 w = true
          · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 1162 64373 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 65138 w = true
            · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 397 65138 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 476 w = true
              · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 476 65059 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63584 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 988 64547 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 63523 w = true
                · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 2012 63523 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 139 65396 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63602 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 194 65341 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 130 65405 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 898 64625 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 706 64561 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 397 63600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63537 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1422 63601 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40874 24657 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1994 63537 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3470 61553 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7566 57457 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 51114 8273 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34698 24689 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1243 63780 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1243 64036 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6613 58410 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6111 59424 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 4063 61472 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 51621 9306 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 35205 25706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 158 w = true
      · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 158 24673 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7061 58474 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1946 63585 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1946 63585 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1946 63585 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3486 61537 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7582 57441 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 13] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 142 w = true
        · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 142 8208 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 143 8208 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 238 8208 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 206 8208 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1162 63601 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3470 61537 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7566 57441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 18410 8208 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34699 8208 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 13] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1162 w = true
        · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 1162 64373 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1931 24592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1422 63585 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34731 24592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2026 24592 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1930 63601 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 3470 61537 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 7566 57441 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 13394 w = true
          · exact PEqualNP.Outside.L_lib_30347.FB hN hE hwM hwlt 51629 13394 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1987 24592 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34723 28696 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63609 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63585 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1922 63585 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 49581 15442 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([4, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22934 42089 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22932 42027 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 24466 41069 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22934 42089 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22934 42089 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22934 42089 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([0, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 51106 w = true
              · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 51106 12369 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2010 63524 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6614 58408 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 24527 w = true
                · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 24527 41008 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40959 24576 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30347.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30347.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 444 w = true
                  · exact PEqualNP.Outside.L_lib_30347.FA hN hE hwM hwlt 444 65091 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 445 65090 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 958 64577 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 956 64515 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39903 25632 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34783 30752 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 36831 28704 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40927 24608 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2015 63520 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 4063 61472 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 8159 57376 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 23698 41837 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22932 42539 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22934 42089 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 51199 14336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 53247 12288 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 22934 42089 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 34723 30740 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 40906 24592 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39317 25706 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1242 64293 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 1242 64037 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 6614 58409 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2010 63521 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 2010 63521 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 55717 9818 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30347.F hN (PEqualNP.Outside.L_lib_30347.C hwM hE) 39301 26202 (by decide +kernel)
