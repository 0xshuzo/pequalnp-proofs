import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30111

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

end PEqualNP.Outside.L_lib_30111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30111 : (let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 14 → ∀ w ∈ ([[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([2, 3] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 11090 w = true
  · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 5293 11090 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 8274 w = true
    · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 8109 8274 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5164 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5164 11219 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 2052 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 13305 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 3078 13305 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2182 14201 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5678 10577 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7589 8794 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11525 570 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12231 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5292 11091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5420 10963 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5676 10707 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7724 8659 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 13356 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 13356 3027 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13996 2387 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14124 2259 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13868 2515 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2052 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 13305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 3078 13305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2182 14201 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 7468 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 7468 8915 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5678 10577 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7340 9043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13998 2385 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5164 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5164 11219 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7468 8915 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7845 8538 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5164 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5164 11219 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11653 58 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5292 11091 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5420 10963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7468 8915 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 11268 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11268 5115 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13484 2899 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12036 187 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2052 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 13305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 3078 13305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2182 14201 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 7468 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 7468 8915 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5678 10577 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7340 9043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13998 2385 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5164 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5164 11219 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7468 8915 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5164 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5164 11219 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11653 50 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5292 11091 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5420 10963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7468 8915 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 11268 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11268 5115 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13484 2899 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12036 187 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5933 10450 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5805 10578 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6829 9554 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5805 10578 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1036 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1677 14706 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 1038 305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3845 12530 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13177 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3877 12498 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11846 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3972 12402 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3844 12531 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6437 8922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11270 4409 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2190 14193 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1709 14674 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5164 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5164 11219 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1741 14642 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1869 14514 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1741 14642 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 11719 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11719 4664 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12723 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6309 9050 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1741 14642 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1548 14835 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13299 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5164 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5164 11219 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9613 6194 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5292 11091 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5420 10963 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 11719 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11719 4664 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 9228 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 9228 7155 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9516 2771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9356 2867 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9484 2739 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9996 6323 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13612 2771 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 8274 w = true
    · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 8109 8274 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5676 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5676 10707 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 2052 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 13305 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 3078 13305 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2182 14201 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5678 10577 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 8794 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11397 562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12231 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5804 10579 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5932 10451 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7724 8659 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 13868 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 13868 2515 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13996 2387 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14124 2259 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2052 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 13305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 3078 13305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2182 14201 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5132 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5132 11251 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7565 8818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5262 11121 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13390 2993 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7564 8818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7436 8947 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5644 10609 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7436 8947 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13326 2865 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 11332 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11332 5051 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4152 w = true
            · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8593 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8593 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15590 793 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 817 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7340 8529 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15590 793 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9489 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10513 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11494 4889 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2245 14138 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8593 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8593 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15462 921 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 305 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7854 8529 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15590 793 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9489 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14062 2321 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12006 4369 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15588 795 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16228 155 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4152 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 8657 w = true
            · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8657 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 305 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 817 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 4401 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11207 5176 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14287 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 14287 2096 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7180 9139 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16359 24 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3429 12954 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15847 536 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15343 1040 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14319 2064 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12263 4120 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7845 8538 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 16303 80 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16293 90 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 465 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 11782 465 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11270 953 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10886 1337 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5132 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5132 11251 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5261 11122 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5134 11249 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5196 11187 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5260 11123 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5388 10995 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5646 10737 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7436 8947 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13838 2513 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 4537 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16293 26 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5678 w = true
              · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11909 314 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7726 8657 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 5132 w = true
                · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5132 11251 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5261 11122 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5134 11249 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5196 11187 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5260 11123 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5388 10995 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5646 10737 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7694 8657 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 11268 w = true
                  · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11268 5115 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13580 2803 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16164 219 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16036 347 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7855 8528 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16164 219 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16164 219 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16359 24 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15847 536 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15343 1040 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14319 2064 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12263 4120 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16295 88 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12167 112 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12037 250 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11909 378 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11526 624 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15279 1104 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14255 2128 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12038 4208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2052 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 13305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 3078 13305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2182 14201 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5132 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5132 11251 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7565 8818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5262 11121 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13390 2993 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7564 8818 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7436 8947 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7948 8435 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7436 8947 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13838 2353 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 11332 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11332 5051 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5132 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5132 11251 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7309 9074 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 9137 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7182 9137 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16102 281 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7310 9073 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6286 10033 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5262 11057 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11494 4889 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16204 179 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7308 9011 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7436 8883 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7692 8627 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7180 9139 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16140 243 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15588 795 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12100 179 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4152 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 8657 w = true
            · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8657 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 305 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 817 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 4401 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11207 5176 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14287 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 14287 2096 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7180 9139 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16359 24 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3429 12954 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15847 536 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15343 1040 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14319 2064 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12263 4120 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 16303 80 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12165 114 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 465 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 11782 465 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 313 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 305 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11270 817 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10886 1329 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5132 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5132 11251 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5261 11122 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5134 11249 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5196 11187 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5260 11123 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5388 10995 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5644 10739 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7948 8435 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13838 2513 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 4401 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11525 538 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5678 w = true
              · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12231 4152 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11909 306 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7726 8657 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 5132 w = true
                · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5132 11251 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5261 11122 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5134 11249 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5196 11187 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5260 11123 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5388 10995 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5644 10739 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7694 8657 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 11268 w = true
                  · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11268 5115 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13580 2803 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15652 731 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15524 859 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7855 8528 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14092 2291 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15652 731 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16359 24 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15847 536 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15343 1040 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14319 2064 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12263 4120 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16295 88 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12167 112 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12037 242 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11909 370 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11526 624 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15279 1104 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14255 2128 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12038 4208 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5933 10450 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5805 10578 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6829 9554 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5805 10578 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1036 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 1038 305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3333 13042 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13177 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3877 12498 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11846 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3460 12914 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3844 12531 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6437 8922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11270 4921 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2190 14193 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1709 14674 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 4144 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12239 4144 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 10705 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2052 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13241 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3108 13275 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13107 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 12979 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12723 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13235 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6309 9050 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9934 2353 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9422 2865 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9934 6449 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12231 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3749 12626 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6309 9050 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1357 15026 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11727 4656 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11215 5168 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1548 14835 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13299 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 16303 80 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9613 2674 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2513 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 9742 2513 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2052 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13305 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3140 13243 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11910 313 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9870 2353 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9358 2865 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10382 1841 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9358 6961 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5678 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9357 2866 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 2052 w = true
              · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13305 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3140 13243 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 9228 w = true
                · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 9228 7155 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10028 6355 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9900 6483 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7855 8528 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10028 6355 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15652 731 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11655 632 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4144 w = true
            · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12239 4144 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8657 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8657 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 825 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 4409 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11727 4656 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11215 5168 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12166 120 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10127 2160 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9485 2802 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9357 2930 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9615 2672 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15279 1104 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14255 2128 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12207 4176 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5421 10962 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6317 10066 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([2, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 8274 w = true
    · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 8109 8274 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1036 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 1038 305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3333 13042 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13177 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3365 13010 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11846 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3460 12914 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3844 12531 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6437 8922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11334 825 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2190 14193 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5676 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5676 10707 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1357 15026 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1548 14835 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13299 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5676 w = true
        · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5676 10707 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9485 6834 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5804 10579 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5932 10451 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 9228 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 9228 7155 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13868 2515 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9868 2355 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14124 2259 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13868 2515 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 13868 2515 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 2052 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 13305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 3078 13305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2182 14201 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1036 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9934 2353 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3340 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9870 2353 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 11332 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 11332 5051 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1036 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 273 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 1038 273 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15590 281 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2062 14129 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9580 6803 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 273 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 1548 273 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15590 281 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 4881 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2572 13617 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13235 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11532 4819 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15588 795 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16228 155 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15716 667 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4152 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 8657 w = true
            · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8657 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 305 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 825 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 4401 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11719 4664 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11207 5176 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 10191 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 10191 6192 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13235 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16359 24 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3429 12954 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15343 1040 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14319 2064 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12263 4120 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3301 13082 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7845 8538 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 16303 80 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16293 90 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 465 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 11782 465 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 433 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11270 953 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10886 1337 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1036 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1100 15283 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9742 2513 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 4529 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1036 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1100 15283 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1550 14833 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13299 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9645 6674 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 5678 w = true
                · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9357 6962 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 9228 w = true
                  · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 9228 7155 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9516 6867 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9388 6995 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7855 8528 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12036 187 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15652 731 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16359 24 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11759 4624 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15343 1040 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14319 2064 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12271 4112 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5742 10641 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 16295 88 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12166 112 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12037 250 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11909 378 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11526 632 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15279 1104 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14255 2128 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12038 4208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1036 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 1038 305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3333 13042 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13177 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3365 13010 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11846 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3460 12914 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3844 12531 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6437 8922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11270 4921 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2190 14193 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 4144 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12239 4144 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 50 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 10705 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2052 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13241 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3108 13267 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13107 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 12979 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12723 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13235 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6309 9050 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9934 2353 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9422 6961 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9934 6449 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12231 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13138 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6309 9050 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1357 15026 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11727 4656 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11215 5168 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1548 14835 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13299 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 16303 80 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10125 2162 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2513 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 9742 2513 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2052 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13305 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3140 13243 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11782 313 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9742 2353 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9230 6961 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10894 1329 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9742 6449 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5678 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9869 2354 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 2052 w = true
              · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13305 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3140 13243 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 9228 w = true
                · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 9228 7155 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9516 6867 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9388 6995 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7855 8528 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9996 2291 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15652 731 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12167 120 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4144 w = true
            · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12239 4144 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8657 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8657 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 825 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 4409 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11727 4656 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11215 5168 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12038 120 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10127 2160 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9997 2290 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9869 2418 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11695 4688 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15279 1104 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14255 2128 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12207 4176 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5933 10450 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5805 10578 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6829 9554 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5805 10578 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1036 w = true
      · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 1036 15347 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1165 15218 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 305 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 1038 305 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3333 13042 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13177 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3365 13010 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11846 441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3460 12914 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3844 12531 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13043 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6437 8922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11910 345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 2190 14193 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1038 15345 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1197 15186 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 4144 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12239 4144 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 10705 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2052 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13170 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13241 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3108 13267 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13107 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 12979 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12723 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13235 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6309 9050 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9934 2353 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9422 6961 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9934 6449 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12231 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 12231 4152 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13138 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6309 9050 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1357 15026 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11727 4656 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11215 5168 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1229 15154 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1164 15219 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1292 15091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 1548 14835 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3084 13299 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 13] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 16303 80 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10125 6258 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2513 w = true
          · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 9742 2513 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 2052 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13305 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3140 13243 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11910 313 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9870 2353 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9358 6961 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10894 1329 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9870 6449 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 5678 w = true
            · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 5678 10705 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12239 4144 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9869 6450 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 2052 w = true
              · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3078 13305 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3140 13243 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 1] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 9228 w = true
                · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 9228 7155 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10028 6355 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 8111 8272 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9900 6483 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7855 8528 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9996 6323 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6063 10320 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15652 731 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 2052 w = true
          · exact PEqualNP.Outside.L_lib_30111.FA hN hE hwM hwlt 2052 14331 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3205 13178 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11655 4728 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3237 13146 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([0, 6] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4144 w = true
            · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 12239 4144 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30111.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30111.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8657 w = true
              · exact PEqualNP.Outside.L_lib_30111.FB hN hE hwM hwlt 7726 8657 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11462 825 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 6830 9553 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 5806 10577 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11974 4409 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3397 12986 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11727 4656 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11215 5168 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10191 6192 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3269 13114 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3204 13179 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3332 13051 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3588 12795 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 3076 13307 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 7333 9050 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12166 120 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 10126 2160 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9997 6386 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 9869 6514 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 11695 4688 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 15279 1104 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 14255 2128 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30111.F hN (PEqualNP.Outside.L_lib_30111.C hwM hE) 12207 4176 (by decide +kernel)
