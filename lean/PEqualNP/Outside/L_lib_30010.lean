import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30010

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

end PEqualNP.Outside.L_lib_30010

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30010 : (let N : List (List ℕ) := [[2, 3], [2, 8], [3, 9], [4, 11], [5, 10], [6, 13], [1, 7], [1, 15], [0, 2], [3, 4], [5, 6], [4, 12], [4, 5], [6, 14], [6, 7], [1, 2]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 16 → ∀ w ∈ ([[2, 3], [2, 8], [3, 9], [4, 11], [5, 10], [6, 13], [1, 7], [1, 15], [0, 2], [3, 4], [5, 6], [4, 12], [4, 5], [6, 14], [6, 7], [1, 2]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 63657 w = true
  · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 63657 1622 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 7] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 30761 w = true
    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30761 34000 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31279 34000 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31277 34000 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 30889 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6927 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6927 58576 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6735 58544 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6797 58416 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 259 65268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40140 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24625 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 323 65204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 387 65076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 257 65270 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 34114 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 30893 34114 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25269 40266 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31405 34130 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 34374 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 30777 34374 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 29 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 29 65506 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 283 65252 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 347 65188 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 157 65378 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 281 65254 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 541 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2581 62946 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4629 58850 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25237 40290 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24601 40676 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 59417 5986 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 645 64866 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 775 64720 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24633 40518 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24633 40518 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25221 40290 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25221 40290 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30781 34242 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24765 40258 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 26813 38210 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6959 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64479 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 64479 1056 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22701 42306 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39211 1748 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 6] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 14377 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 34000 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14383 50640 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50626 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 10301 54722 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14509 50498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 34000 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14889 34000 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 56287 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 56287 9248 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 6959 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 50852 w = true
                      · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 14683 50852 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64962 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 519 64976 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 583 64944 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 775 64720 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 56752 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 38957 18258 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47403 1748 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6893 58642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6507 59028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25143 7176 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6507 59028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58367 7168 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60415 5120 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 11] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 33870 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31025 33870 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9 65526 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 2833 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 2833 62702 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2387 62636 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64962 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 533 64962 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31405 34130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64962 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 29 64962 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25269 40266 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2387 62636 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 51345 13422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6673 58606 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31249 34030 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30737 34028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 59409 5356 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 395 65076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 265 65270 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 525 64720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 27185 37966 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6959 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2609 62670 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8783 54448 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8783 54448 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8783 54448 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8783 54448 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 46256 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 16975 46256 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14369 34000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14625 34000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14369 34000 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 34114 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31405 34114 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25269 40266 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 34500 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 30777 34500 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64994 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 519 64720 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 29 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 29 65506 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 283 65252 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 347 65188 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 157 65378 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 283 65252 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 541 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2581 62946 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4629 58850 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25237 40290 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24601 40676 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57369 8162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 775 64720 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24633 40644 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24633 38596 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25221 40290 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25221 40290 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 28733 34242 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25269 40258 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24633 38210 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6959 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64479 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 64479 1056 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22701 42306 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 37155 3292 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 6] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 12321 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 12321 34000 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12579 52432 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50626 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50626 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12349 50626 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15021 50498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12577 34000 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50626 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 56287 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 56287 9248 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 6959 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 54948 w = true
                      · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 10587 54948 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64962 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 519 64976 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 583 64944 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 775 64720 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 56752 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39469 17746 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14369 34000 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 45347 3292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6381 59154 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6507 59028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6499 58520 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4451 60560 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6499 59024 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58367 7168 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60415 5120 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57905 7372 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6959 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14377 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 34000 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23181 42032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22859 42672 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 34000 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14889 34000 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23181 42032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23181 42032 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39055 25648 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6927 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6927 58576 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6735 58544 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6863 58416 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 259 65268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25265 40270 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24753 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 451 65076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 451 65084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 257 65270 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40140 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 38210 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 26813 38210 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25269 40266 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64173 1362 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 34630 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 30905 34630 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 29 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 29 65506 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 283 65252 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 347 65188 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 157 65378 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 281 65254 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 541 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2581 62946 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4629 58850 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25245 40290 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25241 40290 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 35353 30114 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 711 64816 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24761 40518 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24761 38470 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57989 7538 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57989 7538 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 26681 38338 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63661 1874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24765 40258 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 61 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 61 64962 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6443 59092 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6957 58576 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 573 64962 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64479 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 64479 1056 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2613 62914 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6189 58818 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22717 42306 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55469 9554 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 6] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 8253 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 8253 56770 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14383 50640 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 10429 54594 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14637 50384 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50626 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 56287 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 56287 9248 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 61 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 61 64962 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6443 59092 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6957 58576 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 573 64962 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58335 7200 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60383 5152 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 50852 w = true
                      · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 14683 50852 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64962 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 519 64976 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 583 64944 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 775 64720 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 56752 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 38957 18258 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50626 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50626 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 43193 21826 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47853 17682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6507 59028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25271 7176 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6507 59028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58367 7168 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60415 5120 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6767 58768 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 11] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 33870 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31153 33870 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9 65526 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 2833 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 2833 62702 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2387 62636 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64962 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 533 64962 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64173 1362 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63661 1874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64962 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 29 64962 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25269 40266 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64173 1362 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63661 1874 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2387 62636 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2705 62830 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6673 58542 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31249 34030 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30737 34028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 38929 25774 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 459 65076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 265 65270 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 525 64720 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 27313 37966 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 7216 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 58319 7216 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2609 62670 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2867 62668 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6701 58576 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6701 58576 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2737 62542 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2865 62670 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2609 62670 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8783 54448 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8783 54448 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 46256 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 16975 46256 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15149 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 34114 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 28861 34114 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25269 40266 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64173 1362 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 34630 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 30905 34630 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 29 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 29 65506 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 283 65252 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 347 65188 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 157 65378 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 283 65252 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 541 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2581 62946 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4629 58850 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29333 34146 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29329 34146 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57501 8034 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 711 64816 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24761 40774 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24761 38726 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57989 7546 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57989 7522 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 28721 34242 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63661 1874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24765 40258 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24765 38210 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 4129 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 4129 1118 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6191 59344 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6445 59088 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 573 64962 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64479 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 64479 1056 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2109 62914 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 20657 42306 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 53425 9538 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 6] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 8253 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 8253 56770 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12579 52432 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12477 50498 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12577 52432 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50626 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 56287 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 56287 9248 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 4129 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 4129 1118 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6191 59344 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61 64962 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 189 64834 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6445 59088 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 573 64962 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58335 7200 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 54948 w = true
                      · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 10587 54948 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64962 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 519 64976 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 583 64944 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 775 64720 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 56752 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 38957 17746 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50626 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12321 52690 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 45233 17730 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47341 17682 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6507 59028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6499 58520 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4451 60560 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6499 59024 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58367 7168 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60415 5120 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6255 59280 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25265 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25265 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58033 7246 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6701 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6701 58576 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6703 58576 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6957 58576 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14893 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14893 50384 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23183 42032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23119 42160 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15149 50384 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23183 42032 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23183 42032 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 38925 1232 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 1622 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6927 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6927 58576 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6857 25648 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6793 25648 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 33988 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31547 33988 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31401 33878 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57397 7880 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25273 40006 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 27321 37958 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57397 7880 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 7880 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6701 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6701 58576 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6703 58576 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31369 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6957 58576 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31369 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14927 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31369 33840 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14893 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14893 50384 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23177 9264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22859 42160 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15149 50384 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23177 9248 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23177 42032 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 38925 25648 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31017 34000 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 34000 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 39903 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 39903 25632 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1606 w = true
        · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 63673 1606 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64752 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57497 1638 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 647 64560 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 773 64752 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57497 7782 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57497 7782 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6959 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 50352 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48095 17440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 50352 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6959 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6959 58576 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16967 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 10587 50852 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48095 17440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 10587 50852 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33413 25632 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1894 w = true
        · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 63641 1894 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64752 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 647 64560 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57497 7782 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57497 5734 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 49305 9830 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14377 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 34000 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14895 50384 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14893 50384 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8249 50886 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16967 42160 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 34000 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14889 34000 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 56287 9248 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17031 42032 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33413 25632 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 30889 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63787 1748 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63533 1232 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 1622 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63533 1744 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 7] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 31551 w = true
    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 31551 33984 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 25 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 25 33984 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 535 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 35415 25632 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33429 25632 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 789 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2581 62688 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6173 58560 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6975 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6975 58560 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 50852 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 10587 50852 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64752 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 519 64736 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33733 25648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 773 64752 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 56996 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 6] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6153 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6153 33984 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6539 58916 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6671 58560 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39113 25632 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39113 25632 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6409 33984 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 33984 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 50340 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 15195 50340 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65216 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65216 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 1088 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 64447 1088 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 56746 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 8773 56746 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8773 56754 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60061 5474 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8277 57258 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39597 9554 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 443 65092 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 183 65096 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6831 58448 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31643 33888 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 8] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 187 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 187 65348 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60061 5218 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6827 58708 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9029 54434 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2235 63300 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6331 59204 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31403 34132 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9029 54434 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9029 54434 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55743 9792 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58303 7232 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60351 5184 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 56255 9280 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39871 25664 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31679 33856 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33095 26160 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 263 65216 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9051 56484 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 11099 54436 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 1088 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 64447 1088 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 57258 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 8261 57258 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8261 57266 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39085 1874 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55469 10066 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 443 65092 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 695 64584 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6319 58960 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24967 40560 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 8] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 187 w = true
                    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 187 65348 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57477 5746 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 699 64836 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9029 54434 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2747 62788 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6843 58692 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30891 34644 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9029 54434 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9029 54434 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55743 9792 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58303 7232 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60351 5184 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 56255 9280 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39871 25664 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31679 33856 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31051 34484 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39113 25632 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63721 1558 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 443 58884 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8775 1048 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6571 58900 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 379 59012 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47337 18196 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39423 26112 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58279 3088 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58277 5136 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39935 25600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48127 17408 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 443 58884 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57501 1056 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 41181 17440 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 30889 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39211 1748 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39211 1232 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39743 25792 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 1622 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39211 1748 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39743 25792 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 15167 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 15167 50368 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 42660 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 16731 42660 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64752 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 519 64736 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33733 25648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 773 64736 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16731 48804 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16731 48804 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 6] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 42148 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 17243 42148 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65248 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65248 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1088 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 64447 1088 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 42402 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 16965 42402 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16965 42426 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16965 42426 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 51869 9570 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16469 49066 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16965 44474 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16965 46498 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 43709 17730 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15275 50260 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25239 40040 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15023 50256 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25223 33888 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 8] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 15019 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 15019 50516 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8379 51012 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 52125 9314 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17221 42146 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31403 34132 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17221 42146 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47551 17984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25247 40032 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25255 37968 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17031 42048 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48063 17472 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31679 33856 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33221 26160 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65248 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17243 48292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 18779 46244 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1088 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 64447 1088 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 42402 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 16453 42402 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16453 44986 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16453 42930 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 49285 10098 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16453 42938 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16453 44978 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16453 49066 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47277 18258 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15275 50244 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25239 40040 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15023 50256 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25223 33888 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 8] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 15019 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 15019 50500 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8891 50500 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 49541 9842 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17221 42146 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30891 34644 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17221 42146 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47551 17984 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25247 40032 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25255 37968 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 17031 42048 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48063 17472 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31679 33856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55785 1558 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 379 59012 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16967 1048 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6507 59028 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 379 59012 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55529 1814 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47615 17920 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29351 3088 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58021 5136 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39935 25600 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48127 17408 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 379 59012 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22939 9248 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 30889 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47403 18132 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47403 17616 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47935 17600 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 1622 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47403 18132 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 47935 17600 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39069 25632 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 30889 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63787 1748 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63533 1232 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 1622 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63533 1744 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63913 1622 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 7] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 30761 w = true
    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30761 34512 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31019 34516 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30767 34512 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 30889 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6415 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6415 59088 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39625 25648 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39561 25648 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 25648 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1220 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 64315 1220 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24631 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24633 40132 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24633 40132 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30777 33988 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6447 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6447 59088 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64137 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14415 50864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64137 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14377 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 50900 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55945 9264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22607 42672 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22669 42544 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55945 9248 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22669 42544 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39433 25648 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6415 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6415 59088 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39625 25648 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39561 25648 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39565 25648 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 33988 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31547 33988 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24761 40006 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24761 37958 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6185 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6185 59094 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6443 59092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6189 59088 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64137 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6441 59092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64137 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14377 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 50900 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55945 9264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22859 42676 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22923 42548 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 55945 9248 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22923 42548 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39179 26164 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 34390 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6415 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6415 59088 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6475 59060 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6603 58932 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 25648 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 33988 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31547 33988 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31401 33878 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24631 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25273 40006 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 27321 37958 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24629 40648 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6185 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6185 59094 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6443 59092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6189 59088 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6441 59094 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 42676 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 22859 42676 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50902 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50902 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 50902 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50902 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50902 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39433 25648 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31017 34512 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 30889 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6415 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6415 59088 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6475 59060 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6603 58932 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 263 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 263 65272 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58582 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58614 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 71 65200 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 133 65072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58566 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 11] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 9 w = true
            · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 9 65526 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 267 65268 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 13 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25129 40022 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 331 65204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 395 65076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 265 65270 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 521 64742 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 793 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 795 64740 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2069 63208 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2455 63016 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2069 63208 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6165 59080 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25113 40038 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25113 40038 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33051 7396 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4617 60630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25097 35926 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25129 35926 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33035 27828 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 58834 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 6669 58834 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30885 34138 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6669 58866 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30885 34650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 28837 36178 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 38722 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 26813 38722 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64994 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64978 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25253 38226 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 645 64850 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 24765 40770 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25221 38242 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25125 38234 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58566 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58566 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58566 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 259 65268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 323 65204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 387 65076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 257 65270 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 263 w = true
            · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 263 65272 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33878 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 793 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 795 64740 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64930 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 29 64930 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31277 34258 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29 64962 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39577 9318 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2585 62692 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4121 58596 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31257 34020 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31257 33894 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64025 1126 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 71 65200 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 133 65072 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33990 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25145 40006 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25145 40006 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6447 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6447 59088 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 1072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 50864 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 569 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 1056 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 14377 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 34512 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50372 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 10297 54468 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16455 42672 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 50372 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14889 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16517 42552 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16517 42552 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33990 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 263 w = true
            · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 263 65272 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33878 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 11] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 37966 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 27441 37966 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9 65526 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 793 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 64866 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 157 64866 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64930 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30893 34642 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2451 63016 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2577 62694 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6673 58598 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31249 34022 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31249 34028 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39187 1772 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 395 65076 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 265 65270 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 521 64758 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25097 37990 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25097 40038 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 71 65200 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 133 65072 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33862 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25145 40006 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 27185 37958 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6447 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6447 59088 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 1072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 50864 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 569 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 1056 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 14369 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14369 34512 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14627 50372 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 10289 54470 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16455 46768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14625 34512 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14889 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16517 48680 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16517 48680 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33862 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 263 w = true
            · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 263 65272 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33878 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 793 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 795 64740 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 62818 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 2205 62818 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30885 34138 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2077 62882 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 30885 34650 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29 64930 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39569 9318 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2585 62694 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4121 58598 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31257 33894 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31249 33894 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64017 1126 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 71 65200 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 133 65072 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33862 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25145 40262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25145 37958 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 6447 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6447 59088 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 1072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 50864 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 569 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 1056 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 12321 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 12321 34512 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12579 52436 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12337 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16455 44728 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12577 34512 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14889 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16517 48680 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14369 34512 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16517 48680 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 33862 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57905 7372 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6447 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6447 59088 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31241 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14415 50864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31241 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14377 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 50900 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23049 9264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22607 42672 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22669 42544 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23049 9248 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22669 42544 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39053 26160 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 1232 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 34390 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6415 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6415 59088 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6475 59060 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6603 58932 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 33988 w = true
          · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31547 33988 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58582 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58614 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 11] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 9 w = true
            · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 9 65526 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 267 65268 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 13 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25387 40148 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 331 65204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 395 65076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 265 65270 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 521 64742 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 793 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 795 64740 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2069 63208 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 665 64614 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2069 63208 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6165 59080 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25241 40038 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25241 40038 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33305 31910 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4617 60630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25225 35926 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25257 35926 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33289 31910 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 58834 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 6669 58834 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61605 3930 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6669 58866 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63653 1882 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61605 3922 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 4] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 5954 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 59581 5954 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64994 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 517 64978 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25253 38226 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 645 64850 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57533 8002 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25221 38242 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25253 38234 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 57893 5586 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58566 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6665 58566 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([2, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 259 65268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40140 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25265 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 323 65204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 387 65076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 257 65270 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25137 40140 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 33988 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31547 33988 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 34004 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 793 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 795 64740 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 64962 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 29 64962 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31277 34258 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29 64994 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63661 1874 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 665 64614 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2585 62692 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4121 58596 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31257 34020 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31385 33894 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64153 1126 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31273 34244 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25273 40006 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25273 40006 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 7736 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 57799 7736 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 569 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 827 64708 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6189 59088 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 697 64582 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 825 64708 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8761 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 8761 56518 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50372 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15017 50246 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 50372 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16519 42552 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14377 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16519 42552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 33988 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31547 33988 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31401 33878 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([4, 11] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 37966 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 27569 37966 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 9 65526 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 793 w = true
                · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 64866 w = true
                  · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 669 64866 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31405 34130 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64930 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63661 1874 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 665 64870 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2387 63148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6483 59052 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31377 33894 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31377 33902 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64145 1134 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 395 65076 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 265 65270 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 521 64758 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25225 37990 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25225 40038 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25273 40006 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 27321 37958 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 7736 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 57799 7736 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 569 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 827 64708 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6189 59088 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 697 64582 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 825 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8761 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 8761 56518 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14627 50372 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15017 50246 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14625 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16519 42544 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14369 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14369 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16519 42544 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 33988 w = true
            · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 31547 33988 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 7 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31401 33878 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 793 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 793 64742 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 795 64740 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([0, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 62882 w = true
                · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 2077 62882 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64938 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31401 34130 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2077 62946 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 61605 3930 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 29 64930 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 859 64676 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 665 64614 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2585 62694 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 4121 58598 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31385 33894 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31377 33894 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64145 1126 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25273 40006 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 27321 37958 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 7736 w = true
              · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 57799 7736 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 569 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 827 64708 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6189 59088 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 697 64582 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 825 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 57000 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 8761 w = true
              · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 8761 56518 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12579 52436 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 15017 50246 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12577 52438 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16519 44600 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14369 50374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 12321 52438 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16519 44600 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25265 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 25265 40014 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 33027 1756 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6185 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6185 59094 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6443 59092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6189 59088 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31241 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6441 59092 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31241 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14667 50868 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14377 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 50900 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14635 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23049 9264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22859 42676 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 50900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22923 42548 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 23049 9248 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22923 42548 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39307 26164 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 39903 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 39903 25632 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1094 w = true
        · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 64169 1094 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64169 1110 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64153 1126 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 199 65072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58009 7270 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60057 5222 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6447 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6447 59088 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 50872 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6697 42180 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48095 17440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8263 50872 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 6447 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6447 59088 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16455 1072 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 50340 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6697 50372 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64479 1056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 48095 17440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8539 50340 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 32773 25632 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([3, 9] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 1094 w = true
        · exact PEqualNP.Outside.L_lib_30010.FB hN hE hwM hwlt 64169 1094 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 5 65264 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64169 1110 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 60057 5222 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 199 65072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 261 65264 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58009 7270 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 58009 5222 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 49817 9318 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14377 w = true
          · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 14377 34512 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14383 50896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14381 50896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8249 50374 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16455 42680 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14633 34512 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 14889 50372 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 56287 9248 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16519 42552 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 32901 25632 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 30889 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63787 1748 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64041 1232 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 34390 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63787 1748 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 7] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 31551 w = true
    · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 31551 33984 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([5, 10] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 25 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 25 33984 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 535 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 599 64672 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 727 64544 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 789 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 533 64736 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 2581 62688 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 6173 58560 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6975 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 6975 58560 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8287 50336 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8287 50336 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8287 50336 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 8287 50336 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([6, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 15167 w = true
        · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 15167 50368 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16479 42144 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 22687 42016 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 16543 42016 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 39069 25632 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30010.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30010.ex ([1, 15] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 30889 w = true
      · exact PEqualNP.Outside.L_lib_30010.FA hN hE hwM hwlt 30889 34390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63787 1748 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63533 1232 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 31145 1622 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 63533 1744 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30010.F hN (PEqualNP.Outside.L_lib_30010.C hwM hE) 64319 1216 (by decide +kernel)
