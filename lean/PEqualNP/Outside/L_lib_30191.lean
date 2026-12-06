import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30191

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

end PEqualNP.Outside.L_lib_30191

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30191 : (let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 15 → ∀ w ∈ ([[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 31786 w = true
  · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 981 31786 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 19466 w = true
    · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13301 19466 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13236 19467 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 1009 w = true
      · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 1009 31758 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 80 w = true
        · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32687 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 32681 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 32681 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16390 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16377 16390 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13241 19526 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32646 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 852 31915 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16390 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16377 16390 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2040 30727 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 28710 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13241 19526 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16518 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16902 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1017 31750 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 18438 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 28678 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 24582 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16390 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16377 16390 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3064 28679 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 28710 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13241 19526 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 16518 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 16646 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 16902 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1017 31750 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1017 31750 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 28678 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 24582 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4208 27662 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8304 19853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16394 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 16523 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2033 30734 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2001 30766 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12340 16522 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12340 17162 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2033 30734 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2033 30734 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2033 30734 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 17418 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 17419 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3057 29710 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3025 29742 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12340 17546 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12340 18186 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3057 29710 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3057 29710 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5105 27662 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9201 19470 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12340 17281 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13237 19530 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12340 19594 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12340 20234 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12789 19978 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 19498 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13269 19498 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 437 32330 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 52 32715 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 48 32719 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 32267 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 32267 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 820 31883 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9012 23755 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5045 w = true
      · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 5045 27722 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9173 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9173 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9173 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9173 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 469 24106 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 19466 w = true
    · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13301 19466 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 19595 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12336 19853 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13237 19530 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12336 19594 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12336 20234 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12789 19978 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 19498 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13269 19498 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 437 32330 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 52 32715 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 48 32719 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 32267 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 308 32395 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 564 31883 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8240 23626 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5045 w = true
      · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 5045 27722 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9173 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 469 24106 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 853 w = true
      · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 853 31914 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 22 31785 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 22 16481 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 22 31785 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 22 31785 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 22 31785 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 22 31785 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 22 16385 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 16390 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 24 16390 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 28838 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 16454 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 16518 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 16646 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 16902 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 31910 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 30886 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 28806 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 24710 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 276 32426 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 788 31914 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 16394 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1044 31659 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 31662 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 28842 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16522 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 17162 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 30890 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 28810 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 24714 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 17418 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2068 30635 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 30638 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 29866 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 17546 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 18186 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 29834 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 25738 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12692 19563 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12692 19563 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 19466 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13301 19466 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 19979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 853 w = true
        · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 853 31914 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12466 w = true
          · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12466 19469 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 16899 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15485 17282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 861 31906 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1885 30882 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16381 16386 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 113 32654 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17286 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 19973 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1113 31654 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13361 16838 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 19973 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31622 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31622 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31622 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17286 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 19973 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2137 29606 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14385 16838 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 19973 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 18949 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2169 29574 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2169 29574 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4209 28558 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8305 20366 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12470 16385 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13237 19530 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 23594 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 9173 23594 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 13173 w = true
          · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 13173 19594 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 16386 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 16899 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 17286 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 80 w = true
                · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 19594 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 114 32653 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 210 32557 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 372 32394 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 628 31882 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31623 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2160 29575 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 19594 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 19594 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 89 32678 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4153 28614 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3933 28834 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16253 16514 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15485 17282 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13181 19586 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14205 18562 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3965 28802 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8061 24706 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 16394 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13236 16395 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1109 31658 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5173 27594 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 17418 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 17931 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2133 30634 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 6197 26570 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12470 16385 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4148 28554 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4144 19594 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 13173 w = true
          · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 13173 19594 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 16386 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4532 25091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 17286 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 80 w = true
                · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 19594 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 114 32653 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 210 32557 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 372 32394 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 628 31882 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31623 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2160 29575 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 19594 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 19594 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 89 32678 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12345 17350 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 121 32646 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 93 32674 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16253 16514 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15485 17282 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13181 19586 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14205 18562 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 125 32642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8061 24706 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 16394 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5556 25099 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1109 31658 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5556 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1137 31630 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 17418 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 6580 26123 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2133 30634 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 6580 25675 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2161 30606 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4278 16385 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4404 28298 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 24106 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12405 w = true
        · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12405 20362 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12466 w = true
          · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12466 19725 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 16387 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15485 17282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12413 20354 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13437 19330 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16381 16386 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 341 32426 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 597 31914 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17286 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 20229 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1113 31654 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 19781 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 19717 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31622 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31622 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31622 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17286 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 20229 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2137 29606 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 18757 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 19717 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12474 18693 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2169 29574 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2169 29574 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12470 16385 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12789 19978 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 19498 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13269 19498 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 437 32330 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 52 32715 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 48 31882 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 32267 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 437 32330 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 820 31882 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8629 23626 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 5045 w = true
        · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 5045 27722 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 469 24106 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 5] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 19466 w = true
    · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13301 19466 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 19979 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 80 w = true
      · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32554 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 32681 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 86 32681 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13104 19471 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 19470 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 84 32682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16386 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32675 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32646 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32678 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32673 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 90 32673 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13240 16454 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13232 19471 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 19470 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32674 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 596 31787 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16394 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1108 31531 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29482 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31530 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 25354 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 17418 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2164 30475 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2160 30478 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 30506 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 17546 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 18186 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 30474 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 26378 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4208 28430 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8304 19853 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13237 19530 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 20106 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 23594 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 9173 23594 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 19498 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13269 19498 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17418 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 17995 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32649 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 945 29774 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 17313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 17422 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32678 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 32641 w = true
                  · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 124 32641 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 953 29766 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 953 29766 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32673 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5105 17422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32654 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29482 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2160 30093 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31913 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 86 31913 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12533 20234 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12533 20234 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12533 20234 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 689 w = true
                · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 689 32078 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 17089 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 17025 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32678 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 917 31850 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 30506 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 25706 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13204 17515 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 12533 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 185 32582 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 19722 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13045 19722 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12592 16454 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12592 16454 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 19786 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12720 16454 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4853 27914 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32654 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29482 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 30506 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 17611 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32687 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31913 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 86 31913 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 241 32526 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 16577 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 689 w = true
                · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 689 32078 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 17089 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 118 32649 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 17025 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32678 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 917 31850 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 18186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 27754 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13204 19563 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 31905 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 94 31905 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 185 32582 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 12592 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12592 16454 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12720 16454 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13616 16454 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14640 16454 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32654 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29482 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 18186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4212 26378 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12404 18186 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 437 30282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7093 25674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 52 32715 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 48 20234 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12405 w = true
          · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12405 20362 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 178 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 178 32589 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 28675 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15485 17282 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12413 20354 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13437 19330 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 3197 29570 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7293 25474 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16381 16386 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 341 19626 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4693 19626 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 17286 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1113 31014 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32581 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 17286 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2137 28966 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32581 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 182 16385 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17418 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 30219 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32649 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 945 29774 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 17313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 9201 17422 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 32641 w = true
                  · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 126 32641 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 824 28871 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 824 29767 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 94 32673 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 17422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31407 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 30255 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 12533 w = true
              · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32229 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2324 29803 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 26218 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12564 18155 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 12533 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4281 25158 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 19722 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13045 19722 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 440 28743 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 19786 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4853 27914 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31407 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2516 30251 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 308 30347 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32687 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31905 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 350 31905 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 241 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 308 16577 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32229 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 18186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 28266 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12693 20074 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 241 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 241 32526 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4281 25158 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 17674 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15093 17674 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 440 28743 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4789 27978 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31407 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 18186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 28589 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12404 18186 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 30219 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7093 25674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12757 20010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17418 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12724 17995 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32649 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5041 25678 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5105 17422 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 32641 w = true
                  · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 126 32641 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5049 25670 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5049 25670 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 94 32673 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5105 17422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 596 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1140 31499 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1108 31530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2160 30478 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 12533 w = true
              · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 31913 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 31905 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32197 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 30125 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 27754 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12692 17514 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 12533 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4281 24646 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 19722 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13045 19722 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4537 24646 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 19786 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4853 27914 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 596 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1140 31499 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1108 31530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2132 30506 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12596 18122 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32687 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31905 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 90 31905 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 241 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 241 32522 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32197 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 18186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 27754 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12692 19562 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 241 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 241 32526 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4281 24646 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 17674 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15093 17674 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4537 24646 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4789 27978 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 596 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1140 31499 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1108 31530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 29450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 18186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4208 28430 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8660 23595 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8629 21578 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7093 25674 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4148 28426 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4144 20234 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12405 w = true
        · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12405 20362 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4274 w = true
          · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 4274 28493 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4532 24579 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15485 17282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12413 20354 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13437 19330 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7293 25474 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16381 16386 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 341 23722 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 597 23722 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17286 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4282 28421 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1113 31526 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4282 28485 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4282 28421 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31494 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31494 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1145 31494 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17286 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4282 27397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2137 29478 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4282 27461 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4282 28421 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4282 27397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2169 29446 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2169 29446 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4278 16385 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 19498 w = true
        · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13269 19498 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17418 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4532 26187 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32649 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 945 29774 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 17313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 17422 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32678 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 32641 w = true
                  · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 124 32641 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 953 29766 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 953 29766 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32673 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5073 17422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32654 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2160 30093 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31913 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 86 31913 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12533 20234 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12533 20234 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12533 20234 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 689 32078 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 32681 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32678 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 917 31850 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 30637 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 25706 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8468 18091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 12533 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 185 32582 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 19722 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13045 19722 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 441 28742 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 19786 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8949 23818 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4853 27914 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32654 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2132 30506 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4404 25803 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32687 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31913 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 86 31913 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 241 32526 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4404 16577 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 689 32078 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 32681 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32650 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 88 32678 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 917 31850 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 18186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4501 27754 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8980 19627 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 31905 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 94 31905 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 185 32582 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 17674 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15093 17674 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 441 28742 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 693 32074 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32654 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 18186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4564 27691 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12756 19499 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 437 30282 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7093 25674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 52 32715 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 48 20234 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12405 w = true
          · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12405 20362 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 178 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 178 32589 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 28675 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15485 17282 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12413 20354 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13437 19330 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 125 32642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7293 25474 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16381 16386 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12629 19626 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12885 19626 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 17286 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1113 31014 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32581 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 17286 w = true
            · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15481 17286 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2137 28966 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32581 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 186 32517 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 182 16385 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17418 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 30219 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32649 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 945 29774 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 17313 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 17422 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 32641 w = true
                  · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 126 32641 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 824 28871 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 824 29767 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 94 32673 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 17422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31407 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 30255 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 12533 w = true
              · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32229 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2324 29803 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4372 26347 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12564 18155 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 12533 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12473 16710 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 19722 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13045 19722 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 440 28743 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 19786 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8949 23818 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4853 27914 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31407 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2516 30251 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 308 30347 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32687 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31905 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 350 31905 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 342 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 241 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 308 16577 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 721 32046 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32229 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 18186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4372 28395 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12564 20203 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 241 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 241 32526 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12473 16454 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 17674 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15093 17674 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 440 28743 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 17738 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 604 32161 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 980 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 31407 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1492 31275 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 18186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 28589 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12404 18186 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 30219 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7093 25674 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12757 20010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([4, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 17418 w = true
          · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15349 17418 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4532 26123 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 32649 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4912 25615 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1009 17422 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 32641 w = true
                  · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 126 32641 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5048 25671 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 5040 25615 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 94 32673 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 13297 17422 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 596 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1140 31499 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1108 31530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2160 30478 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 20234 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 12533 w = true
              · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 31913 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 31905 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32197 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 30125 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4500 27691 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12693 19562 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 12533 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 12533 20234 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12473 16454 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 19722 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13045 19722 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4408 25285 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 19786 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8949 23818 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4853 27914 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 596 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1140 31499 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1108 31530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2132 30506 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4176 20234 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 20234 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15285 17482 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4404 26251 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([0, 14] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 80 w = true
            · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 80 32687 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31905 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 90 31905 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 86 31913 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 241 32522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4404 16577 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32649 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 118 32649 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32673 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 753 32014 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 116 32651 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16386 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16381 16386 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32643 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32646 w = true
                · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 120 32646 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 120 32647 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 90 32677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 405 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 18 32749 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 20 32747 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 24 32743 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32362 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 404 32299 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 538 32197 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1040 16454 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2064 18186 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4500 27691 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12693 19562 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                    by_cases hwA : Nat.testBit 241 w = true
                    · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 241 32526 hwA (by decide +kernel)
                    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 245 32522 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12473 16454 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      by_cases hwA : Nat.testBit 17674 w = true
                      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 15093 17674 hwA (by decide +kernel)
                      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4408 25285 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 725 32042 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12981 17738 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 636 32129 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 757 32010 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
                    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 348 31905 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 92 32674 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16317 16450 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15869 16898 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 124 32642 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8125 24642 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 112 32655 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 468 32299 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 596 31787 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([4, 10] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16394 w = true
              · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 16373 16394 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1140 31499 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1108 31530 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 16309 16458 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 16522 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 17162 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 15861 16906 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1104 19210 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 1136 31502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8117 24650 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 2128 18186 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 4208 28430 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8272 24493 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 14837 17930 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8628 21578 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 7093 25674 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 24106 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 12789 19978 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 12] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 19498 w = true
      · exact PEqualNP.Outside.L_lib_30191.FB hN hE hwM hwlt 13269 19498 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 437 32330 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 52 32715 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 48 32522 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 32267 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 436 32267 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 564 31755 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8629 23626 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30191.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30191.ex ([6, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 5045 w = true
      · exact PEqualNP.Outside.L_lib_30191.FA hN hE hwM hwlt 5045 27722 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 8661 23594 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 469 24106 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30191.F hN (PEqualNP.Outside.L_lib_30191.C hwM hE) 469 32298 (by decide +kernel)
