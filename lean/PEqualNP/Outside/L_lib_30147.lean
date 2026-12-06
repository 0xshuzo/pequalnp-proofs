import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30147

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

end PEqualNP.Outside.L_lib_30147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30147 : (let N : List (List ℕ) := [[2, 4], [3, 7], [3, 11], [0, 15], [2, 5], [3, 6], [1, 2], [2, 14], [2, 9], [3, 10], [2, 3], [3, 12], [0, 13], [0, 3], [3, 8], [0, 2]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 16 → ∀ w ∈ ([[2, 4], [3, 7], [3, 11], [0, 15], [2, 5], [3, 6], [1, 2], [2, 14], [2, 9], [3, 10], [2, 3], [3, 12], [0, 13], [0, 3], [3, 8], [0, 2]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 65476 w = true
  · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 59 65476 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14470 16441 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 55620 w = true
    · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 59 55620 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6278 16441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 32778 w = true
      · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 57400 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 57400 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32874 30996 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 130 w = true
        · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33002 30996 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1922 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 16370 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14322 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33514 30997 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34026 30997 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14578 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 12530 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 58168 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33290 30996 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33802 30996 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16772 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 247 65288 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4295 59448 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 12502 51240 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 51524 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 59 51524 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2279 61448 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 3718 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 3206 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10454 53288 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 57400 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 57400 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 4] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 11 w = true
      · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 11 65524 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 43 65492 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 107 65428 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 7] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([3, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 115 65420 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6166 57481 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 114 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 98 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 66 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6518 57993 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7766 57513 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7286 58249 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6258 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4210 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8306 16397 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 130 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 139 65396 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 139 65396 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1922 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2019 63516 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8178 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6130 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 34690 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 34690 16441 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 59192 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34802 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34786 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34754 16441 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 40946 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 38898 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 42994 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14591 50944 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 747 64788 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1259 63764 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32963 30996 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 38998 25513 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6390 58121 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 523 64884 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1035 63860 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16772 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32778 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32874 22805 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 130 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33002 22804 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1922 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8178 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6130 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33514 22804 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34026 22804 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 214 65321 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 246 65289 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2059 61812 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2059 61812 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 61300 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 4107 61300 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16772 w = true
          · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32778 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32842 16661 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 130 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47338 16661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1922 w = true
                · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8178 16397 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6130 16397 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47818 16661 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34026 22804 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 214 65321 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 246 65289 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32778 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32874 20756 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 130 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 35050 20756 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1922 w = true
                · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8178 16397 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6130 16397 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 45770 18709 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 46282 18709 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 62264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 62264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 62520 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4310 59432 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6251 57620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6390 57353 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6294 16393 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6390 57353 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 4] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 11 w = true
      · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 11 65524 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 43 65492 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 107 65428 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 7] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([3, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 115 65420 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6262 57481 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 114 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 98 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 66 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6502 57993 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7798 57481 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7270 58249 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6242 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4194 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8306 16397 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 130 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 139 65396 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 139 65396 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1922 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2019 63516 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8162 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6114 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 34690 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 34690 16441 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 59192 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34802 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34786 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34754 16441 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 40930 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 38882 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 42994 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14591 50944 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 747 64788 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1259 63764 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6370 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4322 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32899 31092 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47126 17321 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6374 58121 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 523 64884 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1035 63860 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16772 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32778 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32874 30996 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 130 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32906 22884 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1922 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8162 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6114 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33418 22884 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33930 22884 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6370 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4322 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33290 22884 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33802 22884 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 214 65321 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 246 65289 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2059 61812 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2059 61812 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 61300 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 4107 61300 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16772 w = true
          · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32778 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32842 16661 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 130 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47242 16757 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1922 w = true
                · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8162 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6114 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47754 16757 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33930 22884 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6370 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4322 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33290 22884 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33802 22884 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 214 65321 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 246 65289 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32778 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34922 28948 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 130 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32938 31060 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1922 w = true
                · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8162 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6114 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10226 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 45706 18805 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 46218 18805 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6370 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4322 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8434 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 62264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 62264 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 62520 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4326 59400 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6155 57716 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6374 57353 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6374 16393 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6374 57353 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6278 16441 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7814 16441 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7302 16441 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 13] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 55620 w = true
    · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 59 55620 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6278 16441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 32778 w = true
      · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 57400 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 57384 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32842 30997 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 130 w = true
        · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32906 31092 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1922 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 16354 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14306 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10210 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33418 31093 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33930 31093 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14562 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 12514 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8418 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 58152 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33290 31076 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33802 31076 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16772 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 247 65288 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4311 59432 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 12518 51208 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 51524 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 59 51524 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2295 61448 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 3718 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 3206 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10470 53256 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 57384 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 57384 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 4] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 11 w = true
      · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 11 65524 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6358 57385 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8267 55572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 7] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([3, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 115 65420 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6262 57481 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 114 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 98 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 66 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6486 57993 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7766 57513 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7254 58249 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6258 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4210 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8290 16397 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 130 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 139 65380 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 139 65380 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1922 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1987 63516 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 16354 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14306 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10210 49164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 34690 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 34690 16441 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6279 59192 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34802 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34786 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34754 16441 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 40946 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 38898 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 42978 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14591 50944 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 651 64868 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1163 63844 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8418 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32899 22900 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47206 17289 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6358 58153 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 523 64868 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1035 63844 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16772 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32778 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32842 22805 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 130 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32906 31076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1922 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 16354 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14306 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10210 49164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33418 31076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33930 31076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8418 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33290 31076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33802 31076 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 214 65321 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 246 65289 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2059 61796 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2059 61796 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 61284 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 4107 61284 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16772 w = true
          · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32778 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 199 65336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32842 16661 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 130 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47242 16757 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1922 w = true
                · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 16354 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14306 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10210 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47754 16757 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 48266 16757 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8418 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33290 31076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33802 31076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 214 65321 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 246 65289 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 32778 w = true
            · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2247 61496 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32874 20756 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 130 w = true
              · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32906 31076 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1922 w = true
                · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 16354 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14306 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10210 49164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 45706 18805 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 46218 18805 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6386 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4338 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8418 16397 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 62248 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 62248 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 62504 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4310 59432 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6155 57716 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2262 61481 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6358 57385 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6294 16393 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6358 57385 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([0, 2] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 32778 w = true
      · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 32778 32757 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 57400 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 57384 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32842 22789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 14] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([2, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 130 w = true
        · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 130 16397 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 243 65292 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32906 22884 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 242 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 226 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 194 16397 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1922 w = true
          · exact PEqualNP.Outside.L_lib_30147.FA hN hE hwM hwlt 1922 49164 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2035 63500 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2034 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2018 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1986 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8162 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6114 16397 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10210 49164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 47359 18176 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 14463 51072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 33530 22789 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 34042 22789 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6370 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4322 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 8418 16397 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32898 16397 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 58152 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 58152 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6343 58424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16772 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 48763 16772 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 134 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 215 65320 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 247 65288 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 198 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1670 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 1158 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 4311 59432 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 12487 51256 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 32902 16441 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30147.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30147.ex ([3, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 51524 w = true
        · exact PEqualNP.Outside.L_lib_30147.FB hN hE hwM hwlt 59 51524 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2263 61480 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2295 61448 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 2182 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 3718 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 3206 16441 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 10439 53304 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 57384 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6359 57384 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 6278 16441 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7814 16441 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30147.F hN (PEqualNP.Outside.L_lib_30147.C hwM hE) 7302 16441 (by decide +kernel)
