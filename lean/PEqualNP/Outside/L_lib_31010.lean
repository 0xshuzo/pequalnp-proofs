import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31010

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem X {M N : List (List ℕ)} {n v : ℕ} (K : List ℕ)
    (hv : (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) (hK : K.toFinset.card < 3) :
    ∃ w, w ∈ M.getD v [] ∧ w ∉ K ∧ w < n ∧ w ≠ v := by
  obtain ⟨w, hw, hk⟩ := ex K (M.getD v []) (by omega)
  exact ⟨w, hw, hk, hv.2.1 w hw⟩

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

end PEqualNP.Outside.L_lib_31010

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_31010 in
theorem PEqualNP.Outside.L_lib_31010 : (let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 7], [22, 23], [26, 27], [29, 30], [31, 32], [0, 33], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18, 19], [5, 6, 19, 20], [5, 6, 20, 21], [5, 6, 21], [5, 6], [7, 8, 23, 24], [7, 8, 24, 25], [7, 8, 25], [7, 8], [8, 9, 27, 28], [8, 9, 28], [8, 9], [9, 10, 30], [9, 10], [0, 10, 32], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 34 → ∀ w ∈ ([[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 7], [22, 23], [26, 27], [29, 30], [31, 32], [0, 33], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18, 19], [5, 6, 19, 20], [5, 6, 20, 21], [5, 6, 21], [5, 6], [7, 8, 23, 24], [7, 8, 24, 25], [7, 8, 25], [7, 8], [8, 9, 27, 28], [8, 9, 28], [8, 9], [9, 10, 30], [9, 10], [0, 10, 32], [0, 10], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [8, 9] (hM 28 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 335638698 w = true
  · exact FA hN hE m l 335638698 541494613 a0 (by decide +kernel)
  by_cases a1 : Nat.testBit 469958816 w = true
  · exact FB hN hE m l 2688838491 469958816 a1 (by decide +kernel)
  by_cases a2 : Nat.testBit 8925573290 w = true
  · exact FA hN hE m l 8925573290 541494613 a2 (by decide +kernel)
  by_cases a3 : Nat.testBit 335636650 w = true
  · exact FA hN hE m l 335636650 541496661 a3 (by decide +kernel)
  by_cases a4 : Nat.testBit 8925574314 w = true
  · exact FA hN hE m l 8925574314 2688977749 a4 (by decide +kernel)
  by_cases a5 : Nat.testBit 13220541610 w = true
  · exact FA hN hE m l 13220541610 2688977749 a5 (by decide +kernel)
  by_cases a6 : Nat.testBit 11073057962 w = true
  · exact FA hN hE m l 11073057962 4836461397 a6 (by decide +kernel)
  by_cases a7 : Nat.testBit 335650984 w = true
  · exact FA hN hE m l 335650984 2688961365 a7 (by decide +kernel)
  by_cases a8 : Nat.testBit 336158888 w = true
  · exact FA hN hE m l 336158888 2688977749 a8 (by decide +kernel)
  by_cases a9 : Nat.testBit 336683176 w = true
  · exact FA hN hE m l 336683176 2688977749 a9 (by decide +kernel)
  by_cases a10 : Nat.testBit 337731752 w = true
  · exact FA hN hE m l 337731752 2688977749 a10 (by decide +kernel)
  by_cases a11 : Nat.testBit 339828904 w = true
  · exact FA hN hE m l 339828904 2693172053 a11 (by decide +kernel)
  by_cases a12 : Nat.testBit 344023208 w = true
  · exact FA hN hE m l 344023208 2688977749 a12 (by decide +kernel)
  by_cases a13 : Nat.testBit 352411816 w = true
  · exact FA hN hE m l 352411816 2688977749 a13 (by decide +kernel)
  by_cases a14 : Nat.testBit 369189032 w = true
  · exact FA hN hE m l 369189032 2688977749 a14 (by decide +kernel)
  by_cases a15 : Nat.testBit 9462441130 w = true
  · exact FA hN hE m l 9462441130 3225848661 a15 (by decide +kernel)
  by_cases a16 : Nat.testBit 12146795690 w = true
  · exact FA hN hE m l 12146795690 4836461397 a16 (by decide +kernel)
  by_cases a17 : Nat.testBit 335896744 w = true
  · exact FA hN hE m l 335896744 2688715605 a17 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 10] (hM 32 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 8254292816 w = true
    · exact FB hN hE m l 335641775 8254292816 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 4362171050 w = true
    · exact FA hN hE m l 4362171050 541494613 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 4630606506 w = true
    · exact FA hN hE m l 4630606506 541494613 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 4970679124 w = true
    · exact FB hN hE m l 11073057963 4970679124 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 12952105642 w = true
    · exact FA hN hE m l 12952105642 541494613 a4 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 12 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 16844234577 w = true
    · exact FB hN hE m l 335634606 16844234577 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 2214687401 w = true
    · exact FA hN hE m l 2214687401 9131429206 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 2483108521 w = true
    · exact FA hN hE m l 2483108521 14159889750 a2 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 4] (hM 15 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 9265384773 w = true
    · exact FB hN hE m l 335896760 9265384773 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 43014 w = true
    · exact FA hN hE m l 43014 470171824 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 59398 w = true
    · exact FA hN hE m l 59398 470155440 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 45060 w = true
    · exact FA hN hE m l 45060 335937712 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 2688854855 w = true
    · exact FA hN hE m l 2688854855 335675568 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 2689116997 w = true
    · exact FA hN hE m l 2689116997 335954104 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 2689641285 w = true
    · exact FA hN hE m l 2689641285 335954104 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 2690689861 w = true
    · exact FA hN hE m l 2690689861 335954104 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 2692786949 w = true
    · exact FA hN hE m l 2692786949 335954104 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 2701175557 w = true
    · exact FA hN hE m l 2701175557 335954104 a9 (by decide +kernel)
    by_cases a10 : Nat.testBit 2717952773 w = true
    · exact FA hN hE m l 2717952773 335954104 a10 (by decide +kernel)
    by_cases a11 : Nat.testBit 3221268997 w = true
    · exact FA hN hE m l 3221268997 335954104 a11 (by decide +kernel)
    by_cases a12 : Nat.testBit 2214636037 w = true
    · exact FA hN hE m l 2214636037 407519448 a12 (by decide +kernel)
    by_cases a13 : Nat.testBit 6442494469 w = true
    · exact FA hN hE m l 6442494469 340148440 a13 (by decide +kernel)
    by_cases a14 : Nat.testBit 2214824613 w = true
    · exact FB hN hE m l 13694690650 2214824613 a14 (by decide +kernel)
    by_cases a15 : Nat.testBit 2617430693 w = true
    · exact FB hN hE m l 9131339098 2617430693 a15 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [6, 7] (hM 5 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 90152 w = true
    · exact FA hN hE m l 90152 17179772886 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 90154 w = true
    · exact FA hN hE m l 90154 17179774933 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 94250 w = true
    · exact FA hN hE m l 94250 17179774933 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 92202 w = true
    · exact FA hN hE m l 92202 17179776981 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 106536 w = true
    · exact FA hN hE m l 106536 17179758551 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 352296 w = true
    · exact FA hN hE m l 352296 17179512791 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 860200 w = true
    · exact FA hN hE m l 860200 17178972119 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 1384488 w = true
    · exact FA hN hE m l 1384488 17178447831 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 2433064 w = true
    · exact FA hN hE m l 2433064 17177399255 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 335928 w = true
    · exact FA hN hE m l 335928 339869888 a9 (by decide +kernel)
    by_cases a10 : Nat.testBit 8590026794 w = true
    · exact FA hN hE m l 8590026794 340164820 a10 (by decide +kernel)
    by_cases a11 : Nat.testBit 92204 w = true
    · exact FA hN hE m l 92204 340164816 a11 (by decide +kernel)
    by_cases a12 : Nat.testBit 92203 w = true
    · exact FA hN hE m l 92203 340164820 a12 (by decide +kernel)
    by_cases a13 : Nat.testBit 3224971819 w = true
    · exact FA hN hE m l 3224971819 340185300 a13 (by decide +kernel)
    by_cases a14 : Nat.testBit 3292080683 w = true
    · exact FA hN hE m l 3292080683 407294164 a14 (by decide +kernel)
    by_cases a15 : Nat.testBit 3359189547 w = true
    · exact FA hN hE m l 3359189547 340185300 a15 (by decide +kernel)
    by_cases a16 : Nat.testBit 3283692331 w = true
    · exact FA hN hE m l 3283692331 340185300 a16 (by decide +kernel)
    by_cases a17 : Nat.testBit 3296275243 w = true
    · exact FA hN hE m l 3296275243 428265684 a17 (by decide +kernel)
    by_cases a18 : Nat.testBit 3761842731 w = true
    · exact FA hN hE m l 3761842731 340185300 a18 (by decide +kernel)
    by_cases a19 : Nat.testBit 6446197291 w = true
    · exact FA hN hE m l 6446197291 340185300 a19 (by decide +kernel)
    by_cases a20 : Nat.testBit 9457708330 w = true
    · exact FA hN hE m l 9457708330 2219234005 a20 (by decide +kernel)
    by_cases a21 : Nat.testBit 131104 w = true
    · exact FB hN hE m l 17179738079 131104 a21 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | exact (a18 (by decide)).elim | exact (a19 (by decide)).elim | exact (a20 (by decide)).elim | exact (a21 (by decide)).elim | skip
