import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30986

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

end PEqualNP.Outside.L_lib_30986

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30986 in
theorem PEqualNP.Outside.L_lib_30986 : (let N : List (List ℕ) := [[1, 2], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 10], [18, 19], [20, 21], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10, 19], [0, 10], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 24 → ∀ w ∈ ([[1, 2], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 10], [18, 19], [20, 21], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10, 19], [0, 10], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 15 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 373397 w = true
  · exact FA hN hE m l 373397 16403818 a0 (by decide +kernel)
  by_cases a1 : Nat.testBit 15245333 w = true
  · exact FB hN hE m l 1265130 15245333 a1 (by decide +kernel)
  by_cases a2 : Nat.testBit 371349 w = true
  · exact FA hN hE m l 371349 16405866 a2 (by decide +kernel)
  by_cases a3 : Nat.testBit 1421973 w = true
  · exact FA hN hE m l 1421973 15355242 a3 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 23 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 13960832 w = true
    · exact FA hN hE m l 13960832 2664471 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 14091904 w = true
    · exact FA hN hE m l 14091904 2664471 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 13960864 w = true
    · exact FA hN hE m l 13960864 2664471 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 13977248 w = true
    · exact FA hN hE m l 13977248 2664471 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 13960896 w = true
    · exact FA hN hE m l 13960896 2664471 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 13979304 w = true
    · exact FA hN hE m l 13979304 2666519 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 13981352 w = true
    · exact FA hN hE m l 13981352 2664471 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 14485120 w = true
    · exact FA hN hE m l 14485120 2140183 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 13961088 w = true
    · exact FA hN hE m l 13961088 2664471 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 10485760 w = true
    · exact FB hN hE m l 6291455 10485760 a9 (by decide +kernel)
    by_cases a10 : Nat.testBit 10650944 w = true
    · exact FB hN hE m l 6126271 10650944 a10 (by decide +kernel)
    by_cases a11 : Nat.testBit 16426324 w = true
    · exact FB hN hE m l 346795 16426324 a11 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [2, 3] (hM 12 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 1250754 w = true
    · exact FA hN hE m l 1250754 15255581 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 16260098 w = true
    · exact FB hN hE m l 484341 16260098 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 1250786 w = true
    · exact FA hN hE m l 1250786 15255581 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 1267170 w = true
    · exact FA hN hE m l 1267170 15239197 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 16424274 w = true
    · exact FB hN hE m l 352941 16424274 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 1512898 w = true
    · exact FA hN hE m l 1512898 15239197 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 1513410 w = true
    · exact FA hN hE m l 1513410 15239197 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 16432466 w = true
    · exact FB hN hE m l 344749 16432466 a7 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 23 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 13979304 w = true
      · exact FA hN hE m l 13979304 2625539 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 14110376 w = true
      · exact FA hN hE m l 14110376 2625539 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 13979368 w = true
      · exact FA hN hE m l 13979368 2625539 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 14012072 w = true
      · exact FA hN hE m l 14012072 2625539 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 13979320 w = true
      · exact FA hN hE m l 13979320 2625539 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 13987496 w = true
      · exact FA hN hE m l 13987496 2625539 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 14503592 w = true
      · exact FA hN hE m l 14503592 2101251 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 13979560 w = true
      · exact FA hN hE m l 13979560 2625539 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 13716908 w = true
      · exact FA hN hE m l 13716908 2626051 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 10485760 w = true
      · exact FB hN hE m l 6291455 10485760 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 16430420 w = true
      · exact FB hN hE m l 346795 16430420 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [7, 8] (hM 17 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 16473194 w = true
    · exact FB hN hE m l 304021 16473194 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 16141418 w = true
    · exact FB hN hE m l 635797 16141418 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 15376469 w = true
    · exact FB hN hE m l 1396650 15376469 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 15643221 w = true
    · exact FB hN hE m l 1133994 15643221 a3 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [9, 10] (hM 8 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 15376725 w = true
    · exact FB hN hE m l 1396394 15376725 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 197088 w = true
    · exact FA hN hE m l 197088 16580127 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 213472 w = true
    · exact FA hN hE m l 213472 16563743 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 213480 w = true
    · exact FA hN hE m l 213480 16563735 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 215530 w = true
    · exact FA hN hE m l 215530 16557589 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 219626 w = true
    · exact FA hN hE m l 219626 16557589 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 1264106 w = true
    · exact FA hN hE m l 1264106 15246869 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 15114581 w = true
    · exact FB hN hE m l 1658538 15114581 a7 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 4] (hM 13 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 467941 w = true
    · exact FA hN hE m l 467941 16309274 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 15214597 w = true
    · exact FB hN hE m l 1250810 15214597 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 472037 w = true
    · exact FA hN hE m l 472037 16305178 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 357029 w = true
    · exact FA hN hE m l 357029 16420186 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 1389189 w = true
    · exact FA hN hE m l 1389189 15355242 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 1256901 w = true
    · exact FA hN hE m l 1256901 14733338 a5 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 23 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 13979304 w = true
      · exact FA hN hE m l 13979304 2633735 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 13981352 w = true
      · exact FA hN hE m l 13981352 2631687 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 14241448 w = true
      · exact FA hN hE m l 14241448 2109447 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 14012072 w = true
      · exact FA hN hE m l 14012072 2633735 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 13716904 w = true
      · exact FA hN hE m l 13716904 2633735 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 13847976 w = true
      · exact FA hN hE m l 13847976 2633735 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 13716968 w = true
      · exact FA hN hE m l 13716968 2109446 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 14094328 w = true
      · exact FA hN hE m l 14094328 2633735 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 10485760 w = true
      · exact FB hN hE m l 6291455 10485760 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 10659152 w = true
      · exact FB hN hE m l 6118063 10659152 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 10659156 w = true
      · exact FB hN hE m l 6118059 10659156 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [5, 15] (hM 4 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16276506 w = true
      · exact FB hN hE m l 500709 16276506 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 340629 w = true
      · exact FA hN hE m l 340629 16403818 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 16276762 w = true
      · exact FB hN hE m l 500453 16276762 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 16387418 w = true
      · exact FB hN hE m l 389797 16387418 a3 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [7, 17] (hM 6 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 16342122 w = true
    · exact FB hN hE m l 435093 16342122 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 16272746 w = true
    · exact FB hN hE m l 504469 16272746 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 16010346 w = true
    · exact FB hN hE m l 766869 16010346 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 15245397 w = true
    · exact FB hN hE m l 1527722 15245397 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 15512149 w = true
    · exact FB hN hE m l 1265066 15512149 a4 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
