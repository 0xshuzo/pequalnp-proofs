import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28949

abbrev n : ℕ := 10
abbrev a : ℕ := 6
abbrev b : ℕ := 8

def base : List (List ℕ) := [[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]]

def low : List ℕ := [1, 2, 7, 8, 9]

def col (c i : ℕ) : Bool := c.testBit i

def initial (i j : ℕ) : Bool := decide (i ≠ j ∧ (j ∉ base.getD i [] ∨ i ∉ low))

def restrict (D : ℕ → ℕ → Bool) (v c : ℕ) (s : Bool) (i j : ℕ) : Bool :=
  D i j && (i != v || ((col c v == col c j) == s))

def leafOK (c : ℕ) (D : ℕ → ℕ → Bool) : Bool :=
  (col c a != col c b) && (List.range n).all fun i =>
    ((base.getD i []).any fun j => col c i == col c j) ||
      (List.range n).all fun j => !(D i j) || (col c i == col c j)

def deadOK (v : ℕ) (D : ℕ → ℕ → Bool) : Bool :=
  decide (v < n) && (List.range n).all fun j => !(D v j)

def valid (T : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | 0, _, _ => false
  | f + 1, k, D =>
    if (T.getD k (0, 0, 0, 0)).2.2.1 = 0 then
      (if (T.getD k (0, 0, 0, 0)).2.2.2 = 0 then leafOK (T.getD k (0, 0, 0, 0)).2.1 D
        else deadOK (T.getD k (0, 0, 0, 0)).1 D)
    else
      valid T f (T.getD k (0, 0, 0, 0)).2.2.1
          (restrict D (T.getD k (0, 0, 0, 0)).1 (T.getD k (0, 0, 0, 0)).2.1 false) &&
        valid T f (T.getD k (0, 0, 0, 0)).2.2.2
          (restrict D (T.getD k (0, 0, 0, 0)).1 (T.getD k (0, 0, 0, 0)).2.1 true)

theorem sound (T : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ → ℕ) (he : ∀ i, i < n → e i < n) :
    ∀ (f k : ℕ) (D : ℕ → ℕ → Bool), (∀ i, i < n → D i (e i) = true) → valid T f k D = true →
      ∃ c, col c a ≠ col c b ∧ ∀ i, i < n →
        ∃ j, (j ∈ base.getD i [] ∨ j = e i) ∧ col c i = col c j := by
  intro f
  induction f with
  | zero =>
    intro k D _ h
    simp [valid] at h
  | succ f ih =>
    intro k D hd h
    rw [valid] at h
    generalize T.getD k (0, 0, 0, 0) = x at h
    obtain ⟨v, c, l, r⟩ := x
    dsimp only at h
    split_ifs at h with h1 h2
    · simp only [leafOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨hs, hl⟩ := h
      refine ⟨_, hs, fun i hi => ?_⟩
      rcases hl i hi with ⟨j, hj, hc⟩ | hall
      · exact ⟨j, Or.inl hj, hc⟩
      · rcases hall (e i) (he i hi) with hF | hc
        · rw [hd i hi] at hF
          exact absurd hF (by simp)
        · exact ⟨e i, Or.inr rfl, hc⟩
    · simp only [deadOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true'] at h
      obtain ⟨hv, hall⟩ := h
      have hF := hall (e _) (he _ hv)
      rw [hd _ hv] at hF
      exact absurd hF (by simp)
    · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      by_cases hcol : col c v = col c (e v)
      · apply ih _ _ _ hr
        intro i hi
        simp only [restrict, hd i hi, Bool.true_and]
        by_cases hiv : i = v
        · subst hiv
          simp [hcol]
        · simp [hiv]
      · apply ih _ _ _ hl
        intro i hi
        simp only [restrict, hd i hi, Bool.true_and]
        by_cases hiv : i = v
        · subst hiv
          simp [hcol]
        · simp [hiv]

def cert : List (ℕ × ℕ × ℕ × ℕ) :=
  [(8, 69, 1, 8), (7, 249, 2, 7), (2, 126, 3, 6), (1, 635, 4, 5), (0, 194, 0, 0), (0, 635, 0, 0),
     (0, 126, 0, 0), (0, 249, 0, 0), (0, 69, 0, 0)]

theorem checked : valid cert 6 0 initial = true := by decide +kernel

theorem lowCard : ∀ i, i < n → i ∈ low → (base.getD i []).toFinset.card ≤ 2 := by
  decide +kernel

theorem main (M : List (List ℕ))
    (h : ∀ v : ℕ, v < n → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have extra : ∀ i, ∃ j, i < n → (j < n ∧ j ∈ M.getD i [] ∧ initial i j = true) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨_, hn, hc⟩ := h i hi
      by_cases hl : i ∈ low
      · have hb := lowCard i hi hl
        have ns : ¬ (M.getD i []).toFinset ⊆ (base.getD i []).toFinset := by
          intro hs
          have := Finset.card_le_card hs
          omega
        obtain ⟨w, hw, hx⟩ := Finset.not_subset.mp ns
        rw [List.mem_toFinset] at hw hx
        obtain ⟨hlt, hne⟩ := hn w hw
        exact ⟨w, fun _ => ⟨hlt, hw, decide_eq_true ⟨fun eq => hne eq.symm, Or.inl hx⟩⟩⟩
      · have hpos : 0 < (M.getD i []).toFinset.card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        rw [List.mem_toFinset] at hw
        obtain ⟨hlt, hne⟩ := hn w hw
        exact ⟨w, fun _ => ⟨hlt, hw, decide_eq_true ⟨fun eq => hne eq.symm, Or.inr hl⟩⟩⟩
    · exact ⟨0, fun hc => absurd hc hi⟩
  choose e hE using extra
  obtain ⟨c, hs, hc⟩ := sound cert e (fun i hi => (hE i hi).1) _ 0 initial
    (fun i hi => (hE i hi).2.2) checked
  have key : ∀ i, ∃ j, i < n → (j < n ∧ j ∈ M.getD i [] ∧ col c j = col c i) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨j, hj, hcj⟩ := hc i hi
      rcases hj with hj | hj
      · have hm := (h i hi).1 j hj
        exact ⟨j, fun _ => ⟨((h i hi).2.1 j hm).1, hm, hcj.symm⟩⟩
      · subst hj
        exact ⟨e i, fun _ => ⟨(hE i hi).1, (hE i hi).2.1, hcj.symm⟩⟩
    · exact ⟨0, fun hc => absurd hc hi⟩
  choose g hG using key
  have inv : ∀ (s : ℕ), s < n → ∀ m : ℕ, g^[m] s < n ∧ col c (g^[m] s) = col c s := by
    intro s hs' m
    induction m with
    | zero => exact ⟨hs', rfl⟩
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hG _ ihm.1).1, (hG _ ihm.1).2.2.trans ihm.2⟩
  have ha : a < n := by decide
  have hb : b < n := by decide
  refine ⟨fun m => g^[m] a, fun m => g^[m] b, rfl, rfl, ?_, ?_⟩
  · intro m
    dsimp only
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(hG _ (inv a ha m).1).2.1, (hG _ (inv b hb m).1).2.1⟩
  · intro i j hij
    dsimp only at hij
    apply hs
    rw [← (inv a ha i).2, hij, (inv b hb j).2]

end PEqualNP.Outside.L_lib_28949

theorem PEqualNP.Outside.L_lib_28949 : (
  let N : List (List ℕ) := [[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28949.main M h
