import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29314

abbrev n : ℕ := 18
abbrev a : ℕ := 0
abbrev b : ℕ := 2

def base : List (List ℕ) := [[7, 8], [9, 10], [1, 17], [11, 12], [5, 6], [6, 13], [0, 14], [15, 16], [1, 2], [3, 4, 10], [3, 4], [4, 5, 12], [4, 5], [0, 6], [0, 7], [2, 8, 16], [2, 8], [1, 3]]

def low : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17]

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
  [(13, 851, 1, 190), (12, 9011, 2, 189), (5, 9043, 3, 188), (17, 13067, 4, 187),
     (3, 6963, 5, 186), (2, 144139, 6, 185), (8, 178985, 7, 184), (4, 44819, 8, 183),
     (10, 44899, 9, 182), (13, 82369, 10, 153), (16, 118483, 11, 152), (14, 209065, 12, 151),
     (7, 20179, 13, 150), (0, 211497, 14, 149), (0, 17491, 15, 148), (6, 225449, 16, 147),
     (1, 43363, 17, 146), (17, 11563, 18, 145), (5, 91601, 19, 144), (12, 1331, 20, 143),
     (17, 89851, 21, 116), (16, 217297, 22, 115), (12, 90353, 23, 86), (5, 94409, 24, 53),
     (2, 134443, 25, 52), (4, 92393, 26, 51), (4, 82835, 27, 32), (8, 226785, 28, 29),
     (0, 2329, 0, 0), (10, 226785, 30, 31), (0, 96505, 0, 0), (0, 226785, 0, 0),
     (6, 82835, 33, 50), (14, 66451, 34, 47), (7, 143529, 35, 46), (0, 108585, 36, 45),
     (8, 11625, 37, 44), (8, 63993, 38, 39), (0, 65793, 0, 0), (10, 63993, 40, 43),
     (10, 21763, 41, 42), (0, 34179, 0, 0), (0, 21763, 0, 0), (0, 63993, 0, 0), (0, 11625, 0, 0),
     (0, 108585, 0, 0), (0, 143529, 0, 0), (4, 66451, 48, 49), (0, 17171, 0, 0),
     (0, 66451, 0, 0), (0, 82835, 0, 0), (0, 92393, 0, 0), (0, 134443, 0, 0),
     (16, 94409, 54, 85), (4, 82145, 55, 84), (6, 82835, 56, 83), (7, 159945, 57, 82),
     (14, 66451, 58, 79), (3, 88305, 59, 78), (8, 95689, 60, 63), (10, 6457, 61, 62),
     (0, 5379, 0, 0), (0, 6457, 0, 0), (5, 95689, 64, 77), (2, 134443, 65, 76),
     (8, 11625, 66, 75), (7, 8353, 67, 74), (0, 106529, 68, 73), (8, 16641, 69, 72),
     (8, 33153, 70, 71), (0, 65793, 0, 0), (0, 33153, 0, 0), (0, 16641, 0, 0), (0, 106529, 0, 0),
     (0, 8353, 0, 0), (0, 11625, 0, 0), (0, 134443, 0, 0), (0, 95689, 0, 0), (0, 88305, 0, 0),
     (4, 66451, 80, 81), (0, 17171, 0, 0), (0, 66451, 0, 0), (0, 159945, 0, 0), (0, 82835, 0, 0),
     (0, 82145, 0, 0), (0, 94409, 0, 0), (16, 90353, 87, 114), (10, 84185, 88, 113),
     (6, 83331, 89, 112), (4, 91619, 90, 111), (14, 66451, 91, 108), (7, 143529, 92, 107),
     (12, 91633, 93, 106), (0, 108585, 94, 105), (2, 216795, 95, 104), (1, 85721, 96, 103),
     (8, 11625, 97, 102), (4, 17171, 98, 101), (4, 33683, 99, 100), (0, 66323, 0, 0),
     (0, 33683, 0, 0), (0, 17171, 0, 0), (0, 11625, 0, 0), (0, 85721, 0, 0), (0, 216795, 0, 0),
     (0, 108585, 0, 0), (0, 91633, 0, 0), (0, 143529, 0, 0), (4, 66451, 109, 110),
     (0, 17171, 0, 0), (0, 66451, 0, 0), (0, 91619, 0, 0), (0, 83331, 0, 0), (0, 84185, 0, 0),
     (0, 90353, 0, 0), (0, 217297, 0, 0), (16, 89851, 117, 142), (17, 4875, 118, 141),
     (7, 32507, 119, 140), (16, 98043, 120, 139), (2, 214227, 121, 138), (8, 60905, 122, 125),
     (10, 71993, 123, 124), (0, 70915, 0, 0), (0, 71993, 0, 0), (4, 60905, 126, 137),
     (6, 50067, 127, 132), (8, 27945, 128, 131), (8, 8545, 129, 130), (0, 33153, 0, 0),
     (0, 8545, 0, 0), (0, 27945, 0, 0), (4, 50067, 133, 136), (10, 226785, 134, 135),
     (0, 215257, 0, 0), (0, 226785, 0, 0), (0, 50067, 0, 0), (0, 60905, 0, 0), (0, 214227, 0, 0),
     (0, 98043, 0, 0), (0, 32507, 0, 0), (0, 4875, 0, 0), (0, 89851, 0, 0), (0, 1331, 0, 0),
     (0, 91601, 0, 0), (0, 11563, 0, 0), (0, 43363, 0, 0), (0, 225449, 0, 0), (0, 17491, 0, 0),
     (0, 211497, 0, 0), (0, 20179, 0, 0), (0, 209065, 0, 0), (0, 118483, 0, 0),
     (8, 82369, 154, 181), (13, 1361, 155, 180), (12, 88003, 156, 157), (0, 819, 0, 0),
     (10, 88003, 158, 179), (16, 129785, 159, 178), (7, 31481, 160, 177), (0, 31353, 161, 176),
     (4, 3435, 162, 171), (1, 3865, 163, 170), (17, 2331, 164, 169), (1, 2403, 165, 168),
     (8, 2329, 166, 167), (0, 11561, 0, 0), (0, 2329, 0, 0), (0, 2403, 0, 0), (0, 2331, 0, 0),
     (0, 3865, 0, 0), (17, 3435, 172, 175), (8, 3433, 173, 174), (0, 14649, 0, 0),
     (0, 3433, 0, 0), (0, 3435, 0, 0), (0, 31353, 0, 0), (0, 31481, 0, 0), (0, 129785, 0, 0),
     (0, 88003, 0, 0), (0, 1361, 0, 0), (0, 82369, 0, 0), (0, 44899, 0, 0), (0, 44819, 0, 0),
     (0, 178985, 0, 0), (0, 144139, 0, 0), (0, 6963, 0, 0), (0, 13067, 0, 0), (0, 9043, 0, 0),
     (0, 9011, 0, 0), (0, 851, 0, 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked : valid cert 40 0 initial = true := by decide +kernel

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

end PEqualNP.Outside.L_lib_29314

theorem PEqualNP.Outside.L_lib_29314 : (
  let N : List (List ℕ) := [[7, 8], [9, 10], [1, 17], [11, 12], [5, 6], [6, 13], [0, 14], [15, 16], [1, 2], [3, 4, 10], [3, 4], [4, 5, 12], [4, 5], [0, 6], [0, 7], [2, 8, 16], [2, 8], [1, 3]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29314.main M h
