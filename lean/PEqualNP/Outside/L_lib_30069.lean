import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30069

abbrev n : ℕ := 15
abbrev a : ℕ := 5
abbrev b : ℕ := 13

def base : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 13], [6, 11], [2, 9], [0, 7], [0, 1], [1, 5], [1, 2], [3, 4], [6, 12], [7, 14], [4, 6], [6, 7]]

def low : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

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
  [(14, 24373, 1, 288), (7, 24500, 2, 287), (12, 7991, 3, 286), (11, 3895, 4, 285),
     (13, 1397, 5, 284), (4, 1847, 6, 283), (10, 2021, 7, 282), (2, 997, 8, 281),
     (7, 24383, 9, 148), (1, 2915, 10, 147), (3, 877, 11, 146), (4, 20327, 12, 69),
     (9, 7137, 13, 68), (5, 6625, 14, 67), (6, 17845, 15, 66), (8, 18102, 16, 65),
     (11, 22375, 17, 46), (3, 6826, 18, 23), (1, 17773, 19, 22), (10, 6332, 20, 21),
     (0, 7653, 0, 0), (0, 6332, 0, 0), (0, 17773, 0, 0), (8, 6826, 24, 45), (6, 7083, 25, 44),
     (3, 6316, 26, 37), (9, 46, 27, 36), (0, 810, 28, 35), (0, 7606, 29, 34), (13, 633, 30, 33),
     (10, 6840, 31, 32), (0, 7397, 0, 0), (0, 6840, 0, 0), (0, 633, 0, 0), (0, 7606, 0, 0),
     (0, 810, 0, 0), (0, 46, 0, 0), (1, 6316, 38, 43), (0, 5026, 39, 42), (14, 5091, 40, 41),
     (0, 18231, 0, 0), (0, 5091, 0, 0), (0, 5026, 0, 0), (0, 6316, 0, 0), (0, 7083, 0, 0),
     (0, 6826, 0, 0), (10, 22375, 47, 64), (9, 21176, 48, 63), (10, 3429, 49, 62),
     (1, 6332, 50, 61), (8, 6334, 51, 60), (3, 23210, 52, 53), (0, 1068, 0, 0),
     (8, 23210, 54, 59), (14, 16446, 55, 58), (3, 6639, 56, 57), (0, 16749, 0, 0),
     (0, 6639, 0, 0), (0, 16446, 0, 0), (0, 23210, 0, 0), (0, 6334, 0, 0), (0, 6332, 0, 0),
     (0, 3429, 0, 0), (0, 21176, 0, 0), (0, 22375, 0, 0), (0, 18102, 0, 0), (0, 17845, 0, 0),
     (0, 6625, 0, 0), (0, 7137, 0, 0), (10, 20327, 70, 145), (9, 19297, 71, 144),
     (2, 18791, 72, 143), (6, 7605, 73, 142), (8, 7862, 74, 141), (5, 18785, 75, 140),
     (3, 21162, 76, 107), (1, 3437, 77, 102), (4, 188, 78, 101), (11, 2236, 79, 100),
     (3, 2413, 80, 99), (8, 1578, 81, 98), (0, 1834, 82, 97), (6, 1963, 83, 96),
     (9, 1704, 84, 95), (8, 1070, 85, 94), (2, 6838, 86, 93), (5, 7352, 87, 92),
     (9, 7864, 88, 91), (10, 5605, 89, 90), (0, 6332, 0, 0), (0, 5605, 0, 0), (0, 7864, 0, 0),
     (0, 7352, 0, 0), (0, 6838, 0, 0), (0, 1070, 0, 0), (0, 1704, 0, 0), (0, 1963, 0, 0),
     (0, 1834, 0, 0), (0, 1578, 0, 0), (0, 2413, 0, 0), (0, 2236, 0, 0), (0, 188, 0, 0),
     (4, 3437, 103, 106), (1, 60, 104, 105), (0, 7340, 0, 0), (0, 60, 0, 0), (0, 3437, 0, 0),
     (8, 21162, 108, 139), (6, 21419, 109, 138), (0, 21418, 110, 137), (11, 5605, 111, 122),
     (1, 2236, 112, 121), (9, 2744, 113, 120), (8, 2238, 114, 119), (14, 24126, 115, 118),
     (3, 495, 116, 117), (0, 20844, 0, 0), (0, 495, 0, 0), (0, 24126, 0, 0), (0, 2238, 0, 0),
     (0, 2744, 0, 0), (0, 2236, 0, 0), (10, 5605, 123, 136), (9, 6840, 124, 135),
     (5, 6328, 125, 134), (1, 6332, 126, 133), (1, 5091, 127, 130), (3, 20652, 128, 129),
     (0, 46, 0, 0), (0, 20652, 0, 0), (14, 5091, 131, 132), (0, 24375, 0, 0), (0, 5091, 0, 0),
     (0, 6332, 0, 0), (0, 6328, 0, 0), (0, 6840, 0, 0), (0, 5605, 0, 0), (0, 21418, 0, 0),
     (0, 21419, 0, 0), (0, 21162, 0, 0), (0, 18785, 0, 0), (0, 7862, 0, 0), (0, 7605, 0, 0),
     (0, 18791, 0, 0), (0, 19297, 0, 0), (0, 20327, 0, 0), (0, 877, 0, 0), (0, 2915, 0, 0),
     (14, 24383, 149, 280), (3, 2031, 150, 279), (1, 995, 151, 278), (8, 23210, 152, 277),
     (9, 993, 153, 276), (6, 7605, 154, 275), (6, 23467, 155, 274), (0, 23466, 156, 273),
     (4, 8167, 157, 234), (8, 5814, 158, 233), (1, 18797, 159, 204), (7, 19299, 160, 203),
     (13, 252, 161, 202), (13, 23539, 162, 201), (0, 6070, 163, 200), (6, 5813, 164, 199),
     (5, 18785, 165, 198), (10, 19813, 166, 197), (11, 6119, 167, 180), (6, 3509, 168, 179),
     (8, 19042, 169, 178), (5, 23730, 170, 177), (9, 3254, 171, 176), (3, 20590, 172, 175),
     (9, 2158, 173, 174), (0, 2656, 0, 0), (0, 2158, 0, 0), (0, 20590, 0, 0), (0, 3254, 0, 0),
     (0, 23730, 0, 0), (0, 19042, 0, 0), (0, 3509, 0, 0), (10, 6119, 181, 196),
     (11, 2875, 182, 195), (3, 4332, 183, 194), (9, 19305, 184, 193), (6, 18542, 185, 192),
     (4, 445, 186, 191), (12, 19427, 187, 190), (3, 2543, 188, 189), (0, 16815, 0, 0),
     (0, 2543, 0, 0), (0, 19427, 0, 0), (0, 445, 0, 0), (0, 18542, 0, 0), (0, 19305, 0, 0),
     (0, 4332, 0, 0), (0, 2875, 0, 0), (0, 6119, 0, 0), (0, 19813, 0, 0), (0, 18785, 0, 0),
     (0, 5813, 0, 0), (0, 6070, 0, 0), (0, 23539, 0, 0), (0, 252, 0, 0), (0, 19299, 0, 0),
     (3, 18797, 205, 232), (11, 5099, 206, 231), (11, 3903, 207, 230), (1, 20845, 208, 229),
     (5, 20841, 209, 228), (7, 21347, 210, 227), (13, 252, 211, 226), (13, 7155, 212, 225),
     (0, 4022, 213, 224), (6, 3765, 214, 223), (6, 5027, 215, 222), (0, 21346, 216, 221),
     (9, 21096, 217, 220), (8, 20590, 218, 219), (0, 3766, 0, 0), (0, 20590, 0, 0),
     (0, 21096, 0, 0), (0, 21346, 0, 0), (0, 5027, 0, 0), (0, 3765, 0, 0), (0, 4022, 0, 0),
     (0, 7155, 0, 0), (0, 252, 0, 0), (0, 21347, 0, 0), (0, 20841, 0, 0), (0, 20845, 0, 0),
     (0, 3903, 0, 0), (0, 5099, 0, 0), (0, 18797, 0, 0), (0, 5814, 0, 0), (10, 8167, 235, 272),
     (5, 6625, 236, 271), (2, 7143, 237, 270), (10, 17765, 238, 269), (3, 7147, 239, 266),
     (1, 16749, 240, 265), (12, 17379, 241, 264), (4, 23523, 242, 263), (8, 17058, 243, 262),
     (7, 17251, 244, 261), (13, 252, 245, 260), (13, 1019, 246, 259), (6, 17315, 247, 258),
     (0, 17250, 248, 257), (6, 18101, 249, 256), (11, 21475, 250, 255), (9, 16494, 251, 252),
     (0, 17000, 0, 0), (8, 16494, 253, 254), (0, 6842, 0, 0), (0, 16494, 0, 0), (0, 21475, 0, 0),
     (0, 18101, 0, 0), (0, 17250, 0, 0), (0, 17315, 0, 0), (0, 1019, 0, 0), (0, 252, 0, 0),
     (0, 17251, 0, 0), (0, 17058, 0, 0), (0, 23523, 0, 0), (0, 17379, 0, 0), (0, 16749, 0, 0),
     (4, 7147, 267, 268), (0, 827, 0, 0), (0, 7147, 0, 0), (0, 17765, 0, 0), (0, 7143, 0, 0),
     (0, 6625, 0, 0), (0, 8167, 0, 0), (0, 23466, 0, 0), (0, 23467, 0, 0), (0, 7605, 0, 0),
     (0, 993, 0, 0), (0, 23210, 0, 0), (0, 995, 0, 0), (0, 2031, 0, 0), (0, 24383, 0, 0),
     (0, 997, 0, 0), (0, 2021, 0, 0), (0, 1847, 0, 0), (0, 1397, 0, 0), (0, 3895, 0, 0),
     (0, 7991, 0, 0), (0, 24500, 0, 0), (0, 24373, 0, 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked : valid cert 38 0 initial = true := by decide +kernel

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

end PEqualNP.Outside.L_lib_30069

theorem PEqualNP.Outside.L_lib_30069 : (
  let N : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 13], [6, 11], [2, 9], [0, 7], [0, 1], [1, 5], [1, 2], [3, 4], [6, 12], [7, 14], [4, 6], [6, 7]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30069.main M h
