import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30882

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 13], [6, 14], [0, 15], [1, 8], [2, 10], [2, 3], [1, 2], [3, 12], [3, 4], [5, 6], [0, 6], [0, 1]]

def dom0 : List Nat := [65404, 65017, 63475, 65479, 57295, 49055, 32702, 65149, 64251, 65011, 64505, 59383, 61415, 57247, 49086, 32764]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 16, ∃ w < 16, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 16) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 16).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 16) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 16 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 47190, 18345, 0, 0), (0, 47190, 17321, 0, 0), (0, 47190, 17065, 0, 0), (0, 47190, 16937, 0, 0), (0, 14423, 16936, 0, 0), (0, 14423, 552, 0, 0), (0, 3, 65532, 0, 0), (0, 130, 65405, 0, 0), (0, 1026, 64509, 0, 0), (0, 32770, 32765, 0, 0), (0, 41042, 24493, 0, 0), (0, 47186, 18349, 0, 0), (0, 17707, 47700, 0, 0), (0, 17707, 14932, 0, 0), (0, 17707, 14868, 0, 0), (0, 17707, 6676, 0, 0), (0, 17707, 6660, 0, 0), (0, 64999, 536, 0, 0), (0, 56791, 8744, 0, 0), (0, 17707, 2564, 0, 0), (0, 6, 65529, 0, 0), (0, 7, 65528, 0, 0), (0, 17707, 516, 0, 0), (0, 63866, 1540, 0, 0), (0, 6263, 520, 0, 0), (0, 60919, 4616, 0, 0), (0, 61942, 2568, 0, 0), (0, 1282, 64253, 0, 0), (0, 16427, 49108, 0, 0), (0, 16427, 16340, 0, 0), (0, 16427, 8084, 0, 0), (0, 16490, 40853, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7575, 57960, 0, 0), (0, 16427, 16276, 0, 0), (0, 16490, 49045, 0, 0), (0, 15767, 49768, 0, 0), (0, 32866, 32669, 0, 0), (0, 16427, 8068, 0, 0), (0, 16490, 40837, 0, 0), (0, 7559, 57976, 0, 0), (0, 16427, 1924, 0, 0), (0, 16490, 34693, 0, 0), (0, 16427, 3972, 0, 0), (0, 16490, 36741, 0, 0), (0, 3463, 62072, 0, 0), (0, 16426, 49109, 0, 0), (0, 16554, 48981, 0, 0), (0, 17450, 48085, 0, 0), (0, 49194, 16341, 0, 0), (0, 17706, 47829, 0, 0), (0, 16387, 49148, 0, 0), (0, 32874, 24469, 0, 0), (0, 32858, 32677, 0, 0), (0, 8218, 57317, 0, 0), (0, 107, 32660, 0, 0), (2, 13, 8218, 53, 54), (2, 12, 32677, 52, 55), (2, 4, 24469, 51, 56), (2, 1, 16387, 50, 57), (0, 107, 65428, 0, 0), (2, 13, 8218, 53, 59), (2, 12, 32677, 52, 60), (2, 4, 24469, 51, 61), (0, 16387, 16284, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16387, 16380, 0, 0), (0, 16387, 16316, 0, 0), (0, 16450, 49085, 0, 0), (0, 46, 65489, 0, 0), (0, 7591, 57944, 0, 0), (0, 15783, 49752, 0, 0), (0, 30742, 34793, 0, 0), (0, 3495, 62040, 0, 0), (0, 11687, 53848, 0, 0), (0, 24578, 40957, 0, 0), (0, 24594, 40941, 0, 0), (0, 30738, 34797, 0, 0), (0, 30742, 33513, 0, 0), (0, 30742, 33769, 0, 0), (0, 16390, 49145, 0, 0), (0, 16422, 49113, 0, 0), (0, 32838, 32697, 0, 0), (0, 9639, 55896, 0, 0), (0, 28694, 36841, 0, 0), (0, 18438, 47097, 0, 0), (0, 34886, 30649, 0, 0), (0, 26646, 38889, 0, 0), (0, 22534, 43001, 0, 0), (0, 38982, 26553, 0, 0), (2, 12, 22534, 86, 87), (2, 10, 38889, 85, 88), (2, 11, 34886, 84, 89), (2, 11, 18438, 83, 90), (2, 10, 36841, 82, 91), (2, 2, 9639, 81, 92), (2, 2, 32838, 80, 93), (2, 2, 16422, 79, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 16390, 78, 95), (2, 8, 33769, 77, 96), (2, 7, 33513, 76, 97), (2, 14, 30738, 75, 98), (2, 14, 24594, 74, 99), (2, 14, 24578, 73, 100), (2, 11, 11687, 72, 101), (2, 11, 3495, 71, 102), (2, 10, 34793, 70, 103), (2, 12, 15783, 69, 104), (2, 12, 7591, 68, 105), (2, 9, 65489, 67, 106), (2, 5, 49085, 66, 107), (2, 5, 16316, 65, 108), (2, 6, 16380, 64, 109), (2, 13, 16284, 63, 110), (2, 1, 107, 62, 111), (2, 15, 49148, 58, 112), (2, 14, 17706, 49, 113), (2, 14, 49194, 48, 114), (2, 14, 17450, 47, 115), (2, 14, 16554, 46, 116), (2, 14, 16426, 45, 117), (2, 11, 3463, 44, 118), (2, 11, 36741, 43, 119), (2, 11, 3972, 42, 120), (2, 2, 34693, 41, 121), (2, 2, 1924, 40, 122), (2, 12, 7559, 39, 123), (2, 12, 40837, 38, 124), (2, 12, 8068, 37, 125), (2, 1, 32866, 36, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 15767, 35, 127), (2, 13, 49045, 34, 128), (2, 13, 16276, 33, 129), (2, 4, 7575, 32, 130), (2, 4, 40853, 31, 131), (2, 4, 8084, 30, 132), (2, 6, 16340, 29, 133), (2, 15, 49108, 28, 134), (2, 1, 1282, 27, 135), (0, 47442, 18093, 0, 0), (2, 13, 8218, 53, 54), (2, 12, 32677, 52, 138), (2, 4, 24469, 51, 139), (2, 1, 16387, 50, 140), (2, 13, 8218, 53, 59), (2, 12, 32677, 52, 142), (2, 4, 24469, 51, 143), (0, 30998, 34537, 0, 0), (0, 38, 65497, 0, 0), (0, 16646, 48889, 0, 0), (0, 28950, 36585, 0, 0), (0, 18694, 46841, 0, 0), (0, 26902, 38633, 0, 0), (0, 22790, 42745, 0, 0), (2, 12, 22790, 151, 87), (2, 10, 38633, 150, 152), (2, 11, 34886, 84, 153), (2, 11, 18694, 149, 154), (2, 10, 36585, 148, 155), (2, 2, 16646, 147, 156), (2, 14, 30738, 75, 157), (2, 14, 24594, 74, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 24578, 73, 159), (2, 2, 9639, 81, 160), (2, 2, 32838, 80, 161), (2, 2, 38, 146, 162), (2, 11, 11687, 72, 163), (2, 11, 3495, 71, 164), (2, 10, 34537, 145, 165), (2, 12, 15783, 69, 166), (2, 12, 7591, 68, 167), (2, 9, 65489, 67, 168), (2, 5, 49085, 66, 169), (2, 5, 16316, 65, 170), (2, 6, 16380, 64, 171), (2, 13, 16284, 63, 172), (2, 1, 107, 144, 173), (2, 15, 49148, 141, 174), (2, 14, 49194, 48, 175), (2, 14, 17450, 47, 176), (2, 14, 16554, 46, 177), (2, 14, 16426, 45, 178), (2, 11, 3463, 44, 179), (2, 11, 36741, 43, 180), (2, 11, 3972, 42, 181), (2, 2, 34693, 41, 182), (2, 2, 1924, 40, 183), (2, 12, 7559, 39, 184), (2, 12, 40837, 38, 185), (2, 12, 8068, 37, 186), (2, 1, 32866, 36, 187), (2, 13, 15767, 35, 188), (2, 13, 49045, 34, 189), (2, 13, 16276, 33, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 7575, 32, 191), (2, 4, 40853, 31, 192), (2, 4, 8084, 30, 193), (2, 6, 16340, 29, 194), (2, 15, 49108, 28, 195), (2, 1, 47442, 137, 196), (2, 7, 64253, 136, 197), (2, 3, 2568, 26, 198), (2, 3, 4616, 25, 199), (2, 3, 520, 24, 200), (2, 2, 1540, 23, 201), (2, 2, 516, 22, 202), (2, 2, 7, 21, 203), (2, 2, 6, 20, 204), (2, 11, 2564, 19, 205), (2, 5, 8744, 18, 206), (2, 4, 536, 17, 207), (2, 12, 6660, 16, 208), (2, 4, 6676, 15, 209), (2, 13, 14868, 14, 210), (2, 6, 14932, 13, 211), (2, 15, 47700, 12, 212), (2, 1, 47186, 11, 213), (2, 1, 41042, 10, 214), (2, 1, 32770, 9, 215), (2, 1, 1026, 8, 216), (2, 1, 130, 7, 217), (2, 1, 3, 6, 218), (2, 5, 552, 5, 219), (2, 14, 16936, 4, 220), (2, 0, 16937, 3, 221), (2, 7, 17065, 2, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 17321, 1, 223), (2, 10, 18345, 0, 224)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 16) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 16) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 16
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 16) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 16).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 16).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 16).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 16) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 16, (∀ w ∈ m x, w < 16 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 79 225 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 79 225 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30882

theorem PEqualNP.Outside.L_lib_30882 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 13], [6, 14], [0, 15], [1, 8], [2, 10], [2, 3], [1, 2], [3, 12], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30882.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
