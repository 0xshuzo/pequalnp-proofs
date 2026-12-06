import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30874

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [9, 16], [4, 5], [5, 14], [6, 10], [7, 11], [8, 12], [0, 13], [3, 5], [6, 7], [7, 8], [0, 8], [0, 2], [2, 6], [3, 9], [9, 15]]

def dom0 : List Nat := [131064, 131057, 65019, 131015, 114639, 129951, 128831, 126591, 122622, 130519, 129855, 128639, 126718, 122874, 114619, 97783, 32255]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 4 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 17) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 17 ∧ s.testBit y = true}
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 4 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 491, 123412, 0, 0), (0, 4331, 125716, 0, 0), (0, 5291, 125780, 0, 0), (0, 5807, 26960, 0, 0), (0, 5799, 125272, 0, 0), (0, 5767, 125304, 0, 0), (0, 491, 122900, 0, 0), (0, 14314, 114709, 0, 0), (0, 4331, 125204, 0, 0), (0, 5291, 125268, 0, 0), (0, 103591, 27480, 0, 0), (0, 13802, 115221, 0, 0), (0, 5767, 117112, 0, 0), (0, 103591, 19288, 0, 0), (0, 5767, 116856, 0, 0), (0, 103591, 19032, 0, 0), (0, 5767, 114808, 0, 0), (0, 103591, 16984, 0, 0), (0, 5767, 98360, 0, 0), (0, 5767, 114712, 0, 0), (0, 103591, 16920, 0, 0), (0, 491, 90132, 0, 0), (0, 13802, 81941, 0, 0), (0, 4331, 92436, 0, 0), (0, 5291, 92500, 0, 0), (0, 5767, 98328, 0, 0), (0, 103591, 536, 0, 0), (0, 3, 131068, 0, 0), (0, 7651, 123420, 0, 0), (0, 5763, 125308, 0, 0), (0, 15843, 115228, 0, 0), (0, 38051, 93020, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 103587, 27484, 0, 0), (0, 6, 131065, 0, 0), (0, 491, 24596, 0, 0), (0, 13802, 16405, 0, 0), (0, 4331, 26900, 0, 0), (0, 5291, 26964, 0, 0), (0, 10, 131061, 0, 0), (0, 11, 131060, 0, 0), (0, 32778, 98293, 0, 0), (0, 4235, 126836, 0, 0), (0, 5259, 125812, 0, 0), (0, 98314, 32757, 0, 0), (0, 27470, 5297, 0, 0), (0, 27470, 5296, 0, 0), (0, 27470, 1200, 0, 0), (0, 27470, 1072, 0, 0), (0, 26946, 104125, 0, 0), (0, 16903, 114168, 0, 0), (0, 18755, 112316, 0, 0), (0, 2411, 128660, 0, 0), (0, 115215, 15856, 0, 0), (0, 18754, 112317, 0, 0), (0, 8203, 122868, 0, 0), (0, 114695, 16376, 0, 0), (0, 18498, 112573, 0, 0), (0, 18499, 112572, 0, 0), (0, 22594, 108477, 0, 0), (0, 4491, 126580, 0, 0), (0, 19023, 112048, 0, 0), (0, 26691, 104380, 0, 0), (0, 29575, 101496, 0, 0), (0, 127367, 3704, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 29063, 102008, 0, 0), (0, 81927, 49144, 0, 0), (0, 94599, 36472, 0, 0), (0, 16450, 114621, 0, 0), (0, 16451, 114620, 0, 0), (0, 20547, 110524, 0, 0), (0, 6283, 124788, 0, 0), (0, 16975, 114096, 0, 0), (0, 24643, 106428, 0, 0), (0, 27470, 103601, 0, 0), (0, 103590, 27481, 0, 0), (0, 26375, 104696, 0, 0), (0, 16835, 114236, 0, 0), (0, 25026, 106045, 0, 0), (0, 16834, 114237, 0, 0), (0, 28423, 102648, 0, 0), (0, 124679, 6392, 0, 0), (0, 20674, 110397, 0, 0), (0, 125647, 5424, 0, 0), (0, 17358, 113713, 0, 0), (0, 115150, 15921, 0, 0), (0, 22023, 100600, 0, 0), (0, 17103, 113968, 0, 0), (0, 24771, 106300, 0, 0), (2, 7, 17103, 86, 87), (2, 7, 100600, 85, 88), (2, 0, 15921, 84, 89), (2, 0, 113713, 83, 90), (2, 8, 5424, 82, 91), (2, 10, 110397, 81, 92), (2, 10, 124679, 80, 93), (2, 10, 28423, 79, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 16834, 78, 95), (2, 13, 25026, 77, 96), (2, 12, 114236, 76, 97), (2, 10, 26375, 75, 98), (2, 12, 103590, 74, 99), (2, 0, 103601, 73, 100), (2, 6, 24643, 72, 101), (2, 6, 16975, 71, 102), (2, 3, 6283, 70, 103), (2, 6, 20547, 69, 104), (2, 6, 16451, 68, 105), (2, 6, 16450, 67, 106), (2, 16, 94599, 66, 107), (2, 16, 81927, 65, 108), (2, 2, 29063, 64, 109), (2, 15, 127367, 63, 110), (2, 9, 29575, 62, 111), (2, 11, 26691, 61, 112), (2, 11, 19023, 60, 113), (2, 3, 4491, 59, 114), (2, 11, 22594, 58, 115), (2, 11, 18499, 57, 116), (2, 11, 18498, 56, 117), (2, 15, 114695, 55, 118), (2, 3, 8203, 54, 119), (2, 8, 18754, 53, 120), (2, 3, 115215, 52, 121), (2, 12, 128660, 51, 122), (2, 12, 112316, 50, 123), (2, 9, 16903, 49, 124), (2, 13, 26946, 48, 125), (0, 518, 130553, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 10602, 120469, 0, 0), (0, 2410, 128661, 0, 0), (0, 98311, 32760, 0, 0), (0, 527, 130544, 0, 0), (0, 16911, 114160, 0, 0), (0, 2154, 128917, 0, 0), (0, 2155, 128916, 0, 0), (0, 10347, 120724, 0, 0), (0, 65543, 65528, 0, 0), (0, 11086, 103601, 0, 0), (0, 106, 130965, 0, 0), (0, 107, 130964, 0, 0), (0, 8299, 122772, 0, 0), (0, 550, 130521, 0, 0), (0, 98863, 32208, 0, 0), (0, 2379, 123444, 0, 0), (0, 7087, 17488, 0, 0), (0, 5766, 125305, 0, 0), (0, 807, 130264, 0, 0), (0, 104070, 27001, 0, 0), (0, 2895, 111792, 0, 0), (0, 1959, 120920, 0, 0), (0, 111535, 19536, 0, 0), (0, 5323, 125748, 0, 0), (0, 2831, 128240, 0, 0), (0, 7306, 123765, 0, 0), (0, 11658, 119413, 0, 0), (0, 4007, 127064, 0, 0), (0, 3466, 127605, 0, 0), (0, 13191, 117880, 0, 0), (0, 4203, 126868, 0, 0), (2, 9, 13191, 157, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 3466, 156, 159), (2, 12, 127064, 155, 160), (2, 13, 11658, 154, 161), (2, 6, 123765, 153, 162), (2, 12, 128240, 152, 163), (2, 3, 5323, 151, 164), (2, 5, 111535, 150, 165), (2, 11, 19023, 60, 166), (2, 3, 4491, 59, 167), (2, 11, 120920, 149, 168), (2, 12, 111792, 148, 169), (2, 12, 104070, 147, 170), (2, 5, 807, 146, 171), (2, 12, 5766, 145, 172), (2, 6, 17488, 144, 173), (2, 5, 123444, 143, 174), (2, 5, 98863, 142, 175), (2, 5, 550, 141, 176), (2, 6, 8299, 140, 177), (2, 6, 107, 139, 178), (2, 6, 106, 138, 179), (2, 0, 103601, 137, 180), (2, 16, 65543, 136, 181), (2, 11, 10347, 135, 182), (2, 11, 2155, 134, 183), (2, 11, 2154, 133, 184), (2, 3, 8203, 54, 185), (2, 3, 16911, 132, 186), (2, 3, 527, 131, 187), (2, 15, 98311, 130, 188), (2, 8, 2410, 129, 189), (2, 13, 10602, 128, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 518, 127, 191), (0, 103846, 27225, 0, 0), (0, 98310, 32761, 0, 0), (0, 103846, 25177, 0, 0), (0, 65542, 65529, 0, 0), (0, 98318, 32753, 0, 0), (0, 27466, 103605, 0, 0), (0, 519, 130552, 0, 0), (0, 108910, 22161, 0, 0), (0, 103846, 25113, 0, 0), (0, 125262, 5809, 0, 0), (2, 3, 527, 131, 202), (2, 14, 25113, 201, 203), (2, 14, 22161, 200, 204), (2, 8, 2410, 129, 205), (2, 6, 106, 138, 206), (2, 11, 2154, 133, 207), (2, 9, 519, 199, 208), (2, 13, 27466, 198, 209), (2, 3, 98318, 197, 210), (2, 16, 65542, 196, 211), (2, 6, 25177, 195, 212), (2, 15, 98310, 194, 213), (2, 11, 27225, 193, 214), (2, 0, 130553, 192, 215), (2, 1, 16386, 126, 216), (2, 10, 1072, 47, 217), (2, 7, 1200, 46, 218), (2, 12, 5296, 45, 219), (2, 0, 5297, 44, 220), (2, 3, 98314, 43, 221), (2, 3, 5259, 42, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 4235, 41, 223), (2, 3, 32778, 40, 224), (2, 3, 11, 39, 225), (2, 3, 10, 38, 226), (2, 2, 26964, 37, 227), (2, 2, 26900, 36, 228), (2, 2, 16405, 35, 229), (2, 2, 24596, 34, 230), (2, 2, 6, 33, 231), (2, 1, 103587, 32, 232), (2, 1, 38051, 31, 233), (2, 1, 15843, 30, 234), (2, 1, 5763, 29, 235), (2, 1, 7651, 28, 236), (2, 1, 3, 27, 237), (2, 4, 536, 26, 238), (2, 4, 98328, 25, 239), (2, 16, 92500, 24, 240), (2, 16, 92436, 23, 241), (2, 16, 81941, 22, 242), (2, 16, 90132, 21, 243), (2, 14, 16920, 20, 244), (2, 14, 114712, 19, 245), (2, 5, 98360, 18, 246), (2, 6, 16984, 17, 247), (2, 6, 114808, 16, 248), (2, 11, 19032, 15, 249), (2, 11, 116856, 14, 250), (2, 8, 19288, 13, 251), (2, 8, 117112, 12, 252), (2, 9, 115221, 11, 253), (2, 13, 27480, 10, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 125268, 9, 255), (2, 15, 125204, 8, 256), (2, 15, 114709, 7, 257), (2, 15, 122900, 6, 258), (2, 13, 125304, 5, 259), (2, 13, 125272, 4, 260), (2, 13, 26960, 3, 261), (2, 9, 125780, 2, 262), (2, 9, 125716, 1, 263), (2, 9, 123412, 0, 264)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 17) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 17) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 17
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 17) (hI : Inv m d)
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
    (List.range 17).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 17).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 17).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 17) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 17, (∀ w ∈ m x, w < 17 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 90 265 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 90 265 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30874

theorem PEqualNP.Outside.L_lib_30874 : let N : List (List ℕ) := [[1, 2], [2, 3], [9, 16], [4, 5], [5, 14], [6, 10], [7, 11], [8, 12], [0, 13], [3, 5], [6, 7], [7, 8], [0, 8], [0, 2], [2, 6], [3, 9], [9, 15]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30874.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
