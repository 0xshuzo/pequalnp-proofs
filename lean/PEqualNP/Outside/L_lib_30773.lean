import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30773

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]

def dom0 : List Nat := [524280, 524273, 524259, 524231, 524175, 524063, 523839, 523391, 522495, 520703, 517119, 509951, 495615, 466943, 409599, 294911, 65535, 131070, 262140]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 7 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 7 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 87381, 436906, 0, 0), (0, 21845, 502442, 0, 0), (0, 152917, 371370, 0, 0), (0, 415061, 109226, 0, 0), (0, 5461, 518826, 0, 0), (0, 136533, 387754, 0, 0), (0, 398677, 125610, 0, 0), (0, 169301, 354986, 0, 0), (0, 234837, 289450, 0, 0), (0, 1365, 522922, 0, 0), (0, 132437, 391850, 0, 0), (0, 394581, 129706, 0, 0), (0, 189781, 334506, 0, 0), (0, 230741, 293546, 0, 0), (0, 349567, 174720, 0, 0), (0, 349535, 174752, 0, 0), (0, 349527, 174760, 0, 0), (0, 349525, 174762, 0, 0), (0, 262187, 262100, 0, 0), (0, 218495, 43648, 0, 0), (0, 218463, 43680, 0, 0), (0, 218455, 43688, 0, 0), (0, 218453, 305834, 0, 0), (0, 262155, 262132, 0, 0), (0, 85, 524202, 0, 0), (0, 131157, 393130, 0, 0), (0, 393301, 130986, 0, 0), (0, 174677, 349610, 0, 0), (0, 194645, 329642, 0, 0), (0, 229461, 294826, 0, 0), (0, 218239, 43904, 0, 0), (0, 349311, 174976, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 54399, 11136, 0, 0), (0, 54623, 10912, 0, 0), (0, 54615, 10920, 0, 0), (0, 54613, 469674, 0, 0), (0, 13439, 2944, 0, 0), (0, 13663, 2720, 0, 0), (0, 13655, 2728, 0, 0), (0, 13653, 510634, 0, 0), (0, 21, 524266, 0, 0), (0, 131093, 393194, 0, 0), (0, 393237, 131050, 0, 0), (0, 174613, 349674, 0, 0), (0, 194581, 329706, 0, 0), (0, 229397, 294890, 0, 0), (0, 3199, 896, 0, 0), (0, 3423, 672, 0, 0), (0, 3415, 680, 0, 0), (0, 3413, 520874, 0, 0), (0, 131073, 393214, 0, 0), (0, 262145, 262142, 0, 0), (0, 174593, 349694, 0, 0), (0, 194561, 329726, 0, 0), (0, 229377, 294910, 0, 0), (0, 3, 524284, 0, 0), (0, 13, 524274, 0, 0), (0, 53, 524234, 0, 0), (0, 262147, 262140, 0, 0), (0, 5, 524282, 0, 0), (0, 131077, 393210, 0, 0), (0, 393221, 131066, 0, 0), (0, 174597, 349690, 0, 0), (0, 194565, 329722, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 229381, 294906, 0, 0), (0, 261951, 192, 0, 0), (0, 863, 160, 0, 0), (0, 261935, 208, 0, 0), (0, 855, 168, 0, 0), (0, 261931, 212, 0, 0), (0, 853, 523434, 0, 0), (0, 3199, 384, 0, 0), (0, 522623, 1664, 0, 0), (0, 1151, 129920, 0, 0), (0, 1151, 31616, 0, 0), (0, 1151, 7040, 0, 0), (0, 1151, 260992, 0, 0), (0, 1151, 64384, 0, 0), (0, 1151, 15232, 0, 0), (0, 1151, 523136, 0, 0), (0, 348171, 176116, 0, 0), (0, 266283, 258004, 0, 0), (0, 278571, 245716, 0, 0), (0, 327723, 196564, 0, 0), (0, 341, 523946, 0, 0), (0, 131413, 392874, 0, 0), (0, 393557, 130730, 0, 0), (0, 194901, 329386, 0, 0), (0, 3669, 520618, 0, 0), (0, 229717, 294570, 0, 0), (0, 127, 262016, 0, 0), (0, 196117, 328170, 0, 0), (0, 127, 3968, 0, 0), (0, 127, 16256, 0, 0), (0, 127, 65408, 0, 0), (0, 349441, 174846, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 196101, 328186, 0, 0), (0, 127, 524160, 0, 0), (0, 262443, 261844, 0, 0), (0, 263211, 261076, 0, 0), (0, 174633, 349654, 0, 0), (0, 174629, 349658, 0, 0), (0, 174649, 349638, 0, 0), (0, 174655, 349632, 0, 0), (0, 174639, 349648, 0, 0), (0, 174635, 349652, 0, 0), (0, 87, 524200, 0, 0), (0, 343, 523944, 0, 0), (0, 1367, 522920, 0, 0), (0, 5463, 518824, 0, 0), (0, 21847, 502440, 0, 0), (0, 87383, 436904, 0, 0), (0, 7, 524280, 0, 0), (0, 23, 524264, 0, 0), (0, 349451, 174836, 0, 0), (0, 174645, 349642, 0, 0), (0, 117, 524170, 0, 0), (0, 174665, 349622, 0, 0), (0, 95, 416, 0, 0), (0, 95, 1952, 0, 0), (0, 95, 8096, 0, 0), (0, 95, 32672, 0, 0), (0, 95, 130976, 0, 0), (0, 95, 524192, 0, 0), (0, 131075, 393212, 0, 0), (0, 131085, 393202, 0, 0), (0, 305675, 218612, 0, 0), (0, 131127, 393160, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 174627, 349660, 0, 0), (0, 174637, 349650, 0, 0), (2, 1, 174627, 128, 129), (2, 5, 131127, 127, 130), (2, 15, 305675, 126, 131), (2, 3, 131085, 125, 132), (2, 1, 131075, 124, 133), (2, 18, 524192, 123, 134), (2, 16, 130976, 122, 135), (2, 14, 32672, 121, 136), (2, 12, 8096, 120, 137), (2, 10, 1952, 119, 138), (2, 8, 416, 118, 139), (2, 0, 174665, 117, 140), (2, 6, 117, 116, 141), (2, 3, 349642, 115, 142), (2, 3, 349451, 114, 143), (2, 4, 23, 113, 144), (2, 2, 7, 112, 145), (2, 16, 87383, 111, 146), (2, 14, 21847, 110, 147), (2, 12, 5463, 109, 148), (2, 10, 1367, 108, 149), (2, 8, 343, 107, 150), (2, 6, 87, 106, 151), (2, 18, 349652, 105, 152), (2, 18, 349648, 104, 153), (2, 18, 349632, 103, 154), (2, 0, 174649, 102, 155), (2, 2, 174629, 101, 156), (2, 0, 174633, 100, 157), (2, 5, 263211, 99, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 262443, 98, 159), (2, 18, 524160, 97, 160), (2, 2, 196101, 96, 161), (2, 0, 349441, 95, 162), (2, 15, 65408, 94, 163), (2, 13, 16256, 93, 164), (2, 11, 3968, 92, 165), (2, 4, 196117, 91, 166), (2, 17, 262016, 90, 167), (2, 8, 229717, 89, 168), (2, 6, 3669, 88, 169), (2, 8, 194901, 87, 170), (2, 8, 393557, 86, 171), (2, 8, 131413, 85, 172), (2, 8, 341, 84, 173), (2, 5, 327723, 83, 174), (2, 5, 278571, 82, 175), (2, 5, 266283, 81, 176), (2, 3, 348171, 80, 177), (2, 18, 523136, 79, 178), (2, 13, 15232, 78, 179), (2, 15, 64384, 77, 180), (2, 17, 260992, 76, 181), (2, 12, 7040, 75, 182), (2, 14, 31616, 74, 183), (2, 16, 129920, 73, 184), (2, 10, 1664, 72, 185), (2, 8, 384, 71, 186), (2, 7, 523434, 70, 187), (2, 7, 212, 69, 188), (2, 7, 168, 68, 189), (2, 7, 208, 67, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 160, 66, 191), (2, 7, 192, 65, 192), (2, 2, 229381, 64, 193), (2, 2, 194565, 63, 194), (2, 2, 174597, 62, 195), (2, 2, 393221, 61, 196), (2, 2, 131077, 60, 197), (2, 2, 5, 59, 198), (2, 1, 262147, 58, 199), (2, 5, 53, 57, 200), (2, 3, 13, 56, 201), (2, 1, 3, 55, 202), (2, 0, 229377, 54, 203), (2, 0, 194561, 53, 204), (2, 0, 174593, 52, 205), (2, 0, 262145, 51, 206), (2, 0, 131073, 50, 207), (2, 9, 520874, 49, 208), (2, 9, 680, 48, 209), (2, 9, 672, 47, 210), (2, 9, 896, 46, 211), (2, 4, 229397, 45, 212), (2, 4, 194581, 44, 213), (2, 4, 174613, 43, 214), (2, 4, 393237, 42, 215), (2, 4, 131093, 41, 216), (2, 4, 21, 40, 217), (2, 11, 510634, 39, 218), (2, 11, 2728, 38, 219), (2, 11, 2720, 37, 220), (2, 11, 2944, 36, 221), (2, 13, 469674, 35, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 10920, 34, 223), (2, 13, 10912, 33, 224), (2, 13, 11136, 32, 225), (2, 17, 174976, 31, 226), (2, 15, 43904, 30, 227), (2, 6, 229461, 29, 228), (2, 6, 194645, 28, 229), (2, 6, 174677, 27, 230), (2, 6, 393301, 26, 231), (2, 6, 131157, 25, 232), (2, 6, 85, 24, 233), (2, 3, 262155, 23, 234), (2, 15, 305834, 22, 235), (2, 15, 43688, 21, 236), (2, 15, 43680, 20, 237), (2, 15, 43648, 19, 238), (2, 5, 262187, 18, 239), (2, 17, 174762, 17, 240), (2, 17, 174760, 16, 241), (2, 17, 174752, 15, 242), (2, 17, 174720, 14, 243), (2, 10, 230741, 13, 244), (2, 10, 189781, 12, 245), (2, 10, 394581, 11, 246), (2, 10, 132437, 10, 247), (2, 10, 1365, 9, 248), (2, 12, 234837, 8, 249), (2, 12, 169301, 7, 250), (2, 12, 398677, 6, 251), (2, 12, 136533, 5, 252), (2, 12, 5461, 4, 253), (2, 14, 415061, 3, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 152917, 2, 255), (2, 14, 21845, 1, 256), (2, 16, 87381, 0, 257)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 131 258 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 131 258 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30773

theorem PEqualNP.Outside.L_lib_30773 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30773.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
