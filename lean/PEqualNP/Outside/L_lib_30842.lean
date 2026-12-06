import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30842

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 5], [3, 4], [4, 6], [6, 7], [2, 3], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [0, 17], [0, 1]]

def dom0 : List Nat := [262108, 262105, 262115, 262055, 261935, 262099, 261695, 261247, 260351, 258559, 254975, 247807, 233471, 204799, 147455, 32767, 65534, 131068]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 18, ∃ w < 18, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 18) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 18).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 5 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 18) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 18 ∧ s.testBit y = true}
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 5 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 174743, 87400, 0, 0), (0, 109207, 21864, 0, 0), (0, 158359, 5480, 0, 0), (0, 236183, 1384, 0, 0), (0, 237207, 360, 0, 0), (0, 237463, 104, 0, 0), (0, 65537, 196606, 0, 0), (0, 131073, 131070, 0, 0), (0, 87369, 174774, 0, 0), (0, 109205, 152938, 0, 0), (0, 174741, 87402, 0, 0), (0, 43669, 218474, 0, 0), (0, 109205, 136554, 0, 0), (0, 109205, 132458, 0, 0), (0, 109205, 131434, 0, 0), (0, 109205, 131178, 0, 0), (0, 109205, 131106, 0, 0), (0, 3, 262140, 0, 0), (0, 131075, 131068, 0, 0), (0, 131035, 36, 0, 0), (0, 262087, 56, 0, 0), (0, 261911, 232, 0, 0), (0, 261271, 872, 0, 0), (0, 258711, 3432, 0, 0), (0, 248471, 13672, 0, 0), (0, 207511, 54632, 0, 0), (0, 43671, 218472, 0, 0), (0, 65539, 196604, 0, 0), (0, 87371, 174772, 0, 0), (0, 43667, 21868, 0, 0), (0, 43667, 87404, 0, 0), (0, 43667, 218476, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 87375, 174768, 0, 0), (0, 43667, 5484, 0, 0), (0, 43667, 1388, 0, 0), (0, 43667, 364, 0, 0), (0, 43667, 108, 0, 0), (0, 7, 262136, 0, 0), (0, 65543, 196600, 0, 0), (0, 131079, 131064, 0, 0), (0, 87367, 174776, 0, 0), (0, 43655, 21880, 0, 0), (0, 43655, 87416, 0, 0), (0, 43655, 218488, 0, 0), (0, 87387, 174756, 0, 0), (0, 87385, 174758, 0, 0), (0, 43655, 5496, 0, 0), (0, 43655, 1400, 0, 0), (0, 43655, 376, 0, 0), (0, 43655, 120, 0, 0), (0, 23, 262120, 0, 0), (0, 65559, 196584, 0, 0), (0, 131095, 131048, 0, 0), (0, 87319, 174824, 0, 0), (0, 43543, 21992, 0, 0), (0, 43543, 87528, 0, 0), (0, 43543, 218600, 0, 0), (0, 87491, 174652, 0, 0), (0, 87495, 174648, 0, 0), (0, 87447, 174696, 0, 0), (0, 87489, 174654, 0, 0), (0, 43543, 5608, 0, 0), (0, 87135, 175008, 0, 0), (0, 43543, 1512, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 43543, 488, 0, 0), (0, 151, 261992, 0, 0), (0, 65687, 196456, 0, 0), (0, 131223, 130920, 0, 0), (0, 87191, 174952, 0, 0), (0, 43159, 22376, 0, 0), (0, 43159, 87912, 0, 0), (0, 43159, 218984, 0, 0), (0, 87811, 174332, 0, 0), (0, 87815, 174328, 0, 0), (0, 87831, 174312, 0, 0), (0, 87703, 174440, 0, 0), (0, 87809, 174334, 0, 0), (0, 86423, 175720, 0, 0), (0, 43011, 6140, 0, 0), (0, 86111, 176032, 0, 0), (0, 43011, 2044, 0, 0), (0, 43011, 1020, 0, 0), (0, 663, 261480, 0, 0), (0, 66199, 195944, 0, 0), (0, 131735, 130408, 0, 0), (0, 86679, 175464, 0, 0), (0, 41623, 23912, 0, 0), (0, 41623, 89448, 0, 0), (0, 41623, 220520, 0, 0), (0, 89091, 173052, 0, 0), (0, 89095, 173048, 0, 0), (0, 89111, 173032, 0, 0), (0, 89239, 172904, 0, 0), (0, 88727, 173416, 0, 0), (0, 89089, 173054, 0, 0), (0, 83863, 178280, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 83607, 178536, 0, 0), (0, 40967, 8184, 0, 0), (0, 82015, 180128, 0, 0), (0, 40967, 4088, 0, 0), (0, 106501, 135162, 0, 0), (0, 40963, 4092, 0, 0), (0, 2711, 259432, 0, 0), (0, 68247, 193896, 0, 0), (0, 84631, 177512, 0, 0), (0, 35479, 30056, 0, 0), (0, 35479, 95592, 0, 0), (0, 141975, 120168, 0, 0), (0, 76437, 185706, 0, 0), (0, 27287, 103784, 0, 0), (0, 6039, 256104, 0, 0), (0, 5783, 256360, 0, 0), (0, 6807, 255336, 0, 0), (0, 159747, 102396, 0, 0), (0, 159751, 102392, 0, 0), (0, 159767, 102376, 0, 0), (0, 159895, 102248, 0, 0), (0, 160407, 101736, 0, 0), (0, 32771, 229372, 0, 0), (0, 76439, 185704, 0, 0), (2, 17, 229372, 118, 119), (2, 9, 160407, 117, 120), (2, 7, 159895, 116, 121), (2, 4, 159767, 115, 122), (2, 2, 159751, 114, 123), (2, 1, 159747, 113, 124), (2, 10, 255336, 112, 125), (2, 8, 256360, 111, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 256104, 110, 127), (2, 12, 103784, 109, 128), (2, 0, 76437, 108, 129), (2, 13, 141975, 107, 130), (2, 16, 95592, 106, 131), (2, 14, 30056, 105, 132), (2, 11, 84631, 104, 133), (2, 11, 68247, 103, 134), (2, 11, 2711, 102, 135), (2, 11, 4092, 101, 136), (2, 11, 135162, 100, 137), (2, 11, 4088, 99, 138), (2, 5, 180128, 98, 139), (2, 12, 8184, 97, 140), (2, 8, 178536, 96, 141), (2, 6, 178280, 95, 142), (2, 0, 89089, 94, 143), (2, 10, 173416, 93, 144), (2, 7, 89239, 92, 145), (2, 4, 89111, 91, 146), (2, 2, 89095, 90, 147), (2, 1, 89091, 89, 148), (2, 17, 220520, 88, 149), (2, 16, 89448, 87, 150), (2, 14, 23912, 86, 151), (2, 9, 86679, 85, 152), (2, 9, 131735, 84, 153), (2, 9, 66199, 83, 154), (2, 9, 663, 82, 155), (2, 9, 1020, 81, 156), (2, 10, 2044, 80, 157), (2, 5, 176032, 79, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 6140, 78, 159), (2, 6, 175720, 77, 160), (2, 0, 87809, 76, 161), (2, 8, 174440, 75, 162), (2, 4, 87831, 74, 163), (2, 2, 87815, 73, 164), (2, 1, 87811, 72, 165), (2, 17, 218984, 71, 166), (2, 16, 87912, 70, 167), (2, 14, 22376, 69, 168), (2, 7, 87191, 68, 169), (2, 7, 131223, 67, 170), (2, 7, 65687, 66, 171), (2, 7, 151, 65, 172), (2, 8, 488, 64, 173), (2, 10, 1512, 63, 174), (2, 5, 175008, 62, 175), (2, 12, 5608, 61, 176), (2, 0, 87489, 60, 177), (2, 6, 174696, 59, 178), (2, 2, 87495, 58, 179), (2, 1, 87491, 57, 180), (2, 17, 218600, 56, 181), (2, 16, 87528, 55, 182), (2, 14, 21992, 54, 183), (2, 4, 87319, 53, 184), (2, 4, 131095, 52, 185), (2, 4, 65559, 51, 186), (2, 4, 23, 50, 187), (2, 6, 120, 49, 188), (2, 8, 376, 48, 189), (2, 10, 1400, 47, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 5496, 46, 191), (2, 0, 87385, 45, 192), (2, 1, 87387, 44, 193), (2, 17, 218488, 43, 194), (2, 16, 87416, 42, 195), (2, 14, 21880, 41, 196), (2, 2, 87367, 40, 197), (2, 2, 131079, 39, 198), (2, 2, 65543, 38, 199), (2, 2, 7, 37, 200), (2, 6, 108, 36, 201), (2, 8, 364, 35, 202), (2, 10, 1388, 34, 203), (2, 12, 5484, 33, 204), (2, 5, 174768, 32, 205), (2, 17, 218476, 31, 206), (2, 16, 87404, 30, 207), (2, 14, 21868, 29, 208), (2, 1, 87371, 28, 209), (2, 1, 65539, 27, 210), (2, 17, 218472, 26, 211), (2, 15, 54632, 25, 212), (2, 13, 13672, 24, 213), (2, 11, 3432, 23, 214), (2, 9, 872, 22, 215), (2, 7, 232, 21, 216), (2, 4, 56, 20, 217), (2, 2, 36, 19, 218), (2, 1, 131075, 18, 219), (2, 1, 3, 17, 220), (2, 5, 131106, 16, 221), (2, 6, 131178, 15, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 131434, 14, 223), (2, 10, 132458, 13, 224), (2, 12, 136554, 12, 225), (2, 15, 43669, 11, 226), (2, 16, 87402, 10, 227), (2, 14, 152938, 9, 228), (2, 0, 87369, 8, 229), (2, 0, 131073, 7, 230), (2, 0, 65537, 6, 231), (2, 6, 104, 5, 232), (2, 8, 360, 4, 233), (2, 10, 1384, 3, 234), (2, 12, 5480, 2, 235), (2, 14, 21864, 1, 236), (2, 16, 87400, 0, 237)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 18) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 18) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 18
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 18) (hI : Inv m d)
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
    (List.range 18).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 18).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 18).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 18) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 18, (∀ w ∈ m x, w < 18 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 121 238 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 121 238 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30842

theorem PEqualNP.Outside.L_lib_30842 : let N : List (List ℕ) := [[1, 5], [2, 5], [3, 4], [4, 6], [6, 7], [2, 3], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [0, 17], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30842.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
