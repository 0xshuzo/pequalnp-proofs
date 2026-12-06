import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31228

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 14], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [0, 2], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]

def dom0 : List Nat := [1073741812, 1073725433, 1073709050, 1073741797, 1073741771, 1073741725, 1073741627, 1073741437, 1073741051, 1073740285, 1073738747, 1073735677, 1073729531, 1073733625, 1073725434, 1073643518, 1073545213, 1073348606, 1072955389, 1072168958, 1070596093, 1067450366, 1061158909, 1048575998, 1023410173, 973078526, 872415229, 671088638, 268435453, 536870908]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 18 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 30, ∃ w < 30, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 30) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 30).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 18 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 30) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 30 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 30 ∧ s.testBit y = true}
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 18 < 30) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 30) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 360454, 1073381369, 0, 0), (0, 933881, 1072807942, 0, 0), (0, 360454, 1073373177, 0, 0), (0, 925689, 1072816134, 0, 0), (0, 360454, 1073369081, 0, 0), (0, 921593, 1072820230, 0, 0), (0, 360454, 1073367033, 0, 0), (0, 919545, 1072822278, 0, 0), (0, 360454, 1073366009, 0, 0), (0, 918521, 1072823302, 0, 0), (0, 360454, 1073365497, 0, 0), (0, 918009, 1072823814, 0, 0), (0, 360454, 1073365241, 0, 0), (0, 917753, 1072824070, 0, 0), (0, 360454, 1073365113, 0, 0), (0, 917625, 1072824198, 0, 0), (0, 360454, 1073365049, 0, 0), (0, 917561, 1072824262, 0, 0), (0, 360454, 1073365017, 0, 0), (0, 917529, 1072824294, 0, 0), (0, 360454, 1073365001, 0, 0), (0, 917513, 1072824310, 0, 0), (0, 360454, 1073364993, 0, 0), (0, 917505, 1072824318, 0, 0), (0, 262151, 1073217536, 0, 0), (0, 262151, 536346624, 0, 0), (0, 262151, 267911168, 0, 0), (0, 262151, 133693440, 0, 0), (0, 262151, 66584576, 0, 0), (0, 262151, 33030144, 0, 0), (0, 262151, 16252928, 0, 0), (0, 3932160, 1069809663, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4063232, 1069678591, 0, 0), (0, 4161540, 1069580283, 0, 0), (0, 4161564, 1069580259, 0, 0), (0, 4161652, 1069580171, 0, 0), (0, 4161988, 1069579835, 0, 0), (0, 4163332, 1069578491, 0, 0), (0, 4168708, 1069573115, 0, 0), (0, 4169728, 1069572095, 0, 0), (0, 262151, 7864320, 0, 0), (0, 262150, 1073479673, 0, 0), (0, 278534, 1073463289, 0, 0), (0, 1310726, 1072431097, 0, 0), (0, 17039366, 1056702457, 0, 0), (0, 67371014, 1006370809, 0, 0), (0, 268697606, 805044217, 0, 0), (0, 805568518, 268173305, 0, 0), (0, 1835014, 1071906809, 0, 0), (0, 117702662, 956039161, 0, 0), (0, 470024198, 603717625, 0, 0), (0, 1032185, 1072709638, 0, 0), (0, 475134, 1073266689, 0, 0), (0, 278530, 1073463293, 0, 0), (0, 278538, 1073463285, 0, 0), (0, 278562, 1073463261, 0, 0), (0, 278658, 1073463165, 0, 0), (0, 279042, 1073462781, 0, 0), (0, 280578, 1073461245, 0, 0), (0, 286722, 1073455101, 0, 0), (0, 344066, 1073397757, 0, 0), (0, 475138, 1073266685, 0, 0), (0, 1327106, 1072414717, 0, 0), (0, 17055746, 1056686077, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 67387394, 1006354429, 0, 0), (0, 268713986, 805027837, 0, 0), (0, 805584898, 268156925, 0, 0), (0, 278754, 1073463069, 0, 0), (0, 279426, 1073462397, 0, 0), (0, 282114, 1073459709, 0, 0), (0, 382978, 1073358845, 0, 0), (0, 1851394, 1071890429, 0, 0), (0, 117719042, 956022781, 0, 0), (0, 470040578, 603701245, 0, 0), (0, 786461, 1072824290, 0, 0), (0, 278578, 1073463245, 0, 0), (0, 278578, 1073463237, 0, 0), (0, 4194288, 1069547535, 0, 0), (0, 393170, 1073348653, 0, 0), (0, 278546, 1073463277, 0, 0), (0, 278674, 1073463149, 0, 0), (0, 279058, 1073462765, 0, 0), (0, 280594, 1073461229, 0, 0), (0, 286738, 1073455085, 0, 0), (0, 344082, 1073397741, 0, 0), (0, 279442, 1073462381, 0, 0), (0, 282130, 1073459693, 0, 0), (0, 382994, 1073358829, 0, 0), (0, 278738, 1073463085, 0, 0), (0, 393042, 1073348781, 0, 0), (0, 278610, 1073463213, 0, 0), (0, 279122, 1073462701, 0, 0), (0, 280658, 1073461165, 0, 0), (0, 286802, 1073455021, 0, 0), (0, 344146, 1073397677, 0, 0), (0, 282194, 1073459629, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 383058, 1073358765, 0, 0), (0, 279378, 1073462445, 0, 0), (0, 392530, 1073349293, 0, 0), (0, 278866, 1073462957, 0, 0), (0, 280914, 1073460909, 0, 0), (0, 287058, 1073454765, 0, 0), (0, 344402, 1073397421, 0, 0), (0, 383314, 1073358509, 0, 0), (0, 281938, 1073459885, 0, 0), (0, 390482, 1073351341, 0, 0), (0, 279890, 1073461933, 0, 0), (0, 288082, 1073453741, 0, 0), (0, 345426, 1073396397, 0, 0), (0, 378194, 1073363629, 0, 0), (0, 382290, 1073359533, 0, 0), (0, 292178, 1073449645, 0, 0), (2, 11, 1073359533, 110, 111), (2, 10, 378194, 109, 112), (2, 10, 345426, 108, 113), (2, 10, 288082, 107, 114), (2, 10, 279890, 106, 115), (2, 11, 1073351341, 105, 116), (2, 9, 1073459885, 104, 117), (2, 8, 383314, 103, 118), (2, 8, 344402, 102, 119), (2, 8, 287058, 101, 120), (2, 8, 280914, 100, 121), (2, 8, 278866, 99, 122), (2, 9, 1073349293, 98, 123), (2, 7, 1073462445, 97, 124), (2, 6, 383058, 96, 125), (2, 6, 282194, 95, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 344146, 94, 127), (2, 6, 286802, 93, 128), (2, 6, 280658, 92, 129), (2, 6, 279122, 91, 130), (2, 6, 278610, 90, 131), (2, 7, 1073348781, 89, 132), (2, 5, 1073463085, 88, 133), (2, 4, 382994, 87, 134), (2, 4, 282130, 86, 135), (2, 4, 279442, 85, 136), (2, 4, 344082, 84, 137), (2, 4, 286738, 83, 138), (2, 4, 280594, 82, 139), (2, 4, 279058, 81, 140), (2, 4, 278674, 80, 141), (2, 4, 278546, 79, 142), (2, 5, 1073348653, 78, 143), (2, 21, 4194288, 77, 144), (2, 0, 1073463237, 76, 145), (2, 3, 1073463245, 75, 146), (2, 14, 1072824290, 74, 147), (2, 14, 470040578, 73, 148), (2, 14, 117719042, 72, 149), (2, 14, 1851394, 71, 150), (2, 14, 382978, 70, 151), (2, 14, 282114, 69, 152), (2, 14, 279426, 68, 153), (2, 14, 278754, 67, 154), (2, 14, 805584898, 66, 155), (2, 14, 268713986, 65, 156), (2, 14, 67387394, 64, 157), (2, 14, 17055746, 63, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 1327106, 62, 159), (2, 14, 475138, 61, 160), (2, 14, 344066, 60, 161), (2, 14, 286722, 59, 162), (2, 14, 280578, 58, 163), (2, 14, 279042, 57, 164), (2, 14, 278658, 56, 165), (2, 14, 278562, 55, 166), (2, 14, 278538, 54, 167), (2, 14, 278530, 53, 168), (2, 0, 1073266689, 52, 169), (2, 2, 1072709638, 51, 170), (2, 2, 470024198, 50, 171), (2, 2, 117702662, 49, 172), (2, 2, 1835014, 48, 173), (2, 2, 805568518, 47, 174), (2, 2, 268697606, 46, 175), (2, 2, 67371014, 45, 176), (2, 2, 17039366, 44, 177), (2, 2, 1310726, 43, 178), (2, 2, 278534, 42, 179), (2, 2, 262150, 41, 180), (2, 22, 7864320, 40, 181), (2, 21, 4169728, 39, 182), (2, 21, 4168708, 38, 183), (2, 21, 4163332, 37, 184), (2, 21, 4161988, 36, 185), (2, 21, 4161652, 35, 186), (2, 21, 4161564, 34, 187), (2, 21, 4161540, 33, 188), (2, 21, 4063232, 32, 189), (2, 21, 3932160, 31, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 23, 16252928, 30, 191), (2, 24, 33030144, 29, 192), (2, 25, 66584576, 28, 193), (2, 26, 133693440, 27, 194), (2, 27, 267911168, 26, 195), (2, 28, 536346624, 25, 196), (2, 29, 1073217536, 24, 197), (2, 0, 917505, 23, 198), (2, 0, 1073364993, 22, 199), (2, 3, 917513, 21, 200), (2, 3, 1073365001, 20, 201), (2, 4, 917529, 19, 202), (2, 4, 1073365017, 18, 203), (2, 5, 917561, 17, 204), (2, 5, 1073365049, 16, 205), (2, 6, 917625, 15, 206), (2, 6, 1073365113, 14, 207), (2, 7, 917753, 13, 208), (2, 7, 1073365241, 12, 209), (2, 8, 918009, 11, 210), (2, 8, 1073365497, 10, 211), (2, 9, 918521, 9, 212), (2, 9, 1073366009, 8, 213), (2, 10, 919545, 7, 214), (2, 10, 1073367033, 6, 215), (2, 11, 921593, 5, 216), (2, 11, 1073369081, 4, 217), (2, 12, 925689, 3, 218), (2, 12, 1073373177, 2, 219), (2, 13, 933881, 1, 220), (2, 13, 1073381369, 0, 221)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 30) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 30) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 30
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 30) (hI : Inv m d)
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
    (List.range 30).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 30).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 30).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 30) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 30, (∀ w ∈ m x, w < 30 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 113 222 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 30, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 113 222 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31228

theorem PEqualNP.Outside.L_lib_31228 : let N : List (List ℕ) := [[1, 3], [2, 14], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [0, 2], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]
∀ M : List (List ℕ), M.length = 30 →
  (∀ v : ℕ, v < 30 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 30 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31228.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
