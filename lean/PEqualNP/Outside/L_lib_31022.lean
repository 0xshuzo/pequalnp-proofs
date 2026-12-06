import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31022

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 13], [4, 14], [5, 16], [6, 17], [7, 8], [8, 9], [9, 10], [10, 11], [11, 18], [12, 19], [0, 1], [3, 4], [4, 15], [4, 5], [5, 6], [6, 7], [11, 12], [12, 20, 22], [0, 21], [0, 12], [0, 21]]

def dom0 : List Nat := [8388600, 8388593, 8380403, 8372199, 8323023, 8257439, 8388159, 8387711, 8386815, 8385023, 8123391, 7858175, 8384508, 8380391, 8339439, 8355791, 8322975, 8257343, 8120319, 5246976, 5242878, 6287358, 2097150]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 11 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 23) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 23 ∧ s.testBit y = true}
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 11 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1649493, 6739114, 0, 0), (0, 1648853, 6739754, 0, 0), (0, 4795093, 3593514, 0, 0), (0, 4795221, 3593386, 0, 0), (0, 1648853, 6608682, 0, 0), (0, 4794581, 3462954, 0, 0), (0, 1650005, 6738602, 0, 0), (0, 4795733, 3592874, 0, 0), (0, 1648885, 6608650, 0, 0), (0, 1649333, 6739274, 0, 0), (0, 1779765, 6608842, 0, 0), (0, 1714869, 6673738, 0, 0), (0, 4794613, 3462922, 0, 0), (0, 1648981, 6739626, 0, 0), (0, 7940437, 448170, 0, 0), (0, 1648885, 6575882, 0, 0), (0, 1649333, 6706506, 0, 0), (0, 1779765, 6576074, 0, 0), (0, 1714869, 6640970, 0, 0), (0, 4794613, 3430154, 0, 0), (0, 1648885, 6559498, 0, 0), (0, 1649333, 6690122, 0, 0), (0, 1779765, 6559690, 0, 0), (0, 1714869, 6624586, 0, 0), (0, 4794613, 3413770, 0, 0), (0, 1648725, 6739882, 0, 0), (0, 1649237, 6739370, 0, 0), (0, 1650261, 6738346, 0, 0), (0, 7940181, 448426, 0, 0), (0, 1681661, 6559490, 0, 0), (0, 1682109, 6690114, 0, 0), (0, 1812541, 6559682, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1747629, 6640978, 0, 0), (0, 1731245, 6657362, 0, 0), (0, 1632269, 6756338, 0, 0), (0, 1755821, 6632786, 0, 0), (0, 4827389, 3413762, 0, 0), (0, 530435, 518140, 0, 0), (0, 187050, 8201557, 0, 0), (0, 7944277, 444330, 0, 0), (0, 7944533, 444074, 0, 0), (0, 7944213, 444394, 0, 0), (0, 7944725, 443882, 0, 0), (0, 7945749, 442858, 0, 0), (0, 7944853, 443754, 0, 0), (0, 7945109, 443498, 0, 0), (0, 8075285, 313322, 0, 0), (0, 7878677, 509930, 0, 0), (0, 7879189, 509418, 0, 0), (0, 7880213, 508394, 0, 0), (0, 7879317, 509290, 0, 0), (0, 7879573, 509034, 0, 0), (0, 8010389, 378218, 0, 0), (0, 7878661, 509946, 0, 0), (0, 7879173, 509434, 0, 0), (0, 7880197, 508410, 0, 0), (0, 8010469, 378138, 0, 0), (0, 7879557, 509050, 0, 0), (0, 8026789, 361818, 0, 0), (0, 7911429, 477178, 0, 0), (0, 8075941, 312666, 0, 0), (0, 7870469, 518138, 0, 0), (0, 7870981, 517626, 0, 0), (0, 7872005, 516602, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8002277, 386330, 0, 0), (0, 7871365, 517242, 0, 0), (0, 8051365, 337242, 0, 0), (0, 8067749, 320858, 0, 0), (0, 7870465, 518142, 0, 0), (0, 7870977, 517630, 0, 0), (0, 7872001, 516606, 0, 0), (0, 8116985, 271622, 0, 0), (0, 7871361, 517246, 0, 0), (0, 8059561, 329046, 0, 0), (0, 3672064, 4716543, 0, 0), (0, 3672576, 4716031, 0, 0), (0, 3673600, 4715007, 0, 0), (0, 7866368, 522239, 0, 0), (0, 3926782, 4461825, 0, 0), (0, 3672960, 4715647, 0, 0), (0, 6909, 8135938, 0, 0), (0, 15093, 8242442, 0, 0), (0, 15093, 8144138, 0, 0), (0, 15093, 8127754, 0, 0), (0, 80597, 8308010, 0, 0), (0, 80597, 8176938, 0, 0), (0, 80725, 8307882, 0, 0), (0, 81237, 8307370, 0, 0), (0, 1574912, 6813695, 0, 0), (0, 1575424, 6813183, 0, 0), (0, 1575936, 6812671, 0, 0), (0, 1829630, 6558977, 0, 0), (0, 1575808, 6812799, 0, 0), (0, 4720640, 3667967, 0, 0), (0, 4721152, 3667455, 0, 0), (0, 4721664, 3666943, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4975358, 3413249, 0, 0), (0, 4721536, 3667071, 0, 0), (0, 2560, 8386047, 0, 0), (0, 3072, 8385535, 0, 0), (0, 256766, 8131841, 0, 0), (0, 2944, 8385663, 0, 0), (0, 6144, 8382463, 0, 0), (0, 2051, 8386556, 0, 0), (0, 6656, 8381951, 0, 0), (0, 7168, 8381439, 0, 0), (0, 530432, 7858175, 0, 0), (0, 2103296, 6285311, 0, 0), (0, 2099203, 6289404, 0, 0), (0, 252664, 8135943, 0, 0), (0, 7040, 8381567, 0, 0), (0, 195240, 8193367, 0, 0), (0, 3151872, 5236735, 0, 0), (0, 1574915, 6813692, 0, 0), (2, 12, 3151872, 112, 113), (2, 12, 195240, 111, 114), (2, 12, 7040, 110, 115), (2, 12, 252664, 109, 116), (2, 11, 2099203, 108, 117), (2, 12, 2103296, 107, 118), (2, 12, 530432, 106, 119), (2, 12, 7168, 105, 120), (2, 12, 6656, 104, 121), (2, 11, 2051, 103, 122), (2, 12, 6144, 102, 123), (2, 11, 2944, 101, 124), (2, 11, 256766, 100, 125), (2, 11, 3072, 99, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 2560, 98, 127), (2, 22, 4721536, 97, 128), (2, 22, 4975358, 96, 129), (2, 22, 4721664, 95, 130), (2, 22, 4721152, 94, 131), (2, 22, 4720640, 93, 132), (2, 20, 1575808, 92, 133), (2, 20, 1829630, 91, 134), (2, 20, 1575936, 90, 135), (2, 20, 1575424, 89, 136), (2, 20, 1574912, 88, 137), (2, 9, 8307370, 87, 138), (2, 7, 8307882, 86, 139), (2, 5, 8176938, 85, 140), (2, 17, 8308010, 84, 141), (2, 3, 8127754, 83, 142), (2, 14, 8144138, 82, 143), (2, 15, 8242442, 81, 144), (2, 1, 8135938, 80, 145), (2, 21, 3672960, 79, 146), (2, 21, 3926782, 78, 147), (2, 21, 7866368, 77, 148), (2, 21, 3673600, 76, 149), (2, 21, 3672576, 75, 150), (2, 21, 3672064, 74, 151), (2, 0, 8059561, 73, 152), (2, 0, 7871361, 72, 153), (2, 0, 8116985, 71, 154), (2, 0, 7872001, 70, 155), (2, 0, 7870977, 69, 156), (2, 0, 7870465, 68, 157), (2, 2, 8067749, 67, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 8051365, 66, 159), (2, 2, 7871365, 65, 160), (2, 2, 8002277, 64, 161), (2, 2, 7872005, 63, 162), (2, 2, 7870981, 62, 163), (2, 2, 7870469, 61, 164), (2, 13, 8075941, 60, 165), (2, 13, 7911429, 59, 166), (2, 13, 8026789, 58, 167), (2, 13, 7879557, 57, 168), (2, 13, 8010469, 56, 169), (2, 13, 7880197, 55, 170), (2, 13, 7879173, 54, 171), (2, 13, 7878661, 53, 172), (2, 4, 8010389, 52, 173), (2, 4, 7879573, 51, 174), (2, 4, 7879317, 50, 175), (2, 4, 7880213, 49, 176), (2, 4, 7879189, 48, 177), (2, 4, 7878677, 47, 178), (2, 16, 8075285, 46, 179), (2, 16, 7945109, 45, 180), (2, 16, 7944853, 44, 181), (2, 16, 7945749, 43, 182), (2, 16, 7944725, 42, 183), (2, 16, 7944213, 41, 184), (2, 8, 7944533, 40, 185), (2, 6, 7944277, 39, 186), (2, 18, 8201557, 38, 187), (2, 18, 518140, 37, 188), (2, 1, 3413762, 36, 189), (2, 1, 6632786, 35, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 6756338, 34, 191), (2, 1, 6657362, 33, 192), (2, 1, 6640978, 32, 193), (2, 1, 6559682, 31, 194), (2, 1, 6690114, 30, 195), (2, 1, 6559490, 29, 196), (2, 6, 7940181, 28, 197), (2, 6, 1650261, 27, 198), (2, 6, 1649237, 26, 199), (2, 6, 1648725, 25, 200), (2, 3, 3413770, 24, 201), (2, 3, 6624586, 23, 202), (2, 3, 6559690, 22, 203), (2, 3, 6690122, 21, 204), (2, 3, 6559498, 20, 205), (2, 14, 3430154, 19, 206), (2, 14, 6640970, 18, 207), (2, 14, 6576074, 17, 208), (2, 14, 6706506, 16, 209), (2, 14, 6575882, 15, 210), (2, 8, 7940437, 14, 211), (2, 8, 1648981, 13, 212), (2, 15, 3462922, 12, 213), (2, 15, 6673738, 11, 214), (2, 15, 6608842, 10, 215), (2, 15, 6739274, 9, 216), (2, 15, 6608650, 8, 217), (2, 9, 3592874, 7, 218), (2, 9, 6738602, 6, 219), (2, 5, 3462954, 5, 220), (2, 5, 6608682, 4, 221), (2, 7, 3593386, 3, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 3593514, 2, 223), (2, 17, 6739754, 1, 224), (2, 7, 6739114, 0, 225)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 23) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 23) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 23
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 23) (hI : Inv m d)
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
    (List.range 23).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 23).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 23).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 23) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 23, (∀ w ∈ m x, w < 23 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 115 226 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 115 226 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31022

theorem PEqualNP.Outside.L_lib_31022 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 13], [4, 14], [5, 16], [6, 17], [7, 8], [8, 9], [9, 10], [10, 11], [11, 18], [12, 19], [0, 1], [3, 4], [4, 15], [4, 5], [5, 6], [6, 7], [11, 12], [12, 20, 22], [0, 21], [0, 12], [0, 21]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31022.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
