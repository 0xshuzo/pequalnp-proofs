import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30985

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 7], [3, 4], [4, 13], [0, 17], [1, 6], [1, 2], [2, 8], [3, 9], [2, 10], [3, 11], [2, 12], [2, 3], [4, 14, 23], [0, 15], [4, 16], [0, 4], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [0, 1], [0, 15]]

def dom0 : List Nat := [16777180, 16777081, 16777187, 16768999, 16646126, 16777117, 16777145, 16776827, 16776439, 16775675, 16774135, 16771067, 16773107, 8405008, 16728062, 16678895, 16711662, 16383998, 15990781, 15204350, 13631485, 10485758, 12582908, 8355838]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 24, ∃ w < 24, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 24) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 24).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 13 && b.testBit 15 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 24) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 24 ∧ s.testBit y = true}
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
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 13 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 15 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 24685, 16752530, 0, 0), (0, 8396909, 8380306, 0, 0), (0, 401818, 16375397, 0, 0), (0, 24677, 16752538, 0, 0), (0, 24685, 16748434, 0, 0), (0, 8396909, 8376210, 0, 0), (0, 24685, 16746386, 0, 0), (0, 8396909, 8374162, 0, 0), (0, 24685, 16745362, 0, 0), (0, 8396909, 8373138, 0, 0), (0, 24685, 16744850, 0, 0), (0, 8396909, 8372626, 0, 0), (0, 24685, 16744594, 0, 0), (0, 8396909, 8372370, 0, 0), (0, 24685, 16744466, 0, 0), (0, 8396909, 8372242, 0, 0), (0, 401430, 16367713, 0, 0), (0, 24673, 16752542, 0, 0), (0, 24681, 16752534, 0, 0), (0, 28769, 16748446, 0, 0), (0, 25065, 16752150, 0, 0), (0, 32617, 16744598, 0, 0), (0, 24591, 16744560, 0, 0), (0, 24971, 16752244, 0, 0), (0, 32739, 16744476, 0, 0), (0, 32619, 16744596, 0, 0), (0, 8396815, 8372336, 0, 0), (0, 8266008, 8511207, 0, 0), (0, 8266008, 8503523, 0, 0), (0, 8266008, 8503395, 0, 0), (0, 24591, 12550256, 0, 0), (0, 24971, 12557940, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 32739, 12550172, 0, 0), (0, 32523, 12550388, 0, 0), (0, 8396815, 4178032, 0, 0), (0, 401430, 16367649, 0, 0), (0, 24609, 16752606, 0, 0), (0, 24617, 16752598, 0, 0), (0, 25001, 16752214, 0, 0), (0, 26409, 16750806, 0, 0), (0, 31785, 16745430, 0, 0), (0, 24591, 10453104, 0, 0), (0, 24971, 10460788, 0, 0), (0, 32739, 10453020, 0, 0), (0, 32523, 10453236, 0, 0), (0, 8396815, 2080880, 0, 0), (0, 401430, 16367617, 0, 0), (0, 24577, 16752638, 0, 0), (0, 24585, 16752630, 0, 0), (0, 24969, 16752246, 0, 0), (0, 26377, 16750838, 0, 0), (0, 31753, 16745462, 0, 0), (0, 24591, 9404528, 0, 0), (0, 24971, 9412212, 0, 0), (0, 32739, 9404444, 0, 0), (0, 32523, 9404660, 0, 0), (0, 8396815, 1032304, 0, 0), (0, 24591, 8880240, 0, 0), (0, 24971, 8887924, 0, 0), (0, 32739, 8880156, 0, 0), (0, 32523, 8880372, 0, 0), (0, 8396815, 508016, 0, 0), (0, 24591, 8618000, 0, 0), (0, 24971, 8625780, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 32739, 8618012, 0, 0), (0, 32523, 8618228, 0, 0), (0, 8396815, 245776, 0, 0), (0, 8215, 8437760, 0, 0), (0, 8208, 16769007, 0, 0), (0, 8216, 16768999, 0, 0), (0, 9240, 16767975, 0, 0), (0, 15384, 16761831, 0, 0), (0, 418063, 8486928, 0, 0), (0, 8527873, 8249342, 0, 0), (0, 24971, 8494708, 0, 0), (0, 8527973, 8249242, 0, 0), (0, 8527969, 8249246, 0, 0), (0, 8527905, 8249310, 0, 0), (0, 139288, 16637927, 0, 0), (0, 32523, 8487156, 0, 0), (0, 8659215, 114704, 0, 0), (0, 24576, 16752639, 0, 0), (0, 24584, 16752631, 0, 0), (0, 32654, 16744561, 0, 0), (0, 25002, 16752213, 0, 0), (0, 25034, 16752181, 0, 0), (0, 418186, 16359029, 0, 0), (0, 1859978, 14917237, 0, 0), (0, 3170698, 13606517, 0, 0), (0, 4219144, 12558071, 0, 0), (0, 8675415, 98304, 0, 0), (0, 270423, 8503296, 0, 0), (0, 8396800, 8380415, 0, 0), (0, 8396808, 8380407, 0, 0), (0, 8404878, 8372337, 0, 0), (0, 8397226, 8379989, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8397258, 8379957, 0, 0), (0, 8790410, 7986805, 0, 0), (0, 10232202, 6545013, 0, 0), (0, 11542922, 5234293, 0, 0), (0, 12591368, 4185847, 0, 0), (0, 8265756, 8511459, 0, 0), (0, 24591, 16752624, 0, 0), (0, 8266008, 8511203, 0, 0), (0, 24715, 16752500, 0, 0), (2, 7, 8511203, 103, 104), (2, 12, 16752624, 102, 105), (2, 22, 8265756, 101, 106), (0, 409490, 16367725, 0, 0), (0, 8413301, 8363914, 0, 0), (0, 8478837, 8298378, 0, 0), (0, 8273680, 8503535, 0, 0), (0, 8142738, 8634477, 0, 0), (0, 8265752, 8511463, 0, 0), (0, 4071448, 12705767, 0, 0), (0, 24591, 16748528, 0, 0), (0, 9199729, 7446406, 0, 0), (0, 1974296, 14802919, 0, 0), (0, 409242, 16367973, 0, 0), (0, 401562, 16375653, 0, 0), (0, 32387, 16744828, 0, 0), (2, 7, 401562, 119, 120), (2, 8, 16367973, 118, 121), (2, 20, 1974296, 117, 122), (2, 16, 7446406, 116, 123), (2, 11, 16748528, 115, 124), (2, 21, 4071448, 114, 125), (2, 22, 8265752, 113, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 139674, 16637541, 0, 0), (0, 8003864, 8773351, 0, 0), (2, 17, 139674, 128, 129), (2, 2, 7380870, 127, 130), (2, 3, 8634477, 112, 131), (2, 3, 8503535, 111, 132), (2, 15, 8298378, 110, 133), (2, 16, 8363914, 109, 134), (2, 3, 16367725, 108, 135), (2, 12, 8511459, 107, 136), (2, 23, 12591368, 100, 137), (2, 23, 11542922, 99, 138), (2, 23, 10232202, 98, 139), (2, 23, 8790410, 97, 140), (2, 23, 8397258, 96, 141), (2, 23, 8397226, 95, 142), (2, 23, 8404878, 94, 143), (2, 23, 8396808, 93, 144), (2, 23, 8396800, 92, 145), (2, 16, 8503296, 91, 146), (2, 16, 98304, 90, 147), (2, 14, 4219144, 89, 148), (2, 14, 3170698, 88, 149), (2, 14, 1859978, 87, 150), (2, 14, 418186, 86, 151), (2, 14, 25034, 85, 152), (2, 14, 25002, 84, 153), (2, 14, 32654, 83, 154), (2, 14, 24584, 82, 155), (2, 14, 24576, 81, 156), (2, 4, 114704, 80, 157), (2, 4, 8487156, 79, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 139288, 78, 159), (2, 5, 8527905, 77, 160), (2, 6, 8527969, 76, 161), (2, 2, 8527973, 75, 162), (2, 4, 8494708, 74, 163), (2, 0, 8527873, 73, 164), (2, 4, 8486928, 72, 165), (2, 4, 15384, 71, 166), (2, 4, 9240, 70, 167), (2, 4, 8216, 69, 168), (2, 4, 8208, 68, 169), (2, 15, 8437760, 67, 170), (2, 17, 245776, 66, 171), (2, 17, 8618228, 65, 172), (2, 17, 8618012, 64, 173), (2, 17, 8625780, 63, 174), (2, 17, 8618000, 62, 175), (2, 18, 508016, 61, 176), (2, 18, 8880372, 60, 177), (2, 18, 8880156, 59, 178), (2, 18, 8887924, 58, 179), (2, 18, 8880240, 57, 180), (2, 19, 1032304, 56, 181), (2, 19, 9404660, 55, 182), (2, 19, 9404444, 54, 183), (2, 19, 9412212, 53, 184), (2, 19, 9404528, 52, 185), (2, 0, 31753, 51, 186), (2, 0, 26377, 50, 187), (2, 0, 24969, 49, 188), (2, 0, 24585, 48, 189), (2, 0, 24577, 47, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 16367617, 46, 191), (2, 20, 2080880, 45, 192), (2, 20, 10453236, 44, 193), (2, 20, 10453020, 43, 194), (2, 20, 10460788, 42, 195), (2, 20, 10453104, 41, 196), (2, 5, 31785, 40, 197), (2, 5, 26409, 39, 198), (2, 5, 25001, 38, 199), (2, 5, 24617, 37, 200), (2, 5, 24609, 36, 201), (2, 5, 16367649, 35, 202), (2, 21, 4178032, 34, 203), (2, 21, 12550388, 33, 204), (2, 21, 12550172, 32, 205), (2, 21, 12557940, 31, 206), (2, 21, 12550256, 30, 207), (2, 1, 8503395, 29, 208), (2, 7, 8503523, 28, 209), (2, 2, 8511207, 27, 210), (2, 22, 8372336, 26, 211), (2, 22, 16744596, 25, 212), (2, 22, 16744476, 24, 213), (2, 22, 16752244, 23, 214), (2, 22, 16744560, 22, 215), (2, 6, 32617, 21, 216), (2, 6, 25065, 20, 217), (2, 6, 28769, 19, 218), (2, 6, 24681, 18, 219), (2, 6, 24673, 17, 220), (2, 6, 16367713, 16, 221), (2, 1, 8372242, 15, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 16744466, 14, 223), (2, 7, 8372370, 13, 224), (2, 7, 16744594, 12, 225), (2, 8, 8372626, 11, 226), (2, 8, 16744850, 10, 227), (2, 9, 8373138, 9, 228), (2, 9, 16745362, 8, 229), (2, 10, 8374162, 7, 230), (2, 10, 16746386, 6, 231), (2, 11, 8376210, 5, 232), (2, 11, 16748434, 4, 233), (2, 2, 24677, 3, 234), (2, 2, 16375397, 2, 235), (2, 12, 8380306, 1, 236), (2, 12, 16752530, 0, 237)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 24) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 24) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 24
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
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 24) (hI : Inv m d)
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
    (List.range 24).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 24).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 24).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 24) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 24, (∀ w ∈ m x, w < 24 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 117 238 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 117 238 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30985

theorem PEqualNP.Outside.L_lib_30985 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 13], [0, 17], [1, 6], [1, 2], [2, 8], [3, 9], [2, 10], [3, 11], [2, 12], [2, 3], [4, 14, 23], [0, 15], [4, 16], [0, 4], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [0, 1], [0, 15]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30985.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
