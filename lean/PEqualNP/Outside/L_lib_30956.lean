import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30956

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [0, 19], [0, 1]]

def dom0 : List Nat := [1048568, 1048561, 1048547, 1048519, 1048463, 1048351, 1048127, 1047679, 1046783, 1044991, 1041407, 1034239, 1019903, 991231, 933887, 819199, 589823, 131071, 262142, 524284]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 20) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 20 ∧ s.testBit y = true}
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 699051, 349524, 0, 0), (0, 436907, 87380, 0, 0), (0, 633515, 21844, 0, 0), (0, 944811, 5460, 0, 0), (0, 948907, 1364, 0, 0), (0, 949931, 340, 0, 0), (0, 950187, 84, 0, 0), (0, 262145, 786430, 0, 0), (0, 524289, 524286, 0, 0), (0, 349521, 699054, 0, 0), (0, 436905, 611670, 0, 0), (0, 699049, 349526, 0, 0), (0, 174761, 873814, 0, 0), (0, 436905, 546134, 0, 0), (0, 436905, 529750, 0, 0), (0, 436905, 525654, 0, 0), (0, 436905, 524630, 0, 0), (0, 436905, 524374, 0, 0), (0, 436905, 524294, 0, 0), (0, 3, 1048572, 0, 0), (0, 524291, 524284, 0, 0), (0, 524275, 12, 0, 0), (0, 1048523, 52, 0, 0), (0, 1048363, 212, 0, 0), (0, 1047723, 852, 0, 0), (0, 1045163, 3412, 0, 0), (0, 1034923, 13652, 0, 0), (0, 993963, 54612, 0, 0), (0, 830123, 218452, 0, 0), (0, 174763, 873812, 0, 0), (0, 262147, 786428, 0, 0), (0, 349523, 699052, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 174755, 87388, 0, 0), (0, 174755, 349532, 0, 0), (0, 174755, 873820, 0, 0), (0, 349531, 699044, 0, 0), (0, 174755, 21852, 0, 0), (0, 174755, 5468, 0, 0), (0, 174755, 1372, 0, 0), (0, 174755, 348, 0, 0), (0, 174755, 92, 0, 0), (0, 11, 1048564, 0, 0), (0, 262155, 786420, 0, 0), (0, 524299, 524276, 0, 0), (0, 349515, 699060, 0, 0), (0, 174731, 87412, 0, 0), (0, 174731, 349556, 0, 0), (0, 174731, 873844, 0, 0), (0, 349555, 699020, 0, 0), (0, 349553, 699022, 0, 0), (0, 174731, 21876, 0, 0), (0, 174731, 5492, 0, 0), (0, 174731, 1396, 0, 0), (0, 174731, 372, 0, 0), (0, 174731, 116, 0, 0), (0, 43, 1048532, 0, 0), (0, 262187, 786388, 0, 0), (0, 524331, 524244, 0, 0), (0, 349483, 699092, 0, 0), (0, 174635, 87508, 0, 0), (0, 174635, 349652, 0, 0), (0, 174635, 873940, 0, 0), (0, 349635, 698940, 0, 0), (0, 349643, 698932, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 349611, 698964, 0, 0), (0, 349633, 698942, 0, 0), (0, 174635, 21972, 0, 0), (0, 349307, 699268, 0, 0), (0, 174635, 5588, 0, 0), (0, 174635, 1492, 0, 0), (0, 174635, 468, 0, 0), (0, 171, 1048404, 0, 0), (0, 262315, 786260, 0, 0), (0, 524459, 524116, 0, 0), (0, 349355, 699220, 0, 0), (0, 174251, 87892, 0, 0), (0, 174251, 350036, 0, 0), (0, 174251, 874324, 0, 0), (0, 349955, 698620, 0, 0), (0, 349963, 698612, 0, 0), (0, 349995, 698580, 0, 0), (0, 349867, 698708, 0, 0), (0, 349953, 698622, 0, 0), (0, 348587, 699988, 0, 0), (0, 174251, 22356, 0, 0), (0, 348667, 699908, 0, 0), (0, 174251, 5972, 0, 0), (0, 174251, 1876, 0, 0), (0, 683, 1047892, 0, 0), (0, 262827, 785748, 0, 0), (0, 524971, 523604, 0, 0), (0, 348843, 699732, 0, 0), (0, 172715, 89428, 0, 0), (0, 172715, 351572, 0, 0), (0, 172715, 875860, 0, 0), (0, 351235, 697340, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 351243, 697332, 0, 0), (0, 351275, 697300, 0, 0), (0, 351403, 697172, 0, 0), (0, 350891, 697684, 0, 0), (0, 351233, 697342, 0, 0), (0, 346027, 702548, 0, 0), (0, 345771, 702804, 0, 0), (0, 172035, 24572, 0, 0), (0, 344187, 704388, 0, 0), (0, 172035, 8188, 0, 0), (0, 172035, 4092, 0, 0), (0, 2731, 1045844, 0, 0), (0, 264875, 783700, 0, 0), (0, 527019, 521556, 0, 0), (0, 346795, 701780, 0, 0), (0, 166571, 95572, 0, 0), (0, 166571, 357716, 0, 0), (0, 166571, 882004, 0, 0), (0, 356355, 692220, 0, 0), (0, 356363, 692212, 0, 0), (0, 356395, 692180, 0, 0), (0, 356523, 692052, 0, 0), (0, 357035, 691540, 0, 0), (0, 354987, 693588, 0, 0), (0, 356353, 692222, 0, 0), (0, 335787, 712788, 0, 0), (0, 335531, 713044, 0, 0), (0, 334507, 714068, 0, 0), (0, 163851, 32756, 0, 0), (0, 327803, 720772, 0, 0), (0, 163851, 16372, 0, 0), (0, 425993, 540662, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 163843, 16380, 0, 0), (0, 10923, 1037652, 0, 0), (0, 273067, 775508, 0, 0), (0, 338603, 709972, 0, 0), (0, 141995, 120148, 0, 0), (0, 141995, 382292, 0, 0), (0, 567979, 480596, 0, 0), (0, 305833, 742742, 0, 0), (0, 109227, 415060, 0, 0), (0, 24491, 1024084, 0, 0), (0, 24235, 1024340, 0, 0), (0, 23211, 1025364, 0, 0), (0, 27307, 1021268, 0, 0), (0, 638979, 409596, 0, 0), (0, 638987, 409588, 0, 0), (0, 639019, 409556, 0, 0), (0, 639147, 409428, 0, 0), (0, 639659, 408916, 0, 0), (0, 641707, 406868, 0, 0), (0, 131075, 917500, 0, 0), (0, 305835, 742740, 0, 0), (2, 19, 917500, 147, 148), (2, 11, 641707, 146, 149), (2, 9, 639659, 145, 150), (2, 7, 639147, 144, 151), (2, 5, 639019, 143, 152), (2, 3, 638987, 142, 153), (2, 1, 638979, 141, 154), (2, 12, 1021268, 140, 155), (2, 10, 1025364, 139, 156), (2, 8, 1024340, 138, 157), (2, 6, 1024084, 137, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 415060, 136, 159), (2, 0, 305833, 135, 160), (2, 15, 567979, 134, 161), (2, 18, 382292, 133, 162), (2, 16, 120148, 132, 163), (2, 13, 338603, 131, 164), (2, 13, 273067, 130, 165), (2, 13, 10923, 129, 166), (2, 13, 16380, 128, 167), (2, 13, 540662, 127, 168), (2, 13, 16372, 126, 169), (2, 2, 720772, 125, 170), (2, 14, 32756, 124, 171), (2, 10, 714068, 123, 172), (2, 8, 713044, 122, 173), (2, 6, 712788, 121, 174), (2, 0, 356353, 120, 175), (2, 12, 693588, 119, 176), (2, 9, 357035, 118, 177), (2, 7, 356523, 117, 178), (2, 5, 356395, 116, 179), (2, 3, 356363, 115, 180), (2, 1, 356355, 114, 181), (2, 19, 882004, 113, 182), (2, 18, 357716, 112, 183), (2, 16, 95572, 111, 184), (2, 11, 346795, 110, 185), (2, 11, 527019, 109, 186), (2, 11, 264875, 108, 187), (2, 11, 2731, 107, 188), (2, 11, 4092, 106, 189), (2, 12, 8188, 105, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 704388, 104, 191), (2, 14, 24572, 103, 192), (2, 8, 702804, 102, 193), (2, 6, 702548, 101, 194), (2, 0, 351233, 100, 195), (2, 10, 697684, 99, 196), (2, 7, 351403, 98, 197), (2, 5, 351275, 97, 198), (2, 3, 351243, 96, 199), (2, 1, 351235, 95, 200), (2, 19, 875860, 94, 201), (2, 18, 351572, 93, 202), (2, 16, 89428, 92, 203), (2, 9, 348843, 91, 204), (2, 9, 524971, 90, 205), (2, 9, 262827, 89, 206), (2, 9, 683, 88, 207), (2, 10, 1876, 87, 208), (2, 12, 5972, 86, 209), (2, 2, 699908, 85, 210), (2, 14, 22356, 84, 211), (2, 6, 699988, 83, 212), (2, 0, 349953, 82, 213), (2, 8, 698708, 81, 214), (2, 5, 349995, 80, 215), (2, 3, 349963, 79, 216), (2, 1, 349955, 78, 217), (2, 19, 874324, 77, 218), (2, 18, 350036, 76, 219), (2, 16, 87892, 75, 220), (2, 7, 349355, 74, 221), (2, 7, 524459, 73, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 262315, 72, 223), (2, 7, 171, 71, 224), (2, 8, 468, 70, 225), (2, 10, 1492, 69, 226), (2, 12, 5588, 68, 227), (2, 2, 699268, 67, 228), (2, 14, 21972, 66, 229), (2, 0, 349633, 65, 230), (2, 6, 698964, 64, 231), (2, 3, 349643, 63, 232), (2, 1, 349635, 62, 233), (2, 19, 873940, 61, 234), (2, 18, 349652, 60, 235), (2, 16, 87508, 59, 236), (2, 5, 349483, 58, 237), (2, 5, 524331, 57, 238), (2, 5, 262187, 56, 239), (2, 5, 43, 55, 240), (2, 6, 116, 54, 241), (2, 8, 372, 53, 242), (2, 10, 1396, 52, 243), (2, 12, 5492, 51, 244), (2, 14, 21876, 50, 245), (2, 0, 349553, 49, 246), (2, 1, 349555, 48, 247), (2, 19, 873844, 47, 248), (2, 18, 349556, 46, 249), (2, 16, 87412, 45, 250), (2, 3, 349515, 44, 251), (2, 3, 524299, 43, 252), (2, 3, 262155, 42, 253), (2, 3, 11, 41, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 92, 40, 255), (2, 8, 348, 39, 256), (2, 10, 1372, 38, 257), (2, 12, 5468, 37, 258), (2, 14, 21852, 36, 259), (2, 2, 699044, 35, 260), (2, 19, 873820, 34, 261), (2, 18, 349532, 33, 262), (2, 16, 87388, 32, 263), (2, 1, 349523, 31, 264), (2, 1, 262147, 30, 265), (2, 19, 873812, 29, 266), (2, 17, 218452, 28, 267), (2, 15, 54612, 27, 268), (2, 13, 13652, 26, 269), (2, 11, 3412, 25, 270), (2, 9, 852, 24, 271), (2, 7, 212, 23, 272), (2, 5, 52, 22, 273), (2, 3, 12, 21, 274), (2, 1, 524291, 20, 275), (2, 1, 3, 19, 276), (2, 2, 524294, 18, 277), (2, 6, 524374, 17, 278), (2, 8, 524630, 16, 279), (2, 10, 525654, 15, 280), (2, 12, 529750, 14, 281), (2, 14, 546134, 13, 282), (2, 17, 174761, 12, 283), (2, 18, 349526, 11, 284), (2, 16, 611670, 10, 285), (2, 0, 349521, 9, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 524289, 8, 287), (2, 0, 262145, 7, 288), (2, 6, 84, 6, 289), (2, 8, 340, 5, 290), (2, 10, 1364, 4, 291), (2, 12, 5460, 3, 292), (2, 14, 21844, 2, 293), (2, 16, 87380, 1, 294), (2, 18, 349524, 0, 295)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 20) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 20) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 20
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 20) (hI : Inv m d)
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
    (List.range 20).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 20).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 20).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 20) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 20, (∀ w ∈ m x, w < 20 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 150 296 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 150 296 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30956

theorem PEqualNP.Outside.L_lib_30956 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [0, 19], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30956.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
