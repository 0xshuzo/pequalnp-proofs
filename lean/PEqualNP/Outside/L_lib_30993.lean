import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30993

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 8], [3, 10], [4, 15], [5, 16], [6, 17], [0, 18], [1, 2], [2, 9, 21], [2, 3], [3, 11], [4, 12], [3, 13], [4, 14], [3, 4], [4, 5], [5, 6], [0, 6], [0, 19], [1, 20], [0, 1], [2, 3]]

def dom0 : List Nat := [4194172, 4194041, 4193267, 4161511, 4128719, 4063135, 3932094, 4194169, 2097668, 4193779, 4191223, 4188143, 4182007, 4169711, 4177895, 4161487, 4128671, 4063166, 3407870, 2621437, 3145724, 2097139]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 20 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 20 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 68821, 4125482, 0, 0), (0, 3317, 3994378, 0, 0), (0, 134325, 4059978, 0, 0), (0, 199860, 3994443, 0, 0), (0, 787322, 3341445, 0, 0), (0, 2883962, 1244805, 0, 0), (0, 852826, 3341477, 0, 0), (0, 163896, 4030407, 0, 0), (0, 3317, 3961610, 0, 0), (0, 134325, 4027210, 0, 0), (0, 199860, 3961675, 0, 0), (0, 787322, 3325061, 0, 0), (0, 2883962, 1228421, 0, 0), (0, 852826, 3325093, 0, 0), (0, 787322, 3316869, 0, 0), (0, 2883962, 1220229, 0, 0), (0, 852826, 3316901, 0, 0), (0, 787322, 3312773, 0, 0), (0, 2883962, 1216133, 0, 0), (0, 852826, 3312805, 0, 0), (0, 787322, 3277957, 0, 0), (0, 2883962, 1181317, 0, 0), (0, 852826, 3310757, 0, 0), (0, 787322, 3276933, 0, 0), (0, 2883962, 1180293, 0, 0), (0, 852826, 3309733, 0, 0), (0, 253, 1835778, 0, 0), (0, 852850, 3341453, 0, 0), (0, 861042, 3333261, 0, 0), (0, 877426, 3316877, 0, 0), (0, 131261, 1933122, 0, 0), (0, 199860, 1835843, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 885586, 3308717, 0, 0), (0, 852080, 3342223, 0, 0), (0, 860272, 3334031, 0, 0), (0, 876656, 3317647, 0, 0), (0, 854096, 3340207, 0, 0), (0, 884816, 3309487, 0, 0), (0, 855124, 3339179, 0, 0), (0, 855252, 3339051, 0, 0), (0, 855636, 3338667, 0, 0), (0, 866384, 3327919, 0, 0), (0, 2952276, 1242027, 0, 0), (0, 253, 3932418, 0, 0), (0, 2949490, 1244813, 0, 0), (0, 2957682, 1236621, 0, 0), (0, 2974066, 1220237, 0, 0), (0, 131261, 4029762, 0, 0), (0, 883804, 3310499, 0, 0), (0, 199860, 3932483, 0, 0), (0, 2982226, 1212077, 0, 0), (0, 786558, 3277697, 0, 0), (0, 164025, 4030278, 0, 0), (0, 3112945, 1081358, 0, 0), (0, 3112945, 1048590, 0, 0), (0, 855126, 3339177, 0, 0), (0, 883030, 3311273, 0, 0), (0, 3083249, 1111054, 0, 0), (0, 3083249, 1078286, 0, 0), (0, 3083249, 1049606, 0, 0), (0, 3083249, 1048582, 0, 0), (0, 327792, 3866511, 0, 0), (0, 392316, 3801987, 0, 0), (0, 330964, 3863339, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 331348, 3862955, 0, 0), (0, 2427988, 1766315, 0, 0), (0, 253, 1835010, 0, 0), (0, 852082, 3342221, 0, 0), (0, 860274, 3334029, 0, 0), (0, 876658, 3317645, 0, 0), (0, 199860, 1835075, 0, 0), (0, 854098, 3340205, 0, 0), (0, 884818, 3309485, 0, 0), (0, 855122, 3339181, 0, 0), (0, 855380, 3338923, 0, 0), (0, 331092, 3863211, 0, 0), (0, 866386, 3327917, 0, 0), (0, 985329, 3147526, 0, 0), (0, 985329, 3146502, 0, 0), (0, 65648, 4128655, 0, 0), (0, 130172, 4064131, 0, 0), (0, 68820, 4125483, 0, 0), (0, 68948, 4125355, 0, 0), (0, 69204, 4125099, 0, 0), (0, 2165844, 2028459, 0, 0), (0, 786558, 1179649, 0, 0), (0, 3145597, 1048706, 0, 0), (0, 3015290, 1080709, 0, 0), (0, 3015290, 1064325, 0, 0), (0, 3015290, 1056133, 0, 0), (0, 3015290, 1052037, 0, 0), (0, 163897, 4030406, 0, 0), (0, 164665, 4029638, 0, 0), (0, 3112053, 1049474, 0, 0), (0, 3112053, 1082250, 0, 0), (0, 3112053, 1049482, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2261049, 1933254, 0, 0), (0, 1014901, 3146114, 0, 0), (0, 3015538, 1113229, 0, 0), (0, 3015538, 1080461, 0, 0), (0, 789622, 3339017, 0, 0), (0, 882806, 3311369, 0, 0), (0, 199860, 1835073, 0, 0), (0, 67709, 4096898, 0, 0), (0, 199732, 1835201, 0, 0), (0, 67825, 4126478, 0, 0), (0, 67825, 3933958, 0, 0), (0, 198704, 3934151, 0, 0), (0, 67825, 3932934, 0, 0), (0, 198704, 3933127, 0, 0), (0, 96373, 1835008, 0, 0), (0, 198704, 1835072, 0, 0), (0, 2228795, 1900608, 0, 0), (0, 24, 4194279, 0, 0), (0, 2064, 4192239, 0, 0), (0, 8208, 4186095, 0, 0), (0, 16400, 4177903, 0, 0), (0, 32784, 4161519, 0, 0), (0, 157, 4194146, 0, 0), (0, 3348, 4190955, 0, 0), (0, 536, 4193767, 0, 0), (0, 7196, 4187107, 0, 0), (0, 134293, 4060010, 0, 0), (0, 294045, 3900258, 0, 0), (0, 2097176, 2097127, 0, 0), (0, 48, 4194255, 0, 0), (0, 56, 4194247, 0, 0), (0, 2096, 4192207, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8240, 4186063, 0, 0), (0, 16432, 4177871, 0, 0), (0, 32824, 4161479, 0, 0), (0, 65584, 4128719, 0, 0), (0, 196688, 3997615, 0, 0), (0, 96309, 4097994, 0, 0), (0, 96341, 3966890, 0, 0), (2, 5, 96309, 133, 134), (2, 6, 196688, 132, 135), (2, 5, 65584, 131, 136), (2, 5, 32824, 130, 137), (2, 5, 16432, 129, 138), (2, 5, 8240, 128, 139), (2, 5, 2096, 127, 140), (2, 5, 56, 126, 141), (2, 5, 48, 125, 142), (2, 4, 2097176, 124, 143), (2, 4, 294045, 123, 144), (2, 4, 134293, 122, 145), (2, 4, 7196, 121, 146), (2, 4, 536, 120, 147), (2, 4, 3348, 119, 148), (2, 4, 157, 118, 149), (2, 4, 32784, 117, 150), (2, 4, 16400, 116, 151), (2, 4, 8208, 115, 152), (2, 4, 2064, 114, 153), (2, 4, 24, 113, 154), (2, 20, 1900608, 112, 155), (2, 20, 1835072, 111, 156), (2, 20, 1835008, 110, 157), (2, 2, 3933127, 109, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 3932934, 108, 159), (2, 10, 3934151, 107, 160), (2, 10, 3933958, 106, 161), (2, 17, 4126478, 105, 162), (2, 7, 1835201, 104, 163), (2, 17, 4096898, 103, 164), (2, 0, 1835073, 102, 165), (2, 0, 3311369, 101, 166), (2, 0, 3339017, 100, 167), (2, 3, 1080461, 99, 168), (2, 15, 1113229, 98, 169), (2, 21, 3146114, 97, 170), (2, 0, 2261049, 96, 171), (2, 3, 1049482, 95, 172), (2, 15, 1082250, 94, 173), (2, 9, 1049474, 93, 174), (2, 0, 164665, 92, 175), (2, 0, 163897, 91, 176), (2, 11, 1052037, 90, 177), (2, 12, 1056133, 89, 178), (2, 13, 1064325, 88, 179), (2, 14, 1080709, 87, 180), (2, 1, 1048706, 86, 181), (2, 0, 1179649, 85, 182), (2, 6, 2165844, 84, 183), (2, 6, 69204, 83, 184), (2, 6, 68948, 82, 185), (2, 6, 68820, 81, 186), (2, 6, 130172, 80, 187), (2, 6, 65648, 79, 188), (2, 2, 3146502, 78, 189), (2, 10, 3147526, 77, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 866386, 76, 191), (2, 18, 331092, 75, 192), (2, 19, 855380, 74, 193), (2, 1, 855122, 73, 194), (2, 1, 884818, 72, 195), (2, 1, 854098, 71, 196), (2, 1, 1835075, 70, 197), (2, 1, 876658, 69, 198), (2, 1, 860274, 68, 199), (2, 1, 852082, 67, 200), (2, 1, 1835010, 66, 201), (2, 18, 2427988, 65, 202), (2, 18, 331348, 64, 203), (2, 18, 330964, 63, 204), (2, 18, 392316, 62, 205), (2, 18, 327792, 61, 206), (2, 2, 1048582, 60, 207), (2, 10, 1049606, 59, 208), (2, 3, 1078286, 58, 209), (2, 15, 1111054, 57, 210), (2, 7, 3311273, 56, 211), (2, 7, 3339177, 55, 212), (2, 3, 1048590, 54, 213), (2, 15, 1081358, 53, 214), (2, 7, 164025, 52, 215), (2, 7, 3277697, 51, 216), (2, 21, 2982226, 50, 217), (2, 21, 3932483, 49, 218), (2, 19, 883804, 48, 219), (2, 21, 4029762, 47, 220), (2, 21, 2974066, 46, 221), (2, 21, 2957682, 45, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 21, 2949490, 44, 223), (2, 21, 3932418, 43, 224), (2, 19, 2952276, 42, 225), (2, 19, 866384, 41, 226), (2, 19, 855636, 40, 227), (2, 19, 855252, 39, 228), (2, 19, 855124, 38, 229), (2, 19, 884816, 37, 230), (2, 19, 854096, 36, 231), (2, 19, 876656, 35, 232), (2, 19, 860272, 34, 233), (2, 19, 852080, 33, 234), (2, 9, 885586, 32, 235), (2, 9, 1835843, 31, 236), (2, 9, 1933122, 30, 237), (2, 9, 877426, 29, 238), (2, 9, 861042, 28, 239), (2, 9, 852850, 27, 240), (2, 9, 1835778, 26, 241), (2, 2, 3309733, 25, 242), (2, 2, 1180293, 24, 243), (2, 2, 3276933, 23, 244), (2, 10, 3310757, 22, 245), (2, 10, 1181317, 21, 246), (2, 10, 3277957, 20, 247), (2, 11, 3312805, 19, 248), (2, 11, 1216133, 18, 249), (2, 11, 3312773, 17, 250), (2, 12, 3316901, 16, 251), (2, 12, 1220229, 15, 252), (2, 12, 3316869, 14, 253), (2, 13, 3325093, 13, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 1228421, 12, 255), (2, 13, 3325061, 11, 256), (2, 3, 3961675, 10, 257), (2, 3, 4027210, 9, 258), (2, 3, 3961610, 8, 259), (2, 17, 163896, 7, 260), (2, 14, 3341477, 6, 261), (2, 14, 1244805, 5, 262), (2, 14, 3341445, 4, 263), (2, 15, 3994443, 3, 264), (2, 15, 4059978, 2, 265), (2, 15, 3994378, 1, 266), (2, 17, 4125482, 0, 267)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 136 268 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 136 268 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30993

theorem PEqualNP.Outside.L_lib_30993 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 10], [4, 15], [5, 16], [6, 17], [0, 18], [1, 2], [2, 9, 21], [2, 3], [3, 11], [4, 12], [3, 13], [4, 14], [3, 4], [4, 5], [5, 6], [0, 6], [0, 19], [1, 20], [0, 1], [2, 3]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30993.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
