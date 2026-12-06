import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30826

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 14], [0, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [2, 15], [0, 16], [0, 2], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 1]]

def dom0 : List Nat := [16777204, 16760825, 16646138, 16777189, 16777163, 16777117, 16777019, 16776829, 16776443, 16775677, 16774139, 16771069, 16764923, 16769017, 16728059, 16678910, 16711674, 16383998, 15990781, 15204350, 13631485, 10485758, 4194301, 8388604]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 20 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 24, ∃ w < 24, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 24) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 24).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 20 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 20 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1441798, 15335417, 0, 0), (0, 3686393, 13090822, 0, 0), (0, 1441798, 15327225, 0, 0), (0, 3678201, 13099014, 0, 0), (0, 1441798, 15323129, 0, 0), (0, 3674105, 13103110, 0, 0), (0, 1441798, 15321081, 0, 0), (0, 3672057, 13105158, 0, 0), (0, 1441798, 15320057, 0, 0), (0, 3671033, 13106182, 0, 0), (0, 1441798, 15319545, 0, 0), (0, 3670521, 13106694, 0, 0), (0, 1441798, 15319289, 0, 0), (0, 3670265, 13106950, 0, 0), (0, 1441798, 15319161, 0, 0), (0, 3670137, 13107078, 0, 0), (0, 1441798, 15319097, 0, 0), (0, 3670073, 13107142, 0, 0), (0, 1441798, 15319065, 0, 0), (0, 3670041, 13107174, 0, 0), (0, 1441798, 15319049, 0, 0), (0, 3670025, 13107190, 0, 0), (0, 1441798, 15319041, 0, 0), (0, 3670017, 13107198, 0, 0), (0, 1163266, 15613949, 0, 0), (0, 1163274, 15613941, 0, 0), (0, 1163298, 15613917, 0, 0), (0, 1163394, 15613821, 0, 0), (0, 1163778, 15613437, 0, 0), (0, 1165314, 15611901, 0, 0), (0, 1171458, 15605757, 0, 0), (0, 1425410, 15351805, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1949698, 14827517, 0, 0), (0, 1163490, 15613725, 0, 0), (0, 1164162, 15613053, 0, 0), (0, 1166850, 15610365, 0, 0), (0, 1562626, 15214589, 0, 0), (0, 3145757, 13107170, 0, 0), (0, 1097730, 15679485, 0, 0), (0, 1097738, 15679477, 0, 0), (0, 1097762, 15679453, 0, 0), (0, 1097858, 15679357, 0, 0), (0, 1098242, 15678973, 0, 0), (0, 1099778, 15677437, 0, 0), (0, 1105922, 15671293, 0, 0), (0, 1359874, 15417341, 0, 0), (0, 1884162, 14893053, 0, 0), (0, 1097954, 15679261, 0, 0), (0, 1098626, 15678589, 0, 0), (0, 1101314, 15675901, 0, 0), (0, 1497090, 15280125, 0, 0), (0, 3145757, 13041634, 0, 0), (0, 1048582, 15728633, 0, 0), (0, 1064966, 15712249, 0, 0), (0, 1114118, 15663097, 0, 0), (0, 1163270, 15613945, 0, 0), (0, 4079609, 12697606, 0, 0), (0, 1064962, 15712253, 0, 0), (0, 1064970, 15712245, 0, 0), (0, 1064994, 15712221, 0, 0), (0, 1065090, 15712125, 0, 0), (0, 1065474, 15711741, 0, 0), (0, 1067010, 15710205, 0, 0), (0, 1073154, 15704061, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1327106, 15450109, 0, 0), (0, 1851394, 14925821, 0, 0), (0, 1065186, 15712029, 0, 0), (0, 1065858, 15711357, 0, 0), (0, 1068546, 15708669, 0, 0), (0, 1464322, 15312893, 0, 0), (0, 3145757, 13008866, 0, 0), (0, 1048583, 14680064, 0, 0), (0, 1048578, 15728637, 0, 0), (0, 1048586, 15728629, 0, 0), (0, 1048610, 15728605, 0, 0), (0, 1048706, 15728509, 0, 0), (0, 1049090, 15728125, 0, 0), (0, 1050626, 15726589, 0, 0), (0, 1056770, 15720445, 0, 0), (0, 1310722, 15466493, 0, 0), (0, 1835010, 14942205, 0, 0), (0, 1048802, 15728413, 0, 0), (0, 1049474, 15727741, 0, 0), (0, 1052162, 15725053, 0, 0), (0, 1447938, 15329277, 0, 0), (0, 3145757, 12992482, 0, 0), (0, 1572864, 15204351, 0, 0), (0, 1966084, 14811131, 0, 0), (0, 1966108, 14811107, 0, 0), (0, 1966196, 14811019, 0, 0), (0, 1966532, 14810683, 0, 0), (0, 1967876, 14809339, 0, 0), (0, 1973252, 14803963, 0, 0), (0, 1974272, 14802943, 0, 0), (0, 1982468, 14794747, 0, 0), (0, 2031620, 14745595, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3145728, 13631487, 0, 0), (0, 3670016, 13107199, 0, 0), (0, 4063236, 12713979, 0, 0), (0, 4063260, 12713955, 0, 0), (0, 4063348, 12713867, 0, 0), (0, 4063684, 12713531, 0, 0), (0, 4065028, 12712187, 0, 0), (0, 4070404, 12706811, 0, 0), (0, 4071424, 12705791, 0, 0), (0, 4194288, 12582927, 0, 0), (0, 1048583, 6291456, 0, 0), (0, 3260418, 13516797, 0, 0), (0, 1572893, 15204322, 0, 0), (0, 9961501, 6815714, 0, 0), (0, 12582908, 4194307, 0, 0), (0, 1048583, 14794752, 0, 0), (0, 12468220, 4308995, 0, 0), (2, 23, 14794752, 111, 112), (2, 1, 4194307, 110, 113), (2, 20, 9961501, 109, 114), (2, 20, 1572893, 108, 115), (2, 21, 3260418, 107, 116), (0, 1163314, 15613901, 0, 0), (0, 1163314, 15613893, 0, 0), (0, 2080752, 14696463, 0, 0), (0, 1572818, 15204397, 0, 0), (0, 1163282, 15613933, 0, 0), (0, 1163410, 15613805, 0, 0), (0, 1163794, 15613421, 0, 0), (0, 1165330, 15611885, 0, 0), (0, 1171474, 15605741, 0, 0), (0, 1425426, 15351789, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1164178, 15613037, 0, 0), (0, 1166866, 15610349, 0, 0), (0, 1562642, 15214573, 0, 0), (0, 1163474, 15613741, 0, 0), (0, 1572690, 15204525, 0, 0), (0, 1163346, 15613869, 0, 0), (0, 1163858, 15613357, 0, 0), (0, 1165394, 15611821, 0, 0), (0, 1171538, 15605677, 0, 0), (0, 1425490, 15351725, 0, 0), (0, 1166930, 15610285, 0, 0), (0, 1562706, 15214509, 0, 0), (0, 1164114, 15613101, 0, 0), (0, 1572178, 15205037, 0, 0), (0, 1163602, 15613613, 0, 0), (0, 1165650, 15611565, 0, 0), (0, 1171794, 15605421, 0, 0), (0, 1425746, 15351469, 0, 0), (0, 1562962, 15214253, 0, 0), (0, 1166674, 15610541, 0, 0), (0, 1570130, 15207085, 0, 0), (0, 1164626, 15612589, 0, 0), (0, 1172818, 15604397, 0, 0), (0, 1426770, 15350445, 0, 0), (0, 1557842, 15219373, 0, 0), (0, 1561938, 15215277, 0, 0), (0, 1176914, 15600301, 0, 0), (2, 11, 15215277, 153, 154), (2, 10, 1557842, 152, 155), (2, 10, 1426770, 151, 156), (2, 10, 1172818, 150, 157), (2, 10, 1164626, 149, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 15207085, 148, 159), (2, 9, 15610541, 147, 160), (2, 8, 1562962, 146, 161), (2, 8, 1425746, 145, 162), (2, 8, 1171794, 144, 163), (2, 8, 1165650, 143, 164), (2, 8, 1163602, 142, 165), (2, 9, 15205037, 141, 166), (2, 7, 15613101, 140, 167), (2, 6, 1562706, 139, 168), (2, 6, 1166930, 138, 169), (2, 6, 1425490, 137, 170), (2, 6, 1171538, 136, 171), (2, 6, 1165394, 135, 172), (2, 6, 1163858, 134, 173), (2, 6, 1163346, 133, 174), (2, 7, 15204525, 132, 175), (2, 5, 15613741, 131, 176), (2, 4, 1562642, 130, 177), (2, 4, 1166866, 129, 178), (2, 4, 1164178, 128, 179), (2, 4, 1425426, 127, 180), (2, 4, 1171474, 126, 181), (2, 4, 1165330, 125, 182), (2, 4, 1163794, 124, 183), (2, 4, 1163410, 123, 184), (2, 4, 1163282, 122, 185), (2, 5, 15204397, 121, 186), (2, 20, 2080752, 120, 187), (2, 0, 15613893, 119, 188), (2, 3, 15613901, 118, 189), (2, 16, 3260418, 117, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 6291456, 106, 191), (2, 21, 4194288, 105, 192), (2, 21, 4071424, 104, 193), (2, 21, 4070404, 103, 194), (2, 21, 4065028, 102, 195), (2, 21, 4063684, 101, 196), (2, 21, 4063348, 100, 197), (2, 21, 4063260, 99, 198), (2, 21, 4063236, 98, 199), (2, 21, 3670016, 97, 200), (2, 21, 3145728, 96, 201), (2, 20, 2031620, 95, 202), (2, 20, 1982468, 94, 203), (2, 20, 1974272, 93, 204), (2, 20, 1973252, 92, 205), (2, 20, 1967876, 91, 206), (2, 20, 1966532, 90, 207), (2, 20, 1966196, 89, 208), (2, 20, 1966108, 88, 209), (2, 20, 1966084, 87, 210), (2, 20, 1572864, 86, 211), (2, 1, 12992482, 85, 212), (2, 1, 1447938, 84, 213), (2, 1, 1052162, 83, 214), (2, 1, 1049474, 82, 215), (2, 1, 1048802, 81, 216), (2, 1, 1835010, 80, 217), (2, 1, 1310722, 79, 218), (2, 1, 1056770, 78, 219), (2, 1, 1050626, 77, 220), (2, 1, 1049090, 76, 221), (2, 1, 1048706, 75, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 1048610, 74, 223), (2, 1, 1048586, 73, 224), (2, 1, 1048578, 72, 225), (2, 23, 14680064, 71, 226), (2, 14, 13008866, 70, 227), (2, 14, 1464322, 69, 228), (2, 14, 1068546, 68, 229), (2, 14, 1065858, 67, 230), (2, 14, 1065186, 66, 231), (2, 14, 1851394, 65, 232), (2, 14, 1327106, 64, 233), (2, 14, 1073154, 63, 234), (2, 14, 1067010, 62, 235), (2, 14, 1065474, 61, 236), (2, 14, 1065090, 60, 237), (2, 14, 1064994, 59, 238), (2, 14, 1064970, 58, 239), (2, 14, 1064962, 57, 240), (2, 2, 12697606, 56, 241), (2, 2, 1163270, 55, 242), (2, 2, 1114118, 54, 243), (2, 2, 1064966, 53, 244), (2, 2, 1048582, 52, 245), (2, 15, 13041634, 51, 246), (2, 15, 1497090, 50, 247), (2, 15, 1101314, 49, 248), (2, 15, 1098626, 48, 249), (2, 15, 1097954, 47, 250), (2, 15, 1884162, 46, 251), (2, 15, 1359874, 45, 252), (2, 15, 1105922, 44, 253), (2, 15, 1099778, 43, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 1098242, 42, 255), (2, 15, 1097858, 41, 256), (2, 15, 1097762, 40, 257), (2, 15, 1097738, 39, 258), (2, 15, 1097730, 38, 259), (2, 16, 13107170, 37, 260), (2, 16, 1562626, 36, 261), (2, 16, 1166850, 35, 262), (2, 16, 1164162, 34, 263), (2, 16, 1163490, 33, 264), (2, 16, 1949698, 32, 265), (2, 16, 1425410, 31, 266), (2, 16, 1171458, 30, 267), (2, 16, 1165314, 29, 268), (2, 16, 1163778, 28, 269), (2, 16, 1163394, 27, 270), (2, 16, 1163298, 26, 271), (2, 16, 1163274, 25, 272), (2, 16, 1163266, 24, 273), (2, 0, 3670017, 23, 274), (2, 0, 15319041, 22, 275), (2, 3, 3670025, 21, 276), (2, 3, 15319049, 20, 277), (2, 4, 3670041, 19, 278), (2, 4, 15319065, 18, 279), (2, 5, 3670073, 17, 280), (2, 5, 15319097, 16, 281), (2, 6, 3670137, 15, 282), (2, 6, 15319161, 14, 283), (2, 7, 3670265, 13, 284), (2, 7, 15319289, 12, 285), (2, 8, 3670521, 11, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 15319545, 10, 287), (2, 9, 3671033, 9, 288), (2, 9, 15320057, 8, 289), (2, 10, 3672057, 7, 290), (2, 10, 15321081, 6, 291), (2, 11, 3674105, 5, 292), (2, 11, 15323129, 4, 293), (2, 12, 3678201, 3, 294), (2, 12, 15327225, 2, 295), (2, 13, 3686393, 1, 296), (2, 13, 15335417, 0, 297)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 146 298 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 146 298 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30826

theorem PEqualNP.Outside.L_lib_30826 : let N : List (List ℕ) := [[1, 3], [2, 14], [0, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [2, 15], [0, 16], [0, 2], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 20 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30826.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
