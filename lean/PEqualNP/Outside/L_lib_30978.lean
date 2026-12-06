import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30978

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 17], [0, 24], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [0, 1]]

def dom0 : List Nat := [67108852, 66977785, 50331642, 67108837, 67108811, 67108765, 67108667, 67108477, 67108091, 67107325, 67105787, 67102717, 67096571, 67084285, 67059707, 67010557, 67043321, 66715643, 66322430, 65535995, 63963134, 60817403, 54525950, 58720250, 16777214, 33554428]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 26, ∃ w < 26, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 26) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 26).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 12 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 26) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 26 ∧ s.testBit y = true}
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 12 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4125, 67104738, 0, 0), (0, 16660482, 50448381, 0, 0), (0, 4125, 58716130, 0, 0), (0, 8271874, 58836989, 0, 0), (0, 4125, 54521826, 0, 0), (0, 4077570, 63031293, 0, 0), (0, 4125, 52424674, 0, 0), (0, 1980418, 65128445, 0, 0), (0, 4125, 51376098, 0, 0), (0, 931842, 66177021, 0, 0), (0, 4125, 50851810, 0, 0), (0, 407554, 66701309, 0, 0), (0, 4125, 50589666, 0, 0), (0, 145410, 66963453, 0, 0), (0, 4125, 50458594, 0, 0), (0, 14338, 67094525, 0, 0), (0, 4103, 122880, 0, 0), (0, 50335748, 16773115, 0, 0), (0, 50335764, 16773099, 0, 0), (0, 50335812, 16773051, 0, 0), (0, 50336004, 16772859, 0, 0), (0, 50336772, 16772091, 0, 0), (0, 50338820, 16770043, 0, 0), (0, 50401284, 16707579, 0, 0), (0, 50466820, 16642043, 0, 0), (0, 50860036, 16248827, 0, 0), (0, 52432900, 14675963, 0, 0), (0, 58724356, 8384507, 0, 0), (0, 50335772, 16773091, 0, 0), (0, 50335860, 16773003, 0, 0), (0, 50336196, 16772667, 0, 0), (0, 50337540, 16771323, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 54005764, 13103099, 0, 0), (0, 56627228, 10481635, 0, 0), (0, 405507, 66701308, 0, 0), (0, 4101, 67104762, 0, 0), (0, 4165, 67104698, 0, 0), (0, 4357, 67104506, 0, 0), (0, 5125, 67103738, 0, 0), (0, 7173, 67101690, 0, 0), (0, 69637, 67039226, 0, 0), (0, 16781317, 50327546, 0, 0), (0, 50335749, 16773114, 0, 0), (0, 4549, 67104314, 0, 0), (0, 5893, 67102970, 0, 0), (0, 16658490, 50448325, 0, 0), (0, 4103, 57344, 0, 0), (0, 16781316, 50327547, 0, 0), (0, 16781332, 50327531, 0, 0), (0, 16781380, 50327483, 0, 0), (0, 16781572, 50327291, 0, 0), (0, 16782340, 50326523, 0, 0), (0, 16784388, 50324475, 0, 0), (0, 16846852, 50262011, 0, 0), (0, 16912388, 50196475, 0, 0), (0, 17305604, 49803259, 0, 0), (0, 18878468, 48230395, 0, 0), (0, 25169924, 41938939, 0, 0), (0, 16781340, 50327523, 0, 0), (0, 16781428, 50327435, 0, 0), (0, 16781764, 50327099, 0, 0), (0, 16783108, 50325755, 0, 0), (0, 20451332, 46657531, 0, 0), (0, 23072796, 44036067, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 405507, 33146876, 0, 0), (0, 4100, 67104763, 0, 0), (0, 4116, 67104747, 0, 0), (0, 4164, 67104699, 0, 0), (0, 4356, 67104507, 0, 0), (0, 5124, 67103739, 0, 0), (0, 7172, 67101691, 0, 0), (0, 69636, 67039227, 0, 0), (0, 135172, 66973691, 0, 0), (0, 528388, 66580475, 0, 0), (0, 2101252, 65007611, 0, 0), (0, 8392708, 58716155, 0, 0), (0, 4124, 67104739, 0, 0), (0, 4212, 67104651, 0, 0), (0, 4548, 67104315, 0, 0), (0, 5892, 67102971, 0, 0), (0, 3674116, 63434747, 0, 0), (0, 6295580, 60813283, 0, 0), (0, 405507, 16369660, 0, 0), (0, 6144, 67102719, 0, 0), (0, 8185, 67100678, 0, 0), (0, 401401, 66707462, 0, 0), (0, 1843193, 65265670, 0, 0), (0, 7348217, 59760646, 0, 0), (0, 8396792, 58712071, 0, 0), (0, 16785401, 50323462, 0, 0), (0, 33562617, 33546246, 0, 0), (0, 12288, 67096575, 0, 0), (0, 14336, 67094527, 0, 0), (0, 16377, 67092486, 0, 0), (0, 409593, 66699270, 0, 0), (0, 1851385, 65257478, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7356409, 59752454, 0, 0), (0, 8404984, 58703879, 0, 0), (0, 66863096, 245767, 0, 0), (0, 4103, 24576, 0, 0), (0, 51122180, 15986683, 0, 0), (0, 50343940, 16764923, 0, 0), (0, 50409476, 16699387, 0, 0), (0, 17567748, 49541115, 0, 0), (0, 790532, 66318331, 0, 0), (0, 67092473, 16390, 0, 0), (0, 33665028, 33443835, 0, 0), (0, 4103, 50356224, 0, 0), (0, 399363, 66709500, 0, 0), (0, 432131, 66676732, 0, 0), (0, 497667, 66611196, 0, 0), (0, 4103, 50454528, 0, 0), (0, 16760825, 50348038, 0, 0), (2, 16, 50454528, 111, 112), (2, 12, 497667, 110, 113), (2, 12, 432131, 109, 114), (2, 12, 399363, 108, 115), (2, 14, 50356224, 107, 116), (2, 14, 33443835, 106, 117), (2, 2, 16390, 105, 118), (2, 2, 790532, 104, 119), (2, 24, 17567748, 103, 120), (2, 13, 50409476, 102, 121), (2, 13, 50343940, 101, 122), (2, 25, 51122180, 100, 123), (0, 266245, 66842618, 0, 0), (0, 4117, 67104746, 0, 0), (0, 4213, 67104650, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 50335750, 16769025, 0, 0), (0, 66961400, 147463, 0, 0), (0, 66953208, 155655, 0, 0), (0, 16789508, 50319355, 0, 0), (0, 12292, 67096571, 0, 0), (0, 66326556, 782307, 0, 0), (0, 12293, 67096570, 0, 0), (0, 1052677, 66056186, 0, 0), (0, 50597892, 16510971, 0, 0), (0, 528389, 66580474, 0, 0), (0, 50597908, 16510955, 0, 0), (0, 52695044, 14413819, 0, 0), (0, 58986500, 8122363, 0, 0), (0, 50597916, 16510947, 0, 0), (0, 56889372, 10219491, 0, 0), (0, 53743620, 13365243, 0, 0), (0, 64229404, 2879459, 0, 0), (0, 4198405, 62910458, 0, 0), (0, 51646468, 15462395, 0, 0), (0, 2101253, 65007610, 0, 0), (0, 51646484, 15462379, 0, 0), (0, 60035076, 7073787, 0, 0), (0, 51646492, 15462371, 0, 0), (0, 55840796, 11268067, 0, 0), (0, 64229380, 2879483, 0, 0), (2, 21, 11268067, 151, 152), (2, 20, 51646492, 150, 153), (2, 20, 60035076, 149, 154), (2, 20, 51646484, 148, 155), (2, 0, 2101253, 147, 156), (2, 20, 51646468, 146, 157), (2, 0, 4198405, 145, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 21, 2879459, 144, 159), (2, 19, 13365243, 143, 160), (2, 18, 56889372, 142, 161), (2, 18, 50597916, 141, 162), (2, 18, 58986500, 140, 163), (2, 18, 52695044, 139, 164), (2, 18, 50597908, 138, 165), (2, 0, 528389, 137, 166), (2, 18, 50597892, 136, 167), (2, 0, 1052677, 135, 168), (2, 0, 12293, 134, 169), (2, 19, 782307, 133, 170), (2, 2, 12292, 132, 171), (2, 24, 16789508, 131, 172), (2, 12, 66953208, 130, 173), (2, 25, 50343940, 101, 174), (2, 13, 66961400, 129, 175), (2, 16, 16769025, 128, 176), (2, 0, 4213, 127, 177), (2, 0, 4117, 126, 178), (0, 4109, 67104754, 0, 0), (0, 4173, 67104690, 0, 0), (0, 4365, 67104498, 0, 0), (0, 5133, 67103730, 0, 0), (0, 7181, 67101682, 0, 0), (0, 69645, 67039218, 0, 0), (0, 266253, 66842610, 0, 0), (0, 16781325, 50327538, 0, 0), (0, 33558541, 33550322, 0, 0), (0, 4557, 67104306, 0, 0), (0, 5901, 67102962, 0, 0), (0, 16396338, 50710477, 0, 0)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1972227, 65136636, 0, 0), (0, 2004995, 65103868, 0, 0), (0, 2070531, 65038332, 0, 0), (2, 16, 50454528, 111, 112), (2, 12, 2070531, 194, 195), (2, 12, 2004995, 193, 196), (2, 12, 1972227, 192, 197), (2, 2, 16390, 105, 198), (2, 13, 50409476, 102, 199), (2, 13, 50343940, 101, 200), (0, 51122180, 15855611, 0, 0), (2, 21, 11268067, 151, 152), (2, 20, 51646492, 150, 203), (2, 20, 60035076, 149, 204), (2, 20, 51646484, 148, 205), (2, 20, 51646468, 146, 206), (2, 21, 2879459, 144, 207), (2, 19, 13365243, 143, 208), (2, 18, 56889372, 142, 209), (2, 18, 50597916, 141, 210), (2, 18, 58986500, 140, 211), (2, 18, 52695044, 139, 212), (2, 18, 50597908, 138, 213), (2, 18, 50597892, 136, 214), (2, 19, 782307, 133, 215), (2, 1, 15855611, 202, 216), (2, 25, 50343940, 201, 217), (2, 3, 50710477, 191, 218), (2, 3, 5901, 190, 219), (2, 3, 4557, 189, 220), (2, 3, 33558541, 188, 221), (2, 3, 16781325, 187, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 266253, 186, 223), (2, 3, 69645, 185, 224), (2, 3, 7181, 184, 225), (2, 3, 5133, 183, 226), (2, 3, 4365, 182, 227), (2, 3, 4173, 181, 228), (2, 3, 4109, 180, 229), (2, 23, 67104746, 179, 230), (2, 0, 266245, 125, 231), (2, 17, 15986683, 124, 232), (2, 14, 24576, 99, 233), (2, 13, 66863096, 98, 234), (2, 13, 8404984, 97, 235), (2, 13, 7356409, 96, 236), (2, 13, 1851385, 95, 237), (2, 13, 409593, 94, 238), (2, 13, 16377, 93, 239), (2, 13, 14336, 92, 240), (2, 13, 12288, 91, 241), (2, 12, 33562617, 90, 242), (2, 12, 16785401, 89, 243), (2, 12, 8396792, 88, 244), (2, 12, 7348217, 87, 245), (2, 12, 1843193, 86, 246), (2, 12, 401401, 85, 247), (2, 12, 8185, 84, 248), (2, 12, 6144, 83, 249), (2, 2, 16369660, 82, 250), (2, 2, 6295580, 81, 251), (2, 2, 3674116, 80, 252), (2, 2, 5892, 79, 253), (2, 2, 4548, 78, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 4212, 77, 255), (2, 2, 4124, 76, 256), (2, 2, 8392708, 75, 257), (2, 2, 2101252, 74, 258), (2, 2, 528388, 73, 259), (2, 2, 135172, 72, 260), (2, 2, 69636, 71, 261), (2, 2, 7172, 70, 262), (2, 2, 5124, 69, 263), (2, 2, 4356, 68, 264), (2, 2, 4164, 67, 265), (2, 2, 4116, 66, 266), (2, 2, 4100, 65, 267), (2, 24, 33146876, 64, 268), (2, 24, 23072796, 63, 269), (2, 24, 20451332, 62, 270), (2, 24, 16783108, 61, 271), (2, 24, 16781764, 60, 272), (2, 24, 16781428, 59, 273), (2, 24, 16781340, 58, 274), (2, 24, 25169924, 57, 275), (2, 24, 18878468, 56, 276), (2, 24, 17305604, 55, 277), (2, 24, 16912388, 54, 278), (2, 24, 16846852, 53, 279), (2, 24, 16784388, 52, 280), (2, 24, 16782340, 51, 281), (2, 24, 16781572, 50, 282), (2, 24, 16781380, 49, 283), (2, 24, 16781332, 48, 284), (2, 24, 16781316, 47, 285), (2, 15, 57344, 46, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 50448325, 45, 287), (2, 0, 5893, 44, 288), (2, 0, 4549, 43, 289), (2, 0, 50335749, 42, 290), (2, 0, 16781317, 41, 291), (2, 0, 69637, 40, 292), (2, 0, 7173, 39, 293), (2, 0, 5125, 38, 294), (2, 0, 4357, 37, 295), (2, 0, 4165, 36, 296), (2, 0, 4101, 35, 297), (2, 25, 66701308, 34, 298), (2, 25, 56627228, 33, 299), (2, 25, 54005764, 32, 300), (2, 25, 50337540, 31, 301), (2, 25, 50336196, 30, 302), (2, 25, 50335860, 29, 303), (2, 25, 50335772, 28, 304), (2, 25, 58724356, 27, 305), (2, 25, 52432900, 26, 306), (2, 25, 50860036, 25, 307), (2, 25, 50466820, 24, 308), (2, 25, 50401284, 23, 309), (2, 25, 50338820, 22, 310), (2, 25, 50336772, 21, 311), (2, 25, 50336004, 20, 312), (2, 25, 50335812, 19, 313), (2, 25, 50335764, 18, 314), (2, 25, 50335748, 17, 315), (2, 16, 122880, 16, 316), (2, 1, 14338, 15, 317), (2, 1, 50458594, 14, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 145410, 13, 319), (2, 17, 50589666, 12, 320), (2, 18, 407554, 11, 321), (2, 18, 50851810, 10, 322), (2, 19, 931842, 9, 323), (2, 19, 51376098, 8, 324), (2, 20, 1980418, 7, 325), (2, 20, 52424674, 6, 326), (2, 21, 4077570, 5, 327), (2, 21, 54521826, 4, 328), (2, 22, 8271874, 3, 329), (2, 22, 58716130, 2, 330), (2, 23, 16660482, 1, 331), (2, 23, 67104738, 0, 332)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 26) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 26) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 26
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 26) (hI : Inv m d)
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
    (List.range 26).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 26).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 26).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 26) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 26, (∀ w ∈ m x, w < 26 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 133 333 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 133 333 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30978

theorem PEqualNP.Outside.L_lib_30978 : let N : List (List ℕ) := [[1, 3], [2, 17], [0, 24], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30978.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
