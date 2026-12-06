import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31030

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [3, 14], [4, 5], [15, 16], [6, 7], [7, 17], [8, 18], [9, 19], [20, 21], [11, 22], [12, 23], [0, 24], [2, 3], [3, 4], [5, 6, 16], [5, 6], [7, 8], [8, 9], [9, 10], [10, 11, 21], [10, 11], [11, 12], [0, 12], [0, 1]]

def dom0 : List Nat := [33554424, 33546233, 33538035, 33554375, 33456111, 33554207, 33423167, 33291903, 33029375, 30408191, 29357055, 25159679, 16773118, 33546227, 33538023, 65632, 33488799, 33422975, 33291519, 33028607, 2100224, 31454207, 29353983, 25161726, 16777212]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 18 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 18 && b.testBit 20 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 25) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 25 ∧ s.testBit y = true}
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 18 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 20 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 23344810, 10209621, 0, 0), (0, 10931029, 22623402, 0, 0), (0, 786688, 32767743, 0, 0), (0, 10963797, 22590634, 0, 0), (0, 10800085, 22623274, 0, 0), (0, 10832853, 22590506, 0, 0), (0, 21771562, 11782869, 0, 0), (0, 10799829, 22754602, 0, 0), (0, 917952, 32636479, 0, 0), (0, 23345066, 9685077, 0, 0), (0, 21771690, 11782741, 0, 0), (0, 10930773, 22623658, 0, 0), (0, 23345066, 9554005, 0, 0), (0, 21771690, 11651669, 0, 0), (0, 10799701, 22754730, 0, 0), (0, 10865653, 22557706, 0, 0), (0, 21771530, 11782901, 0, 0), (0, 21902794, 11651637, 0, 0), (0, 21935562, 11618869, 0, 0), (0, 21968330, 11586101, 0, 0), (0, 1016304, 32538127, 0, 0), (0, 23345066, 9553941, 0, 0), (0, 10832789, 22721642, 0, 0), (0, 10996373, 22558058, 0, 0), (0, 10767117, 22557698, 0, 0), (0, 21771522, 11782909, 0, 0), (0, 21902786, 11651645, 0, 0), (0, 22001138, 11553293, 0, 0), (0, 10750637, 22803794, 0, 0), (0, 1032700, 32521731, 0, 0), (0, 10767117, 22549506, 0, 0), (0, 21763330, 11791101, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21894594, 11659837, 0, 0), (0, 21992946, 11561485, 0, 0), (0, 10750637, 22795602, 0, 0), (0, 23345066, 9455637, 0, 0), (0, 10767253, 22787178, 0, 0), (0, 10898069, 22656362, 0, 0), (0, 2362240, 31192191, 0, 0), (0, 23967615, 1050624, 0, 0), (0, 2493408, 31061023, 0, 0), (0, 2526176, 31028255, 0, 0), (0, 2370218, 31184213, 0, 0), (0, 2427552, 31126879, 0, 0), (0, 19147434, 14406997, 0, 0), (0, 23869306, 9455621, 0, 0), (0, 10767237, 22787194, 0, 0), (0, 10898405, 22656026, 0, 0), (0, 10931173, 22623258, 0, 0), (0, 2394808, 31159623, 0, 0), (0, 10832549, 22721882, 0, 0), (0, 10767119, 22549504, 0, 0), (0, 21763328, 11791103, 0, 0), (0, 21894592, 11659839, 0, 0), (0, 22009340, 11545091, 0, 0), (0, 10750635, 22803796, 0, 0), (0, 1040895, 32513536, 0, 0), (0, 23869306, 9439237, 0, 0), (0, 10750853, 22803578, 0, 0), (0, 10882021, 22672410, 0, 0), (0, 2378408, 31176023, 0, 0), (0, 10914789, 22639642, 0, 0), (0, 10816165, 22738266, 0, 0), (0, 10767119, 5772288, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4986112, 28568319, 0, 0), (0, 5117376, 28437055, 0, 0), (0, 5232124, 28322307, 0, 0), (0, 10750635, 6026580, 0, 0), (0, 2360192, 31194239, 0, 0), (0, 2491360, 31063071, 0, 0), (0, 2589688, 30964743, 0, 0), (0, 30408703, 3145728, 0, 0), (0, 32371711, 1051648, 0, 0), (0, 2368170, 31186261, 0, 0), (0, 19149482, 14404949, 0, 0), (0, 2376360, 31178071, 0, 0), (0, 23343786, 10210645, 0, 0), (0, 11371517, 5245952, 0, 0), (0, 27538090, 6016341, 0, 0), (0, 2982909, 30415872, 0, 0), (0, 2982909, 13638656, 0, 0), (0, 2982909, 30424066, 0, 0), (0, 23336704, 9447427, 0, 0), (0, 17809917, 15744514, 0, 0), (0, 2982909, 30415874, 0, 0), (0, 23336704, 9439235, 0, 0), (0, 2999285, 30424074, 0, 0), (0, 6567682, 26232845, 0, 0), (0, 6559498, 26241029, 0, 0), (0, 23336704, 9463815, 0, 0), (0, 6559498, 26470517, 0, 0), (0, 6567682, 26462333, 0, 0), (0, 23336704, 9693311, 0, 0), (0, 6559498, 26224645, 0, 0), (0, 23336704, 9447431, 0, 0), (0, 2933717, 30489642, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 6559498, 26339381, 0, 0), (0, 6559498, 26339349, 0, 0), (0, 6567682, 26331165, 0, 0), (0, 23336704, 9562143, 0, 0), (0, 6559498, 26339445, 0, 0), (0, 6567682, 26331261, 0, 0), (0, 23336704, 9562239, 0, 0), (0, 6559498, 26241045, 0, 0), (0, 6567682, 26232861, 0, 0), (0, 23336704, 9463839, 0, 0), (0, 3064661, 30489770, 0, 0), (0, 6559498, 26470645, 0, 0), (0, 6559498, 26216449, 0, 0), (0, 10750849, 22803582, 0, 0), (0, 10750857, 22803574, 0, 0), (0, 10750881, 22803550, 0, 0), (0, 10759041, 22795390, 0, 0), (0, 2370446, 31183985, 0, 0), (0, 2368398, 31186033, 0, 0), (0, 10882017, 22672414, 0, 0), (0, 10849273, 22705158, 0, 0), (0, 10767241, 22787190, 0, 0), (0, 2884363, 5243904, 0, 0), (0, 2366218, 5768192, 0, 0), (0, 4982016, 28572415, 0, 0), (0, 5113280, 28441151, 0, 0), (0, 5228031, 28326400, 0, 0), (0, 5236223, 28318208, 0, 0), (0, 13616639, 19937792, 0, 0), (0, 9427455, 24126976, 0, 0), (0, 22005245, 11549186, 0, 0), (0, 6555392, 26220545, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7079681, 26245126, 0, 0), (0, 7079681, 26343454, 0, 0), (0, 7079681, 26474622, 0, 0), (0, 7079681, 26228742, 0, 0), (0, 7079681, 26343550, 0, 0), (0, 7079681, 26245150, 0, 0), (0, 7079681, 9439232, 0, 0), (0, 2884363, 13634560, 0, 0), (0, 28306430, 5248001, 0, 0), (0, 2884353, 30440454, 0, 0), (0, 2884353, 30538782, 0, 0), (0, 2884353, 30669950, 0, 0), (0, 2884353, 30424070, 0, 0), (0, 2884353, 30538878, 0, 0), (0, 2884353, 30440478, 0, 0), (0, 10750848, 22803583, 0, 0), (0, 10750856, 22803575, 0, 0), (0, 10750880, 22803551, 0, 0), (0, 10759040, 22795391, 0, 0), (0, 10882016, 22672415, 0, 0), (0, 27528064, 6026367, 0, 0), (0, 10750858, 22803573, 0, 0), (0, 19141515, 14412916, 0, 0), (0, 10759054, 22795377, 0, 0), (0, 10849272, 22705159, 0, 0), (0, 10767240, 22787191, 0, 0), (0, 262400, 33292031, 0, 0), (0, 262528, 33291903, 0, 0), (0, 393472, 33160959, 0, 0), (0, 360959, 33193472, 0, 0), (0, 368127, 33186304, 0, 0), (0, 369150, 33185281, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 377340, 33177091, 0, 0), (0, 23442943, 10111488, 0, 0), (0, 2884096, 30670335, 0, 0), (2, 8, 23442943, 161, 162), (2, 8, 377340, 160, 163), (2, 8, 369150, 159, 164), (2, 8, 368127, 158, 165), (2, 8, 360959, 157, 166), (2, 8, 393472, 156, 167), (2, 8, 262528, 155, 168), (2, 8, 262400, 154, 169), (2, 23, 10767240, 153, 170), (2, 23, 10849272, 152, 171), (2, 23, 10759054, 151, 172), (2, 21, 19141515, 150, 173), (2, 23, 10750858, 149, 174), (2, 23, 27528064, 148, 175), (2, 23, 10882016, 147, 176), (2, 23, 10759040, 146, 177), (2, 23, 10750880, 145, 178), (2, 23, 10750856, 144, 179), (2, 23, 10750848, 143, 180), (2, 4, 30440478, 142, 181), (2, 6, 30538878, 141, 182), (2, 2, 30424070, 140, 183), (2, 17, 30669950, 139, 184), (2, 16, 30538782, 138, 185), (2, 14, 30440454, 137, 186), (2, 0, 5248001, 136, 187), (2, 23, 13634560, 135, 188), (2, 23, 9439232, 134, 189), (2, 4, 26245150, 133, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 26343550, 132, 191), (2, 2, 26228742, 131, 192), (2, 17, 26474622, 130, 193), (2, 16, 26343454, 129, 194), (2, 14, 26245126, 128, 195), (2, 0, 26220545, 127, 196), (2, 22, 22005245, 126, 197), (2, 19, 9427455, 125, 198), (2, 22, 13616639, 124, 199), (2, 22, 5236223, 123, 200), (2, 22, 5228031, 122, 201), (2, 22, 5113280, 121, 202), (2, 22, 4982016, 120, 203), (2, 22, 5768192, 119, 204), (2, 22, 5243904, 118, 205), (2, 0, 10767241, 117, 206), (2, 0, 10849273, 116, 207), (2, 0, 10882017, 115, 208), (2, 21, 2368398, 114, 209), (2, 11, 2370446, 113, 210), (2, 0, 10759041, 112, 211), (2, 0, 10750881, 111, 212), (2, 0, 10750857, 110, 213), (2, 0, 10750849, 109, 214), (2, 0, 26216449, 108, 215), (2, 7, 26470645, 107, 216), (2, 7, 30489770, 106, 217), (2, 4, 9463839, 105, 218), (2, 4, 26232861, 104, 219), (2, 4, 26241045, 103, 220), (2, 6, 9562239, 102, 221), (2, 6, 26331261, 101, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 26339445, 100, 223), (2, 16, 9562143, 99, 224), (2, 16, 26331165, 98, 225), (2, 16, 26339349, 97, 226), (2, 5, 26339381, 96, 227), (2, 5, 30489642, 95, 228), (2, 2, 9447431, 94, 229), (2, 2, 26224645, 93, 230), (2, 17, 9693311, 92, 231), (2, 17, 26462333, 91, 232), (2, 17, 26470517, 90, 233), (2, 14, 9463815, 89, 234), (2, 14, 26241029, 88, 235), (2, 3, 26232845, 87, 236), (2, 3, 30424074, 86, 237), (2, 1, 9439235, 85, 238), (2, 1, 30415874, 84, 239), (2, 19, 17809917, 83, 240), (2, 13, 9447427, 82, 241), (2, 13, 30424066, 81, 242), (2, 12, 13638656, 80, 243), (2, 24, 30415872, 79, 244), (2, 21, 27538090, 78, 245), (2, 11, 5245952, 77, 246), (2, 21, 23343786, 76, 247), (2, 21, 2376360, 75, 248), (2, 21, 19149482, 74, 249), (2, 21, 2368170, 73, 250), (2, 11, 1051648, 72, 251), (2, 21, 3145728, 71, 252), (2, 21, 2589688, 70, 253), (2, 21, 2491360, 69, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 21, 2360192, 68, 255), (2, 12, 6026580, 67, 256), (2, 12, 5232124, 66, 257), (2, 12, 5117376, 65, 258), (2, 12, 4986112, 64, 259), (2, 12, 5772288, 63, 260), (2, 2, 10816165, 62, 261), (2, 2, 10914789, 61, 262), (2, 11, 2378408, 60, 263), (2, 2, 10882021, 59, 264), (2, 2, 10750853, 58, 265), (2, 2, 9439237, 57, 266), (2, 19, 1040895, 56, 267), (2, 24, 22803796, 55, 268), (2, 24, 22009340, 54, 269), (2, 24, 21894592, 53, 270), (2, 24, 21763328, 52, 271), (2, 24, 22549504, 51, 272), (2, 14, 10832549, 50, 273), (2, 11, 2394808, 49, 274), (2, 14, 10931173, 48, 275), (2, 14, 10898405, 47, 276), (2, 14, 10767237, 46, 277), (2, 14, 9455621, 45, 278), (2, 11, 19147434, 44, 279), (2, 11, 2427552, 43, 280), (2, 11, 2370218, 42, 281), (2, 11, 2526176, 41, 282), (2, 11, 2493408, 40, 283), (2, 11, 1050624, 39, 284), (2, 11, 2362240, 38, 285), (2, 4, 10898069, 37, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 10767253, 36, 287), (2, 4, 9455637, 35, 288), (2, 1, 22795602, 34, 289), (2, 1, 21992946, 33, 290), (2, 1, 21894594, 32, 291), (2, 1, 21763330, 31, 292), (2, 1, 22549506, 30, 293), (2, 19, 1032700, 29, 294), (2, 13, 22803794, 28, 295), (2, 13, 22001138, 27, 296), (2, 13, 21902786, 26, 297), (2, 13, 21771522, 25, 298), (2, 13, 22557698, 24, 299), (2, 16, 10996373, 23, 300), (2, 16, 10832789, 22, 301), (2, 16, 9553941, 21, 302), (2, 19, 1016304, 20, 303), (2, 3, 21968330, 19, 304), (2, 3, 21935562, 18, 305), (2, 3, 21902794, 17, 306), (2, 3, 21771530, 16, 307), (2, 3, 22557706, 15, 308), (2, 6, 10799701, 14, 309), (2, 6, 11651669, 13, 310), (2, 6, 9554005, 12, 311), (2, 17, 10930773, 11, 312), (2, 17, 11782741, 10, 313), (2, 17, 9685077, 9, 314), (2, 19, 917952, 8, 315), (2, 5, 22754602, 7, 316), (2, 5, 21771562, 6, 317), (2, 5, 22590506, 5, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 22623274, 4, 319), (2, 7, 22590634, 3, 320), (2, 19, 786688, 2, 321), (2, 7, 22623402, 1, 322), (2, 19, 10209621, 0, 323)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 25) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 25) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 25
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 25) (hI : Inv m d)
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
    (List.range 25).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 25).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 25).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 25) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 25, (∀ w ∈ m x, w < 25 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 164 324 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 164 324 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31030

theorem PEqualNP.Outside.L_lib_31030 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 14], [4, 5], [15, 16], [6, 7], [7, 17], [8, 18], [9, 19], [20, 21], [11, 22], [12, 23], [0, 24], [2, 3], [3, 4], [5, 6, 16], [5, 6], [7, 8], [8, 9], [9, 10], [10, 11, 21], [10, 11], [11, 12], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31030.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
