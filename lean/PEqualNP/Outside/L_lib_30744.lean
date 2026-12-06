import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30744

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [11, 12], [0, 12], [0, 1], [2, 14], [2, 3], [7, 8], [9, 10], [10, 11]]

def dom0 : List Nat := [262136, 253945, 262115, 262087, 262031, 261919, 229183, 261247, 195839, 129535, 254975, 255998, 258044, 237563, 245747, 228991, 195071, 127999]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 18, ∃ w < 18, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 18) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 18).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 156330, 105813, 0, 0), (0, 160426, 101717, 0, 0), (0, 25258, 236885, 0, 0), (0, 29354, 232789, 0, 0), (0, 24746, 237397, 0, 0), (0, 28842, 233301, 0, 0), (0, 24618, 237525, 0, 0), (0, 28714, 233429, 0, 0), (0, 24586, 237557, 0, 0), (0, 28682, 233461, 0, 0), (0, 230399, 7168, 0, 0), (0, 134143, 70656, 0, 0), (0, 101375, 136192, 0, 0), (0, 133887, 103680, 0, 0), (0, 133823, 103744, 0, 0), (0, 133807, 103760, 0, 0), (0, 158379, 103764, 0, 0), (0, 98647, 163496, 0, 0), (0, 100695, 161448, 0, 0), (0, 229719, 32424, 0, 0), (0, 94378, 167765, 0, 0), (0, 33111, 229032, 0, 0), (0, 35159, 226984, 0, 0), (0, 166231, 95912, 0, 0), (0, 32855, 229288, 0, 0), (0, 34903, 227240, 0, 0), (0, 165975, 96168, 0, 0), (0, 94634, 167509, 0, 0), (0, 94718, 134657, 0, 0), (0, 87, 262056, 0, 0), (0, 2135, 260008, 0, 0), (0, 133207, 128936, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 94634, 134741, 0, 0), (0, 23, 262120, 0, 0), (0, 2071, 260072, 0, 0), (0, 133143, 129000, 0, 0), (0, 94698, 134677, 0, 0), (0, 24578, 237565, 0, 0), (0, 28674, 233469, 0, 0), (0, 3, 262140, 0, 0), (0, 4098, 258045, 0, 0), (0, 2051, 260092, 0, 0), (0, 133123, 129020, 0, 0), (0, 6, 262137, 0, 0), (0, 7, 262136, 0, 0), (0, 2055, 260088, 0, 0), (0, 133127, 129016, 0, 0), (0, 94714, 134661, 0, 0), (0, 134143, 66560, 0, 0), (0, 101375, 132096, 0, 0), (0, 94718, 132608, 0, 0), (0, 133887, 99584, 0, 0), (0, 133823, 99648, 0, 0), (0, 133807, 99664, 0, 0), (0, 158379, 99668, 0, 0), (0, 162474, 99669, 0, 0), (0, 230399, 3072, 0, 0), (0, 257022, 5121, 0, 0), (0, 4102, 258041, 0, 0), (0, 94718, 134656, 0, 0), (0, 158378, 103765, 0, 0), (0, 160427, 101716, 0, 0), (0, 28843, 233300, 0, 0), (0, 29355, 232788, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 28715, 233428, 0, 0), (0, 28683, 233460, 0, 0), (0, 28675, 233468, 0, 0), (0, 8194, 253949, 0, 0), (0, 12291, 249852, 0, 0), (0, 61566, 200576, 0, 0), (0, 61562, 200581, 0, 0), (0, 61546, 200597, 0, 0), (0, 61566, 198528, 0, 0), (0, 61482, 200661, 0, 0), (0, 166910, 70657, 0, 0), (0, 166654, 70913, 0, 0), (0, 61566, 200577, 0, 0), (0, 94590, 167552, 0, 0), (0, 94586, 167557, 0, 0), (0, 94570, 167573, 0, 0), (0, 28698, 233445, 0, 0), (0, 24582, 233464, 0, 0), (0, 24582, 237561, 0, 0), (0, 24582, 237560, 0, 0), (0, 166907, 95236, 0, 0), (0, 199171, 62972, 0, 0), (0, 24582, 231416, 0, 0), (0, 4118, 258025, 0, 0), (0, 36950, 225193, 0, 0), (0, 102742, 159401, 0, 0), (0, 101206, 160937, 0, 0), (0, 35030, 227113, 0, 0), (0, 230358, 31785, 0, 0), (0, 62, 262081, 0, 0), (0, 24626, 237517, 0, 0), (0, 46, 262097, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 30, 262113, 0, 0), (0, 32862, 229281, 0, 0), (0, 98654, 163489, 0, 0), (0, 230238, 31905, 0, 0), (0, 94, 262049, 0, 0), (0, 4190, 257953, 0, 0), (0, 199254, 62889, 0, 0), (0, 33118, 229025, 0, 0), (0, 37214, 224929, 0, 0), (0, 14, 262129, 0, 0), (0, 54, 262089, 0, 0), (2, 3, 14, 105, 106), (2, 8, 37214, 104, 107), (2, 8, 33118, 103, 108), (2, 6, 199254, 102, 109), (2, 6, 4190, 101, 110), (2, 6, 94, 100, 111), (2, 7, 31905, 99, 112), (2, 16, 98654, 98, 113), (2, 15, 32862, 97, 114), (2, 4, 30, 96, 115), (2, 14, 262097, 95, 116), (2, 5, 24626, 94, 117), (2, 14, 262081, 93, 118), (2, 5, 31785, 92, 119), (2, 5, 227113, 91, 120), (2, 7, 160937, 90, 121), (2, 16, 102742, 89, 122), (2, 15, 36950, 88, 123), (2, 4, 4118, 87, 124), (2, 10, 231416, 86, 125), (2, 1, 199171, 85, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 166907, 84, 127), (2, 12, 237560, 83, 128), (2, 0, 237561, 82, 129), (2, 11, 233464, 81, 130), (2, 2, 233445, 80, 131), (2, 4, 167573, 79, 132), (2, 2, 167557, 78, 133), (2, 11, 167552, 77, 134), (0, 90602, 138773, 0, 0), (0, 90538, 171605, 0, 0), (0, 57470, 204672, 0, 0), (0, 166551, 95592, 0, 0), (0, 24606, 233440, 0, 0), (0, 24606, 237536, 0, 0), (0, 98791, 163352, 0, 0), (0, 98810, 163333, 0, 0), (0, 133635, 128508, 0, 0), (0, 66006, 196137, 0, 0), (0, 134102, 128041, 0, 0), (0, 133846, 128297, 0, 0), (0, 101214, 160929, 0, 0), (0, 106962, 155181, 0, 0), (2, 3, 14, 105, 106), (2, 8, 37214, 104, 150), (2, 8, 33118, 103, 151), (2, 6, 199254, 102, 152), (2, 6, 4190, 101, 153), (2, 6, 94, 100, 154), (2, 13, 106962, 149, 155), (2, 7, 31905, 99, 156), (2, 7, 160929, 148, 157), (2, 15, 32862, 97, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 30, 96, 159), (2, 14, 262097, 95, 160), (2, 5, 24626, 94, 161), (2, 14, 262081, 93, 162), (2, 5, 128297, 147, 163), (2, 5, 128041, 146, 164), (2, 5, 196137, 145, 165), (2, 10, 231416, 86, 166), (2, 1, 133635, 144, 167), (2, 1, 98810, 143, 168), (2, 12, 237560, 83, 169), (2, 0, 237561, 82, 170), (2, 11, 233464, 81, 171), (2, 2, 98791, 142, 172), (2, 12, 237536, 141, 173), (2, 11, 233440, 140, 174), (2, 4, 166551, 139, 175), (2, 12, 204672, 138, 176), (2, 15, 171605, 137, 177), (2, 4, 138773, 136, 178), (2, 16, 94591, 135, 179), (2, 0, 200577, 76, 180), (2, 0, 70913, 75, 181), (2, 0, 70657, 74, 182), (2, 5, 61482, 73, 183), (2, 10, 198528, 72, 184), (2, 4, 200597, 71, 185), (2, 2, 200581, 70, 186), (2, 11, 200576, 69, 187), (0, 232023, 30120, 0, 0), (0, 123391, 138752, 0, 0), (0, 25087, 237056, 0, 0)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 29098, 233045, 0, 0), (0, 24671, 237472, 0, 0), (0, 24703, 237440, 0, 0), (0, 24607, 237536, 0, 0), (0, 127082, 135061, 0, 0), (0, 69662, 167904, 0, 0), (0, 223914, 38229, 0, 0), (0, 69662, 165856, 0, 0), (0, 69654, 190440, 0, 0), (0, 156650, 105493, 0, 0), (0, 189418, 72725, 0, 0), (0, 221866, 40277, 0, 0), (0, 69662, 167905, 0, 0), (0, 132094, 105473, 0, 0), (0, 69654, 192489, 0, 0), (0, 158702, 103441, 0, 0), (0, 156654, 105489, 0, 0), (0, 24767, 237376, 0, 0), (0, 24831, 237312, 0, 0), (0, 26879, 235264, 0, 0), (0, 57599, 204544, 0, 0), (0, 155903, 106240, 0, 0), (0, 25326, 236817, 0, 0), (0, 25582, 236561, 0, 0), (0, 58350, 203793, 0, 0), (0, 90798, 171345, 0, 0), (0, 8198, 253945, 0, 0), (0, 16390, 245753, 0, 0), (0, 28782, 233361, 0, 0), (0, 69958, 192185, 0, 0), (0, 94234, 167909, 0, 0), (2, 2, 69958, 221, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 28782, 220, 223), (2, 4, 28698, 80, 224), (2, 2, 16390, 219, 225), (2, 2, 8198, 218, 226), (2, 9, 90798, 217, 227), (2, 9, 58350, 216, 228), (2, 9, 25582, 215, 229), (2, 9, 25326, 214, 230), (2, 7, 155903, 213, 231), (2, 7, 57599, 212, 232), (2, 7, 26879, 211, 233), (2, 7, 24831, 210, 234), (2, 7, 24767, 209, 235), (2, 17, 156654, 208, 236), (2, 11, 158702, 207, 237), (2, 0, 192489, 206, 238), (2, 0, 105473, 205, 239), (2, 0, 167905, 204, 240), (2, 17, 221866, 203, 241), (2, 17, 189418, 202, 242), (2, 17, 156650, 201, 243), (2, 10, 190440, 200, 244), (2, 10, 165856, 199, 245), (2, 11, 223914, 198, 246), (2, 11, 167904, 197, 247), (2, 4, 135061, 196, 248), (2, 4, 167573, 79, 249), (2, 4, 24607, 195, 250), (2, 6, 24703, 194, 251), (2, 6, 24671, 193, 252), (2, 8, 29098, 192, 253), (2, 8, 25087, 191, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 123391, 190, 255), (2, 12, 30120, 189, 256), (2, 15, 63615, 188, 257), (2, 13, 12291, 68, 258), (2, 13, 8194, 67, 259), (2, 14, 28675, 66, 260), (2, 3, 28683, 65, 261), (2, 5, 28715, 64, 262), (2, 9, 29355, 63, 263), (2, 7, 28843, 62, 264), (2, 17, 160427, 61, 265), (2, 11, 158378, 60, 266), (2, 11, 134656, 59, 267), (2, 2, 4102, 58, 268), (2, 0, 5121, 57, 269), (2, 11, 3072, 56, 270), (2, 10, 99669, 55, 271), (2, 10, 99668, 54, 272), (2, 10, 99664, 53, 273), (2, 10, 99648, 52, 274), (2, 10, 99584, 51, 275), (2, 10, 132608, 50, 276), (2, 10, 132096, 49, 277), (2, 10, 66560, 48, 278), (2, 2, 134661, 47, 279), (2, 2, 133127, 46, 280), (2, 2, 2055, 45, 281), (2, 2, 7, 44, 282), (2, 2, 6, 43, 283), (2, 1, 133123, 42, 284), (2, 1, 2051, 41, 285), (2, 1, 4098, 40, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 3, 39, 287), (2, 14, 28674, 38, 288), (2, 14, 24578, 37, 289), (2, 4, 134677, 36, 290), (2, 4, 133143, 35, 291), (2, 4, 2071, 34, 292), (2, 4, 23, 33, 293), (2, 6, 134741, 32, 294), (2, 6, 133207, 31, 295), (2, 6, 2135, 30, 296), (2, 6, 87, 29, 297), (2, 0, 134657, 28, 298), (2, 15, 167509, 27, 299), (2, 15, 165975, 26, 300), (2, 15, 34903, 25, 301), (2, 15, 32855, 24, 302), (2, 8, 166231, 23, 303), (2, 8, 35159, 22, 304), (2, 8, 33111, 21, 305), (2, 7, 94378, 20, 306), (2, 16, 229719, 19, 307), (2, 16, 100695, 18, 308), (2, 16, 98647, 17, 309), (2, 12, 103764, 16, 310), (2, 12, 103760, 15, 311), (2, 12, 103744, 14, 312), (2, 12, 103680, 13, 313), (2, 12, 136192, 12, 314), (2, 12, 70656, 11, 315), (2, 12, 7168, 10, 316), (2, 3, 28682, 9, 317), (2, 3, 24586, 8, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 28714, 7, 319), (2, 5, 24618, 6, 320), (2, 7, 28842, 5, 321), (2, 7, 24746, 4, 322), (2, 9, 29354, 3, 323), (2, 9, 25258, 2, 324), (2, 17, 160426, 1, 325), (2, 17, 156330, 0, 326)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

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
private theorem cert_dom : checkD 111 327 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 111 327 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30744

theorem PEqualNP.Outside.L_lib_30744 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [11, 12], [0, 12], [0, 1], [2, 14], [2, 3], [7, 8], [9, 10], [10, 11]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30744.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
