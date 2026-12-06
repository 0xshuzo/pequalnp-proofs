import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31204

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 22], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [0, 2], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [0, 1]]

def dom0 : List Nat := [268435444, 268435321, 264241146, 268435429, 268435403, 268435357, 268435385, 268435067, 268434686, 268433915, 268432382, 268429307, 268423166, 268410875, 268386302, 268337147, 268238846, 268042235, 267649022, 266862587, 265289726, 266338298, 255852542, 243269629, 218103806, 167772157, 67108862, 134217724]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 25 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 28, ∃ w < 28, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 28) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 28).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 10 && b.testBit 25 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 28) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 28 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 28 ∧ s.testBit y = true}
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
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 10 < 28) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 25 < 28) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1053, 264242146, 0, 0), (0, 4193280, 264242175, 0, 0), (0, 4193792, 264241663, 0, 0), (0, 4194178, 264241277, 0, 0), (0, 4194210, 264241245, 0, 0), (0, 4194274, 264241181, 0, 0), (0, 16777090, 251658365, 0, 0), (0, 138411906, 130023549, 0, 0), (0, 1053, 264241634, 0, 0), (0, 2096128, 266339327, 0, 0), (0, 2096640, 266338815, 0, 0), (0, 2097026, 266338429, 0, 0), (0, 2097058, 266338397, 0, 0), (0, 2097122, 266338333, 0, 0), (0, 14679938, 253755517, 0, 0), (0, 136314754, 132120701, 0, 0), (0, 1053, 264241378, 0, 0), (0, 1047552, 267387903, 0, 0), (0, 1048064, 267387391, 0, 0), (0, 1048450, 267387005, 0, 0), (0, 1048482, 267386973, 0, 0), (0, 1048546, 267386909, 0, 0), (0, 13631362, 254804093, 0, 0), (0, 135266178, 133169277, 0, 0), (0, 1053, 264241250, 0, 0), (0, 523264, 267912191, 0, 0), (0, 523776, 267911679, 0, 0), (0, 524162, 267911293, 0, 0), (0, 524194, 267911261, 0, 0), (0, 524258, 267911197, 0, 0), (0, 13107074, 255328381, 0, 0), (0, 134741890, 133693565, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 261120, 268174335, 0, 0), (0, 261632, 268173823, 0, 0), (0, 262018, 268173437, 0, 0), (0, 262050, 268173405, 0, 0), (0, 262114, 268173341, 0, 0), (0, 12844930, 255590525, 0, 0), (0, 134479746, 133955709, 0, 0), (0, 130048, 268305407, 0, 0), (0, 130560, 268304895, 0, 0), (0, 130946, 268304509, 0, 0), (0, 130978, 268304477, 0, 0), (0, 131042, 268304413, 0, 0), (0, 12713858, 255721597, 0, 0), (0, 134348674, 134086781, 0, 0), (0, 29363716, 239071739, 0, 0), (0, 29363732, 239071723, 0, 0), (0, 29363780, 239071675, 0, 0), (0, 29371908, 239063547, 0, 0), (0, 29396484, 239038971, 0, 0), (0, 29494788, 238940667, 0, 0), (0, 29888004, 238547451, 0, 0), (0, 31460868, 236974587, 0, 0), (0, 29363740, 239071715, 0, 0), (0, 29363828, 239071627, 0, 0), (0, 29376004, 239059451, 0, 0), (0, 29421060, 239014395, 0, 0), (0, 29593092, 238842363, 0, 0), (0, 30281220, 238154235, 0, 0), (0, 33033732, 235401723, 0, 0), (0, 1145, 268434310, 0, 0), (0, 1401, 268434054, 0, 0), (0, 1913, 268433542, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5241, 268430214, 0, 0), (0, 17529, 268417926, 0, 0), (0, 66681, 268368774, 0, 0), (0, 263289, 268172166, 0, 0), (0, 1049721, 267385734, 0, 0), (0, 3146873, 265288582, 0, 0), (0, 16778361, 251657094, 0, 0), (0, 67110009, 201325446, 0, 0), (0, 201327737, 67107718, 0, 0), (0, 1529, 268433926, 0, 0), (0, 1031, 268433528, 0, 0), (0, 1411, 268434044, 0, 0), (0, 4194107, 264241348, 0, 0), (0, 205520640, 62914815, 0, 0), (0, 203423488, 65011967, 0, 0), (0, 1031, 134215800, 0, 0), (0, 1411, 134216316, 0, 0), (0, 4194107, 130023620, 0, 0), (0, 202374912, 66060543, 0, 0), (0, 1031, 67106936, 0, 0), (0, 1411, 67107452, 0, 0), (0, 4194107, 62914756, 0, 0), (0, 7289, 268428166, 0, 0), (0, 29817, 268405638, 0, 0), (0, 115833, 268319622, 0, 0), (0, 459897, 267975558, 0, 0), (0, 1836153, 266599302, 0, 0), (0, 12585990, 255848953, 0, 0), (0, 29361273, 239074182, 0, 0), (0, 3588, 268431867, 0, 0), (0, 3604, 268431851, 0, 0), (0, 3652, 268431803, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3612, 268431843, 0, 0), (0, 3700, 268431755, 0, 0), (0, 4195449, 264240006, 0, 0), (0, 25166969, 243268486, 0, 0), (0, 4197892, 264237563, 0, 0), (0, 4197908, 264237547, 0, 0), (0, 4197956, 264237499, 0, 0), (0, 4197916, 264237539, 0, 0), (0, 4198004, 264237451, 0, 0), (0, 201850624, 66584831, 0, 0), (0, 201588480, 66846975, 0, 0), (0, 201457408, 66978047, 0, 0), (0, 8389753, 260045702, 0, 0), (0, 8390009, 260045446, 0, 0), (0, 8390521, 260044934, 0, 0), (0, 8393849, 260041606, 0, 0), (0, 8406137, 260029318, 0, 0), (0, 8455289, 259980166, 0, 0), (0, 8651897, 259783558, 0, 0), (0, 9438329, 258997126, 0, 0), (0, 11535481, 256899974, 0, 0), (0, 75498617, 192936838, 0, 0), (0, 209716345, 58719110, 0, 0), (0, 8390137, 260045318, 0, 0), (0, 8395897, 260039558, 0, 0), (0, 8418425, 260017030, 0, 0), (0, 8504441, 259931014, 0, 0), (0, 8848505, 259586950, 0, 0), (0, 10224761, 258210694, 0, 0), (0, 12586500, 255848955, 0, 0), (0, 222302086, 46133369, 0, 0), (0, 20975110, 247460345, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 230686712, 37748743, 0, 0), (0, 228589560, 39845895, 0, 0), (0, 1053, 268434402, 0, 0), (0, 227540984, 40894471, 0, 0), (0, 20974726, 247460729, 0, 0), (0, 20975494, 247459961, 0, 0), (0, 155193222, 113242233, 0, 0), (0, 226495492, 41939963, 0, 0), (0, 1031, 268434424, 0, 0), (0, 1031, 268433912, 0, 0), (0, 4193979, 264241476, 0, 0), (0, 88083718, 180351609, 0, 0), (0, 222301190, 46134265, 0, 0), (0, 92277764, 176157691, 0, 0), (0, 227016056, 41419399, 0, 0), (0, 226753912, 41681543, 0, 0), (0, 226622840, 41812615, 0, 0), (0, 1155, 268434300, 0, 0), (0, 1163, 268434292, 0, 0), (0, 5251, 268430204, 0, 0), (0, 17539, 268417916, 0, 0), (0, 66691, 268368764, 0, 0), (0, 263299, 268172156, 0, 0), (0, 1049731, 267385724, 0, 0), (0, 2098307, 266337148, 0, 0), (0, 1211, 268434244, 0, 0), (0, 7299, 268428156, 0, 0), (0, 226495748, 41939707, 0, 0), (2, 7, 7299, 154, 155), (2, 7, 1211, 153, 156), (2, 7, 2098307, 152, 157), (2, 7, 1049731, 151, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 263299, 150, 159), (2, 7, 66691, 149, 160), (2, 7, 17539, 148, 161), (2, 7, 5251, 147, 162), (2, 7, 1163, 146, 163), (2, 7, 1155, 145, 164), (2, 16, 226622840, 144, 165), (2, 17, 226753912, 143, 166), (2, 18, 227016056, 142, 167), (2, 26, 92277764, 141, 168), (2, 25, 46134265, 140, 169), (2, 25, 180351609, 139, 170), (2, 8, 264241476, 138, 171), (2, 8, 268433912, 137, 172), (2, 9, 268434424, 136, 173), (2, 27, 226495492, 135, 174), (2, 24, 155193222, 134, 175), (2, 24, 20975494, 133, 176), (2, 24, 20974726, 132, 177), (2, 19, 227540984, 131, 178), (2, 9, 268434402, 130, 179), (2, 20, 228589560, 129, 180), (2, 21, 230686712, 128, 181), (2, 24, 20975110, 127, 182), (2, 25, 46133369, 126, 183), (2, 23, 12586500, 125, 184), (2, 23, 10224761, 124, 185), (2, 23, 8848505, 123, 186), (2, 23, 8504441, 122, 187), (2, 23, 8418425, 121, 188), (2, 23, 8395897, 120, 189), (2, 23, 8390137, 119, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 23, 209716345, 118, 191), (2, 23, 75498617, 117, 192), (2, 23, 11535481, 116, 193), (2, 23, 9438329, 115, 194), (2, 23, 8651897, 114, 195), (2, 23, 8455289, 113, 196), (2, 23, 8406137, 112, 197), (2, 23, 8393849, 111, 198), (2, 23, 8390521, 110, 199), (2, 23, 8390009, 109, 200), (2, 23, 8389753, 108, 201), (2, 16, 201457408, 107, 202), (2, 17, 201588480, 106, 203), (2, 18, 201850624, 105, 204), (2, 22, 4198004, 104, 205), (2, 22, 4197916, 103, 206), (2, 22, 4197956, 102, 207), (2, 22, 4197908, 101, 208), (2, 22, 4197892, 100, 209), (2, 22, 243268486, 99, 210), (2, 6, 4195449, 98, 211), (2, 2, 3700, 97, 212), (2, 2, 3612, 96, 213), (2, 2, 3652, 95, 214), (2, 2, 3604, 94, 215), (2, 2, 3588, 93, 216), (2, 2, 239074182, 92, 217), (2, 6, 255848953, 91, 218), (2, 6, 1836153, 90, 219), (2, 6, 459897, 89, 220), (2, 6, 115833, 88, 221), (2, 6, 29817, 87, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 7289, 86, 223), (2, 25, 62914756, 85, 224), (2, 25, 67107452, 84, 225), (2, 25, 67106936, 83, 226), (2, 19, 202374912, 82, 227), (2, 26, 130023620, 81, 228), (2, 26, 134216316, 80, 229), (2, 26, 134215800, 79, 230), (2, 20, 203423488, 78, 231), (2, 21, 205520640, 77, 232), (2, 27, 264241348, 76, 233), (2, 27, 268434044, 75, 234), (2, 27, 268433528, 74, 235), (2, 6, 1529, 73, 236), (2, 6, 201327737, 72, 237), (2, 6, 67110009, 71, 238), (2, 6, 16778361, 70, 239), (2, 6, 3146873, 69, 240), (2, 6, 1049721, 68, 241), (2, 6, 263289, 67, 242), (2, 6, 66681, 66, 243), (2, 6, 17529, 65, 244), (2, 6, 5241, 64, 245), (2, 6, 1913, 63, 246), (2, 6, 1401, 62, 247), (2, 6, 1145, 61, 248), (2, 24, 33033732, 60, 249), (2, 24, 30281220, 59, 250), (2, 24, 29593092, 58, 251), (2, 24, 29421060, 57, 252), (2, 24, 29376004, 56, 253), (2, 24, 29363828, 55, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 24, 29363740, 54, 255), (2, 24, 31460868, 53, 256), (2, 24, 29888004, 52, 257), (2, 24, 29494788, 51, 258), (2, 24, 29396484, 50, 259), (2, 24, 29371908, 49, 260), (2, 24, 29363780, 48, 261), (2, 24, 29363732, 47, 262), (2, 24, 29363716, 46, 263), (2, 16, 134348674, 45, 264), (2, 16, 12713858, 44, 265), (2, 16, 131042, 43, 266), (2, 16, 130978, 42, 267), (2, 16, 130946, 41, 268), (2, 16, 130560, 40, 269), (2, 16, 130048, 39, 270), (2, 17, 134479746, 38, 271), (2, 17, 12844930, 37, 272), (2, 17, 262114, 36, 273), (2, 17, 262050, 35, 274), (2, 17, 262018, 34, 275), (2, 17, 261632, 33, 276), (2, 17, 261120, 32, 277), (2, 18, 134741890, 31, 278), (2, 18, 13107074, 30, 279), (2, 18, 524258, 29, 280), (2, 18, 524194, 28, 281), (2, 18, 524162, 27, 282), (2, 18, 523776, 26, 283), (2, 18, 523264, 25, 284), (2, 1, 264241250, 24, 285), (2, 19, 135266178, 23, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 13631362, 22, 287), (2, 19, 1048546, 21, 288), (2, 19, 1048482, 20, 289), (2, 19, 1048450, 19, 290), (2, 19, 1048064, 18, 291), (2, 19, 1047552, 17, 292), (2, 7, 264241378, 16, 293), (2, 20, 136314754, 15, 294), (2, 20, 14679938, 14, 295), (2, 20, 2097122, 13, 296), (2, 20, 2097058, 12, 297), (2, 20, 2097026, 11, 298), (2, 20, 2096640, 10, 299), (2, 20, 2096128, 9, 300), (2, 8, 264241634, 8, 301), (2, 21, 138411906, 7, 302), (2, 21, 16777090, 6, 303), (2, 21, 4194274, 5, 304), (2, 21, 4194210, 4, 305), (2, 21, 4194178, 3, 306), (2, 21, 4193792, 2, 307), (2, 21, 4193280, 1, 308), (2, 9, 264242146, 0, 309)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 28) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 28) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 28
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
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 28) (hI : Inv m d)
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
    (List.range 28).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 28).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 28).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 28) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 28, (∀ w ∈ m x, w < 28 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 157 310 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 28, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 157 310 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31204

theorem PEqualNP.Outside.L_lib_31204 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 22], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [0, 2], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [0, 1]]
∀ M : List (List ℕ), M.length = 28 →
  (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 25 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31204.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
