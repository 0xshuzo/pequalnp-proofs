import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30899

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [15, 16], [17, 18], [19, 20], [8, 9], [9, 10], [10, 21], [22, 23, 24], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6, 16], [5, 6], [6, 7, 18], [6, 7], [7, 8, 20], [7, 8], [0, 10], [0, 1, 23, 24], [0, 1, 24], [0, 1]]

def dom0 : List Nat := [33548286, 33546233, 33554403, 33538023, 33456111, 33161183, 31981503, 33553535, 33552639, 31455743, 29360128, 4102, 33550329, 33546227, 33537999, 65632, 33488799, 262336, 33292095, 1048960, 32505471, 31456254, 25165827, 16777219, 16777212]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2255531, 31298900, 0, 0), (0, 2257579, 31296852, 0, 0), (0, 2386603, 31167828, 0, 0), (0, 29517482, 4036949, 0, 0), (0, 4351658, 29202773, 0, 0), (0, 4350378, 29204053, 0, 0), (0, 8546218, 25008213, 0, 0), (0, 29648810, 3905621, 0, 0), (0, 8545962, 25008469, 0, 0), (0, 29648554, 3905877, 0, 0), (0, 156074, 31825493, 0, 0), (0, 287146, 31694421, 0, 0), (0, 418282, 31563285, 0, 0), (0, 1204330, 32350101, 0, 0), (0, 30041450, 3512981, 0, 0), (0, 1335402, 32219029, 0, 0), (0, 418282, 31464981, 0, 0), (0, 1204330, 32251797, 0, 0), (0, 30041450, 3414677, 0, 0), (0, 1335402, 32120725, 0, 0), (0, 156154, 31464965, 0, 0), (0, 1204346, 32251781, 0, 0), (0, 30041466, 3414661, 0, 0), (0, 1335418, 32120709, 0, 0), (0, 29926746, 3627685, 0, 0), (0, 122906, 33431525, 0, 0), (0, 90138, 33464293, 0, 0), (0, 33546235, 8196, 0, 0), (0, 2253482, 31300949, 0, 0), (0, 2255530, 31298901, 0, 0), (0, 2257578, 31296853, 0, 0), (0, 2286250, 31268181, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2319018, 31235413, 0, 0), (0, 2515626, 31038805, 0, 0), (0, 2777770, 30776661, 0, 0), (0, 3302058, 30252373, 0, 0), (0, 6447786, 27106645, 0, 0), (0, 10642090, 22912341, 0, 0), (0, 19030698, 14523733, 0, 0), (0, 156330, 33398101, 0, 0), (0, 158378, 33396053, 0, 0), (0, 160426, 33394005, 0, 0), (0, 189098, 33365333, 0, 0), (0, 221866, 33332565, 0, 0), (0, 418474, 33135957, 0, 0), (0, 680618, 32873813, 0, 0), (0, 1204906, 32349525, 0, 0), (0, 4350634, 29203797, 0, 0), (0, 8544938, 25009493, 0, 0), (0, 16933546, 16620885, 0, 0), (0, 155818, 33398613, 0, 0), (0, 157866, 33396565, 0, 0), (0, 159914, 33394517, 0, 0), (0, 188586, 33365845, 0, 0), (0, 221354, 33333077, 0, 0), (0, 417962, 33136469, 0, 0), (0, 680106, 32874325, 0, 0), (0, 1204394, 32350037, 0, 0), (0, 4350122, 29204309, 0, 0), (0, 8544426, 25010005, 0, 0), (0, 16933034, 16621397, 0, 0), (0, 29519019, 4035412, 0, 0), (0, 31614122, 1940309, 0, 0), (0, 286762, 33267669, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 417834, 33136597, 0, 0), (0, 419882, 33134549, 0, 0), (0, 421930, 33132501, 0, 0), (0, 450602, 33103829, 0, 0), (0, 483370, 33071061, 0, 0), (0, 1466410, 32088021, 0, 0), (0, 4612138, 28942293, 0, 0), (0, 8806442, 24747989, 0, 0), (0, 17195050, 16359381, 0, 0), (0, 29781035, 3773396, 0, 0), (0, 29779754, 3774677, 0, 0), (0, 30304042, 3250389, 0, 0), (0, 31878955, 1675476, 0, 0), (0, 24618, 33529813, 0, 0), (0, 26666, 33527765, 0, 0), (0, 28714, 33525717, 0, 0), (0, 57386, 33497045, 0, 0), (0, 90154, 33464277, 0, 0), (0, 1073194, 32481237, 0, 0), (0, 4218922, 29335509, 0, 0), (0, 8413226, 25141205, 0, 0), (0, 16801834, 16752597, 0, 0), (0, 29387819, 4166612, 0, 0), (0, 29386538, 4167893, 0, 0), (0, 29910826, 3643605, 0, 0), (0, 31485739, 2068692, 0, 0), (0, 24586, 33529845, 0, 0), (0, 26634, 33527797, 0, 0), (0, 28682, 33525749, 0, 0), (0, 90122, 33464309, 0, 0), (0, 4218890, 29335541, 0, 0), (0, 8413194, 25141237, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16801802, 16752629, 0, 0), (0, 29387787, 4166644, 0, 0), (0, 30959562, 2594869, 0, 0), (0, 30992330, 2562101, 0, 0), (0, 31090634, 2463797, 0, 0), (0, 30172490, 3381941, 0, 0), (0, 31485707, 2068724, 0, 0), (0, 8202, 33546229, 0, 0), (0, 10250, 33544181, 0, 0), (0, 12298, 33542133, 0, 0), (0, 4202506, 29351925, 0, 0), (0, 8396810, 25157621, 0, 0), (0, 16785418, 16769013, 0, 0), (0, 29371403, 4183028, 0, 0), (0, 30943178, 2611253, 0, 0), (0, 30975946, 2578485, 0, 0), (0, 31008714, 2545717, 0, 0), (0, 31074250, 2480181, 0, 0), (0, 30156106, 3398325, 0, 0), (0, 31469323, 2085108, 0, 0), (0, 33554419, 12, 0, 0), (0, 30287850, 2218005, 0, 0), (0, 29501354, 4053077, 0, 0), (0, 30287850, 2119701, 0, 0), (0, 29501098, 4053333, 0, 0), (0, 139690, 31841877, 0, 0), (0, 2239147, 31315284, 0, 0), (0, 2050, 33552381, 0, 0), (0, 4098, 33550333, 0, 0), (0, 4194306, 29360125, 0, 0), (0, 8388610, 25165821, 0, 0), (0, 16777218, 16777213, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2051, 33552380, 0, 0), (0, 31426546, 2127885, 0, 0), (0, 29934930, 3619501, 0, 0), (0, 31461123, 2093308, 0, 0), (0, 30279658, 2226197, 0, 0), (0, 29493162, 4061269, 0, 0), (0, 30279658, 2127893, 0, 0), (0, 29492906, 4061525, 0, 0), (0, 131498, 31850069, 0, 0), (0, 2230955, 31323476, 0, 0), (0, 8194, 33546237, 0, 0), (0, 10242, 33544189, 0, 0), (0, 12290, 33542141, 0, 0), (0, 4202498, 29351933, 0, 0), (0, 8396802, 25157629, 0, 0), (0, 16785410, 16769021, 0, 0), (0, 10243, 33544188, 0, 0), (0, 31434738, 2119693, 0, 0), (0, 29943122, 3611309, 0, 0), (0, 2107395, 2085116, 0, 0), (2, 13, 29943122, 146, 147), (2, 13, 31434738, 145, 148), (2, 13, 10243, 144, 149), (2, 13, 16785410, 143, 150), (2, 13, 8396802, 142, 151), (2, 13, 4202498, 141, 152), (2, 13, 12290, 140, 153), (2, 13, 10242, 139, 154), (2, 13, 8194, 138, 155), (2, 24, 31323476, 137, 156), (2, 6, 31850069, 136, 157), (2, 8, 4061525, 135, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 2127893, 134, 159), (2, 20, 4061269, 133, 160), (2, 16, 2226197, 132, 161), (2, 1, 31461123, 131, 162), (2, 1, 29934930, 130, 163), (2, 1, 31426546, 129, 164), (2, 1, 2051, 128, 165), (2, 1, 16777218, 127, 166), (2, 1, 8388610, 126, 167), (2, 1, 4194306, 125, 168), (2, 1, 4098, 124, 169), (2, 1, 2050, 123, 170), (2, 24, 31315284, 122, 171), (2, 6, 31841877, 121, 172), (2, 8, 4053333, 120, 173), (2, 4, 2119701, 119, 174), (2, 20, 4053077, 118, 175), (2, 16, 2218005, 117, 176), (2, 3, 12, 116, 177), (2, 3, 31469323, 115, 178), (2, 3, 30156106, 114, 179), (2, 3, 31074250, 113, 180), (2, 3, 31008714, 112, 181), (2, 3, 30975946, 111, 182), (2, 3, 30943178, 110, 183), (2, 3, 29371403, 109, 184), (2, 3, 16785418, 108, 185), (2, 3, 8396810, 107, 186), (2, 3, 4202506, 106, 187), (2, 3, 12298, 105, 188), (2, 3, 10250, 104, 189), (2, 3, 8202, 103, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 31485707, 102, 191), (2, 14, 30172490, 101, 192), (2, 14, 31090634, 100, 193), (2, 14, 30992330, 99, 194), (2, 14, 30959562, 98, 195), (2, 14, 29387787, 97, 196), (2, 14, 16801802, 96, 197), (2, 14, 8413194, 95, 198), (2, 14, 4218890, 94, 199), (2, 14, 90122, 93, 200), (2, 14, 28682, 92, 201), (2, 14, 26634, 91, 202), (2, 14, 24586, 90, 203), (2, 5, 31485739, 89, 204), (2, 5, 29910826, 88, 205), (2, 5, 29386538, 87, 206), (2, 5, 29387819, 86, 207), (2, 5, 16801834, 85, 208), (2, 5, 8413226, 84, 209), (2, 5, 4218922, 83, 210), (2, 5, 1073194, 82, 211), (2, 5, 90154, 81, 212), (2, 5, 57386, 80, 213), (2, 5, 28714, 79, 214), (2, 5, 26666, 78, 215), (2, 5, 24618, 77, 216), (2, 18, 31878955, 76, 217), (2, 18, 30304042, 75, 218), (2, 18, 29779754, 74, 219), (2, 18, 29781035, 73, 220), (2, 18, 17195050, 72, 221), (2, 18, 8806442, 71, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 4612138, 70, 223), (2, 18, 1466410, 69, 224), (2, 18, 483370, 68, 225), (2, 18, 450602, 67, 226), (2, 18, 421930, 66, 227), (2, 18, 419882, 65, 228), (2, 18, 417834, 64, 229), (2, 18, 286762, 63, 230), (2, 7, 31614122, 62, 231), (2, 7, 29519019, 61, 232), (2, 7, 16933034, 60, 233), (2, 7, 8544426, 59, 234), (2, 7, 4350122, 58, 235), (2, 7, 1204394, 57, 236), (2, 7, 680106, 56, 237), (2, 7, 417962, 55, 238), (2, 7, 221354, 54, 239), (2, 7, 188586, 53, 240), (2, 7, 159914, 52, 241), (2, 7, 157866, 51, 242), (2, 7, 155818, 50, 243), (2, 9, 16933546, 49, 244), (2, 9, 8544938, 48, 245), (2, 9, 4350634, 47, 246), (2, 9, 1204906, 46, 247), (2, 9, 680618, 45, 248), (2, 9, 418474, 44, 249), (2, 9, 221866, 43, 250), (2, 9, 189098, 42, 251), (2, 9, 160426, 41, 252), (2, 9, 158378, 40, 253), (2, 9, 156330, 39, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 21, 19030698, 38, 255), (2, 21, 10642090, 37, 256), (2, 21, 6447786, 36, 257), (2, 21, 3302058, 35, 258), (2, 21, 2777770, 34, 259), (2, 21, 2515626, 33, 260), (2, 21, 2319018, 32, 261), (2, 21, 2286250, 31, 262), (2, 21, 2257578, 30, 263), (2, 21, 2255530, 29, 264), (2, 21, 2253482, 28, 265), (2, 2, 8196, 27, 266), (2, 2, 33464293, 26, 267), (2, 2, 33431525, 25, 268), (2, 2, 3627685, 24, 269), (2, 2, 32120709, 23, 270), (2, 2, 3414661, 22, 271), (2, 2, 32251781, 21, 272), (2, 2, 31464965, 20, 273), (2, 4, 32120725, 19, 274), (2, 4, 3414677, 18, 275), (2, 4, 32251797, 17, 276), (2, 4, 31464981, 16, 277), (2, 16, 32219029, 15, 278), (2, 16, 3512981, 14, 279), (2, 16, 32350101, 13, 280), (2, 16, 31563285, 12, 281), (2, 6, 31694421, 11, 282), (2, 6, 31825493, 10, 283), (2, 8, 3905877, 9, 284), (2, 8, 25008469, 8, 285), (2, 20, 3905621, 7, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 20, 25008213, 6, 287), (2, 20, 29204053, 5, 288), (2, 8, 29202773, 4, 289), (2, 8, 4036949, 3, 290), (2, 24, 31167828, 2, 291), (2, 24, 31296852, 1, 292), (2, 24, 31298900, 0, 293)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 149 294 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 149 294 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30899

theorem PEqualNP.Outside.L_lib_30899 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [15, 16], [17, 18], [19, 20], [8, 9], [9, 10], [10, 21], [22, 23, 24], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6, 16], [5, 6], [6, 7, 18], [6, 7], [7, 8, 20], [7, 8], [0, 10], [0, 1, 23, 24], [0, 1, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30899.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
