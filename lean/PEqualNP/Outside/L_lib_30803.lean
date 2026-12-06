import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30803

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [9, 10], [11, 12], [13, 14], [16, 17], [6, 19], [7, 20], [21, 22], [0, 24], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14, 15], [4, 5, 15], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [7, 8], [0, 8, 22, 23], [0, 8, 23], [0, 8], [0, 1]]

def dom0 : List Nat := [33554424, 33552893, 33548283, 33529847, 33357807, 33030047, 32505663, 27262847, 16776958, 1036, 33553395, 4120, 33550311, 49200, 32816, 33521615, 393312, 262240, 33292191, 33029951, 32505471, 12583169, 8388865, 25165566, 16777212]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1117015, 15660200, 0, 0), (0, 1182551, 15594664, 0, 0), (0, 1119063, 15658152, 0, 0), (0, 1117527, 15659688, 0, 0), (0, 1116501, 32437930, 0, 0), (0, 1117015, 980136, 0, 0), (0, 1182551, 914600, 0, 0), (0, 1119063, 978088, 0, 0), (0, 1117527, 979624, 0, 0), (0, 1116501, 17757866, 0, 0), (0, 9505751, 980008, 0, 0), (0, 9571287, 914472, 0, 0), (0, 9507799, 977960, 0, 0), (0, 9506263, 979496, 0, 0), (0, 9505237, 17757738, 0, 0), (0, 2164949, 31389482, 0, 0), (0, 4262101, 29292330, 0, 0), (0, 9505751, 455720, 0, 0), (0, 9571287, 390184, 0, 0), (0, 9507799, 453672, 0, 0), (0, 9506263, 455208, 0, 0), (0, 9505237, 17233450, 0, 0), (0, 2164949, 30865194, 0, 0), (0, 4262101, 28768042, 0, 0), (0, 1116245, 32438186, 0, 0), (0, 1116757, 32437674, 0, 0), (0, 1117269, 32437162, 0, 0), (0, 1120341, 32434090, 0, 0), (0, 1124437, 32429994, 0, 0), (0, 1132629, 32421802, 0, 0), (0, 1149013, 32405418, 0, 0), (0, 1247317, 32307114, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1378389, 32176042, 0, 0), (0, 3213397, 30341034, 0, 0), (0, 5310549, 28243882, 0, 0), (0, 9504853, 24049578, 0, 0), (0, 67669, 33486762, 0, 0), (0, 68181, 33486250, 0, 0), (0, 68693, 33485738, 0, 0), (0, 71765, 33482666, 0, 0), (0, 75861, 33478570, 0, 0), (0, 84053, 33470378, 0, 0), (0, 100437, 33453994, 0, 0), (0, 198741, 33355690, 0, 0), (0, 329813, 33224618, 0, 0), (0, 2164821, 31389610, 0, 0), (0, 4261973, 29292458, 0, 0), (0, 8456277, 25098154, 0, 0), (0, 2165431, 62472, 0, 0), (0, 2167479, 60424, 0, 0), (0, 2165943, 61960, 0, 0), (0, 2164917, 31389514, 0, 0), (0, 4262069, 29292362, 0, 0), (0, 591925, 32962506, 0, 0), (0, 2230453, 31323978, 0, 0), (0, 329749, 33224682, 0, 0), (0, 460821, 33093610, 0, 0), (0, 15141269, 18413162, 0, 0), (0, 461333, 33093098, 0, 0), (0, 461845, 33092586, 0, 0), (0, 464917, 33089514, 0, 0), (0, 469013, 33085418, 0, 0), (0, 477205, 33077226, 0, 0), (0, 493589, 33060842, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 985109, 32569322, 0, 0), (0, 3606677, 29947754, 0, 0), (0, 16778499, 16775932, 0, 0), (0, 16779011, 16775420, 0, 0), (0, 18876163, 14678268, 0, 0), (0, 20973315, 12581116, 0, 0), (0, 2069, 33552362, 0, 0), (0, 14682517, 18871914, 0, 0), (0, 2581, 33551850, 0, 0), (0, 3093, 33551338, 0, 0), (0, 6165, 33548266, 0, 0), (0, 10261, 33544170, 0, 0), (0, 18453, 33535978, 0, 0), (0, 34837, 33519594, 0, 0), (0, 526357, 33028074, 0, 0), (0, 3147925, 30406506, 0, 0), (0, 2165431, 5128, 0, 0), (0, 2167479, 3080, 0, 0), (0, 2165943, 4616, 0, 0), (0, 2164917, 31332170, 0, 0), (0, 4262069, 29235018, 0, 0), (0, 591925, 32905162, 0, 0), (0, 2230453, 31266634, 0, 0), (0, 4101, 33550330, 0, 0), (0, 6149, 33548282, 0, 0), (0, 14686597, 18867834, 0, 0), (0, 6661, 33547770, 0, 0), (0, 7173, 33547258, 0, 0), (0, 38917, 33515514, 0, 0), (0, 2627813, 30926618, 0, 0), (0, 47109, 33507322, 0, 0), (0, 18307943, 42008, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 55301, 33499130, 0, 0), (0, 2693349, 30861082, 0, 0), (0, 18225991, 648248, 0, 0), (0, 18225991, 123960, 0, 0), (0, 18225991, 15328440, 0, 0), (0, 18750247, 14804184, 0, 0), (0, 20323239, 648280, 0, 0), (0, 2234533, 31319898, 0, 0), (0, 2365605, 31188826, 0, 0), (0, 16259557, 17294874, 0, 0), (0, 16783879, 16770296, 0, 0), (0, 16783879, 2090104, 0, 0), (0, 16783879, 517144, 0, 0), (0, 17238551, 586856, 0, 0), (0, 16845655, 2028712, 0, 0), (0, 17238551, 1635560, 0, 0), (0, 16783879, 2090232, 0, 0), (0, 17893975, 15660456, 0, 0), (0, 17238551, 16315880, 0, 0), (0, 17959511, 15594920, 0, 0), (0, 16783879, 16770552, 0, 0), (0, 16781831, 16772600, 0, 0), (0, 17894487, 15659944, 0, 0), (0, 16844627, 16709804, 0, 0), (0, 16846675, 16707756, 0, 0), (0, 29292195, 2060, 0, 0), (0, 16783107, 16771324, 0, 0), (0, 16852819, 16701612, 0, 0), (0, 16861011, 16693420, 0, 0), (0, 16877395, 16677036, 0, 0), (0, 12453539, 63500, 0, 0), (0, 16910147, 16644284, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 17041155, 16513276, 0, 0), (0, 17827587, 15726844, 0, 0), (0, 11011747, 5765468, 0, 0), (0, 16783365, 16771066, 0, 0), (0, 17238037, 16316394, 0, 0), (0, 17893461, 15660970, 0, 0), (0, 16844885, 16709546, 0, 0), (0, 4615, 33549816, 0, 0), (0, 11011235, 22543196, 0, 0), (2, 24, 33549816, 135, 136), (2, 6, 16844885, 134, 137), (2, 20, 17893461, 133, 138), (2, 18, 17238037, 132, 139), (2, 12, 16783365, 131, 140), (2, 8, 5765468, 130, 141), (2, 10, 17827587, 129, 142), (2, 10, 17041155, 128, 143), (2, 10, 16910147, 127, 144), (2, 15, 63500, 126, 145), (2, 10, 16877395, 125, 146), (2, 10, 16861011, 124, 147), (2, 10, 16852819, 123, 148), (2, 10, 16783107, 122, 149), (2, 3, 2060, 121, 150), (2, 10, 16846675, 120, 151), (2, 10, 16844627, 119, 152), (2, 8, 15659944, 118, 153), (2, 8, 16772600, 117, 154), (2, 8, 16770552, 116, 155), (2, 8, 15594920, 115, 156), (2, 8, 16315880, 114, 157), (2, 8, 15660456, 113, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 2090232, 112, 159), (2, 7, 1635560, 111, 160), (2, 7, 2028712, 110, 161), (2, 6, 586856, 109, 162), (2, 18, 517144, 108, 163), (2, 20, 2090104, 107, 164), (2, 23, 16770296, 106, 165), (2, 12, 16259557, 105, 166), (2, 12, 2365605, 104, 167), (2, 12, 2234533, 103, 168), (2, 6, 648280, 102, 169), (2, 23, 14804184, 101, 170), (2, 23, 15328440, 100, 171), (2, 5, 123960, 99, 172), (2, 19, 648248, 98, 173), (2, 12, 2693349, 97, 174), (2, 12, 55301, 96, 175), (2, 4, 42008, 95, 176), (2, 12, 47109, 94, 177), (2, 12, 2627813, 93, 178), (2, 12, 38917, 92, 179), (2, 12, 7173, 91, 180), (2, 12, 6661, 90, 181), (2, 12, 14686597, 89, 182), (2, 12, 6149, 88, 183), (2, 12, 4101, 87, 184), (2, 3, 31266634, 86, 185), (2, 3, 32905162, 85, 186), (2, 3, 29235018, 84, 187), (2, 3, 31332170, 83, 188), (2, 3, 4616, 82, 189), (2, 3, 3080, 81, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 5128, 80, 191), (2, 4, 3147925, 79, 192), (2, 4, 526357, 78, 193), (2, 4, 34837, 77, 194), (2, 4, 18453, 76, 195), (2, 4, 10261, 75, 196), (2, 4, 6165, 74, 197), (2, 4, 3093, 73, 198), (2, 4, 2581, 72, 199), (2, 4, 14682517, 71, 200), (2, 4, 2069, 70, 201), (2, 10, 20973315, 69, 202), (2, 10, 18876163, 68, 203), (2, 10, 16779011, 67, 204), (2, 10, 16778499, 66, 205), (2, 18, 3606677, 65, 206), (2, 18, 985109, 64, 207), (2, 18, 493589, 63, 208), (2, 18, 477205, 62, 209), (2, 18, 469013, 61, 210), (2, 18, 464917, 60, 211), (2, 18, 461845, 59, 212), (2, 18, 461333, 58, 213), (2, 18, 15141269, 57, 214), (2, 18, 460821, 56, 215), (2, 18, 329749, 55, 216), (2, 15, 31323978, 54, 217), (2, 15, 32962506, 53, 218), (2, 15, 29292362, 52, 219), (2, 15, 31389514, 51, 220), (2, 15, 61960, 50, 221), (2, 15, 60424, 49, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 62472, 48, 223), (2, 6, 8456277, 47, 224), (2, 6, 4261973, 46, 225), (2, 6, 2164821, 45, 226), (2, 6, 329813, 44, 227), (2, 6, 198741, 43, 228), (2, 6, 100437, 42, 229), (2, 6, 84053, 41, 230), (2, 6, 75861, 40, 231), (2, 6, 71765, 39, 232), (2, 6, 68693, 38, 233), (2, 6, 68181, 37, 234), (2, 6, 67669, 36, 235), (2, 20, 9504853, 35, 236), (2, 20, 5310549, 34, 237), (2, 20, 3213397, 33, 238), (2, 20, 1378389, 32, 239), (2, 20, 1247317, 31, 240), (2, 20, 1149013, 30, 241), (2, 20, 1132629, 29, 242), (2, 20, 1124437, 28, 243), (2, 20, 1120341, 27, 244), (2, 20, 1117269, 26, 245), (2, 20, 1116757, 25, 246), (2, 20, 1116245, 24, 247), (2, 5, 28768042, 23, 248), (2, 5, 30865194, 22, 249), (2, 5, 17233450, 21, 250), (2, 5, 455208, 20, 251), (2, 5, 453672, 19, 252), (2, 5, 390184, 18, 253), (2, 5, 455720, 17, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 29292330, 16, 255), (2, 19, 31389482, 15, 256), (2, 19, 17757738, 14, 257), (2, 19, 979496, 13, 258), (2, 19, 977960, 12, 259), (2, 19, 914472, 11, 260), (2, 19, 980008, 10, 261), (2, 7, 17757866, 9, 262), (2, 7, 979624, 8, 263), (2, 7, 978088, 7, 264), (2, 7, 914600, 6, 265), (2, 7, 980136, 5, 266), (2, 23, 32437930, 4, 267), (2, 23, 15659688, 3, 268), (2, 23, 15658152, 2, 269), (2, 23, 15594664, 1, 270), (2, 23, 15660200, 0, 271)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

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
private theorem cert_dom : checkD 138 272 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 138 272 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30803

theorem PEqualNP.Outside.L_lib_30803 : let N : List (List ℕ) := [[1, 2], [9, 10], [11, 12], [13, 14], [16, 17], [6, 19], [7, 20], [21, 22], [0, 24], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14, 15], [4, 5, 15], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [7, 8], [0, 8, 22, 23], [0, 8, 23], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30803.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
