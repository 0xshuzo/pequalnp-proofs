import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30953

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 13], [2, 15], [3, 16], [4, 5], [5, 18], [6, 19], [7, 21], [8, 9], [9, 10], [10, 11], [11, 12], [0, 12], [0, 22], [1, 14], [1, 2], [2, 3], [3, 17], [3, 4], [5, 6], [6, 20], [6, 7], [7, 8], [0, 23], [0, 1]]

def dom0 : List Nat := [16769020, 16744441, 16711667, 16777159, 16515023, 16252831, 14679871, 16776319, 16775423, 16773631, 16770047, 16771070, 12578814, 16752637, 16760825, 16744435, 16580599, 16646119, 16514975, 15204287, 15728447, 14679679, 4194302, 8388604]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 24, ∃ w < 24, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 24) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 24).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 7 && b.testBit 12 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 7 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 12 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 486037, 16291178, 0, 0), (0, 1534613, 15242602, 0, 0), (0, 2058901, 14718314, 0, 0), (0, 223893, 16553322, 0, 0), (0, 1272469, 15504746, 0, 0), (0, 1796757, 14980458, 0, 0), (0, 223877, 16553338, 0, 0), (0, 1796837, 14980378, 0, 0), (0, 2058917, 14718298, 0, 0), (0, 487381, 14192682, 0, 0), (0, 486357, 14193706, 0, 0), (0, 486101, 16291114, 0, 0), (0, 92805, 16684410, 0, 0), (0, 1665765, 15111450, 0, 0), (0, 1927845, 14849370, 0, 0), (0, 487381, 13144106, 0, 0), (0, 486357, 13145130, 0, 0), (0, 486101, 15242538, 0, 0), (0, 27269, 16749946, 0, 0), (0, 1600229, 15176986, 0, 0), (0, 1862309, 14914906, 0, 0), (0, 487381, 12619818, 0, 0), (0, 486357, 12620842, 0, 0), (0, 486101, 14718250, 0, 0), (0, 1535925, 12619786, 0, 0), (0, 1534901, 12620810, 0, 0), (0, 1534645, 15242570, 0, 0), (0, 223989, 14980362, 0, 0), (0, 1010357, 15766858, 0, 0), (0, 27265, 16749950, 0, 0), (0, 1600225, 15176990, 0, 0), (0, 1862393, 14914822, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1632937, 15144278, 0, 0), (0, 1665705, 15111510, 0, 0), (0, 1731241, 15045974, 0, 0), (0, 2098624, 14678591, 0, 0), (0, 10881, 16766334, 0, 0), (0, 1583841, 15193374, 0, 0), (0, 1846009, 14931206, 0, 0), (0, 1616553, 15160662, 0, 0), (0, 1649321, 15127894, 0, 0), (0, 1714857, 15062358, 0, 0), (0, 225165, 12619778, 0, 0), (0, 224141, 12620802, 0, 0), (0, 223885, 16553330, 0, 0), (0, 27389, 14914818, 0, 0), (0, 225165, 12587010, 0, 0), (0, 224141, 12588034, 0, 0), (0, 223885, 16520562, 0, 0), (0, 1600173, 15144274, 0, 0), (0, 2688, 16774527, 0, 0), (0, 1575648, 15201567, 0, 0), (0, 2067198, 14710017, 0, 0), (0, 1624746, 15152469, 0, 0), (0, 14191274, 2585941, 0, 0), (0, 2125820, 12619779, 0, 0), (0, 2125820, 12587011, 0, 0), (0, 2322420, 12619787, 0, 0), (0, 2584532, 14192683, 0, 0), (0, 2584532, 13144107, 0, 0), (0, 2584532, 12619819, 0, 0), (0, 2322318, 12587009, 0, 0), (0, 4182013, 12595202, 0, 0), (0, 2689, 16774526, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1575649, 15201566, 0, 0), (0, 1837817, 14939398, 0, 0), (0, 1608361, 15168854, 0, 0), (0, 1616554, 15160661, 0, 0), (0, 2101120, 14676031, 0, 0), (0, 2101120, 13627455, 0, 0), (0, 2101120, 13103135, 0, 0), (0, 2101120, 12840975, 0, 0), (0, 2101120, 12840967, 0, 0), (0, 2101120, 12611585, 0, 0), (0, 2101120, 12644355, 0, 0), (0, 2101120, 14676095, 0, 0), (0, 2101120, 13103167, 0, 0), (0, 2101120, 12840991, 0, 0), (0, 2101120, 12709895, 0, 0), (0, 2101120, 12595201, 0, 0), (0, 2101120, 12611587, 0, 0), (0, 2101120, 12644359, 0, 0), (0, 68233, 16708982, 0, 0), (0, 133769, 16643446, 0, 0), (0, 2246101, 14531114, 0, 0), (0, 2237908, 14539307, 0, 0), (0, 2164176, 14613039, 0, 0), (0, 2360768, 14416447, 0, 0), (0, 14190506, 489557, 0, 0), (0, 14190506, 2586709, 0, 0), (0, 2101120, 12587008, 0, 0), (0, 2955, 12588032, 0, 0), (0, 2699, 16774516, 0, 0), (0, 35459, 16741756, 0, 0), (0, 192, 16777023, 0, 0), (0, 1048704, 15728511, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2097280, 14679935, 0, 0), (0, 483541, 16293674, 0, 0), (0, 33022, 16744193, 0, 0), (0, 524512, 16252703, 0, 0), (0, 12615934, 4161281, 0, 0), (0, 384, 16776831, 0, 0), (0, 1664, 16775551, 0, 0), (0, 14189994, 490069, 0, 0), (0, 14189738, 2587477, 0, 0), (0, 2099840, 14677375, 0, 0), (0, 3968, 16773247, 0, 0), (0, 14189994, 2587221, 0, 0), (0, 2944, 16774271, 0, 0), (0, 27521, 16749694, 0, 0), (0, 2124417, 14652798, 0, 0), (0, 224133, 16553082, 0, 0), (0, 2321029, 14456186, 0, 0), (0, 486293, 16290922, 0, 0), (0, 2583189, 14194026, 0, 0), (0, 224149, 16553066, 0, 0), (0, 2321045, 14456170, 0, 0), (0, 11137, 16766078, 0, 0), (0, 3681249, 13095966, 0, 0), (0, 93061, 16684154, 0, 0), (0, 3763173, 13014042, 0, 0), (0, 2945, 16774270, 0, 0), (0, 3673057, 13104158, 0, 0), (0, 27525, 16749690, 0, 0), (0, 3697637, 13079578, 0, 0), (0, 448, 16776767, 0, 0), (0, 1048960, 15728255, 0, 0), (0, 1050240, 15726975, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2097600, 14679615, 0, 0), (0, 483797, 16293418, 0, 0), (0, 33278, 16743937, 0, 0), (0, 524768, 16252447, 0, 0), (0, 1607338, 15169877, 0, 0), (0, 12616190, 4161025, 0, 0), (0, 14190250, 2586965, 0, 0), (2, 8, 12616190, 133, 134), (2, 10, 1607338, 132, 135), (2, 8, 524768, 131, 136), (2, 8, 33278, 130, 137), (2, 8, 483797, 129, 138), (2, 8, 2097600, 128, 139), (2, 10, 1050240, 127, 140), (2, 8, 1048960, 126, 141), (2, 8, 448, 125, 142), (2, 2, 3697637, 124, 143), (2, 2, 27525, 123, 144), (2, 0, 3673057, 122, 145), (2, 0, 2945, 121, 146), (2, 16, 3763173, 120, 147), (2, 16, 93061, 119, 148), (2, 13, 3681249, 118, 149), (2, 13, 11137, 117, 150), (2, 4, 2321045, 116, 151), (2, 4, 224149, 115, 152), (2, 18, 2583189, 114, 153), (2, 18, 486293, 113, 154), (2, 17, 2321029, 112, 155), (2, 17, 224133, 111, 156), (2, 14, 2124417, 110, 157), (2, 14, 27521, 109, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 2944, 108, 159), (2, 21, 2587221, 107, 160), (2, 21, 16773247, 106, 161), (2, 11, 2099840, 105, 162), (2, 7, 14189738, 104, 163), (2, 6, 490069, 103, 164), (2, 10, 1664, 102, 165), (2, 8, 384, 101, 166), (2, 7, 12615934, 100, 167), (2, 7, 524512, 99, 168), (2, 7, 33022, 98, 169), (2, 7, 483541, 97, 170), (2, 7, 2097280, 96, 171), (2, 7, 1048704, 95, 172), (2, 7, 192, 94, 173), (2, 23, 16741756, 93, 174), (2, 23, 16774516, 92, 175), (2, 23, 12588032, 91, 176), (2, 23, 12587008, 90, 177), (2, 21, 2586709, 89, 178), (2, 6, 489557, 88, 179), (2, 10, 2360768, 87, 180), (2, 10, 2164176, 86, 181), (2, 10, 2237908, 85, 182), (2, 10, 2246101, 84, 183), (2, 0, 133769, 83, 184), (2, 0, 68233, 82, 185), (2, 2, 12644359, 81, 186), (2, 1, 12611587, 80, 187), (2, 13, 12595201, 79, 188), (2, 16, 12709895, 78, 189), (2, 4, 12840991, 77, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 13103167, 76, 191), (2, 6, 14676095, 75, 192), (2, 15, 12644355, 74, 193), (2, 14, 12611585, 73, 194), (2, 17, 12840967, 72, 195), (2, 3, 12840975, 71, 196), (2, 18, 13103135, 70, 197), (2, 19, 13627455, 69, 198), (2, 20, 14676031, 68, 199), (2, 11, 1616554, 67, 200), (2, 0, 1608361, 66, 201), (2, 0, 1837817, 65, 202), (2, 0, 1575649, 64, 203), (2, 0, 2689, 63, 204), (2, 1, 12595202, 62, 205), (2, 0, 12587009, 61, 206), (2, 5, 12619819, 60, 207), (2, 19, 13144107, 59, 208), (2, 20, 14192683, 58, 209), (2, 3, 12619787, 57, 210), (2, 1, 12587011, 56, 211), (2, 15, 12619779, 55, 212), (2, 11, 14191274, 54, 213), (2, 11, 1624746, 53, 214), (2, 11, 2067198, 52, 215), (2, 11, 1575648, 51, 216), (2, 11, 2688, 50, 217), (2, 1, 15144274, 49, 218), (2, 1, 16520562, 48, 219), (2, 1, 12588034, 47, 220), (2, 1, 12587010, 46, 221), (2, 15, 14914818, 45, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 16553330, 44, 223), (2, 15, 12620802, 43, 224), (2, 15, 12619778, 42, 225), (2, 13, 1714857, 41, 226), (2, 13, 1649321, 40, 227), (2, 13, 1616553, 39, 228), (2, 13, 1846009, 38, 229), (2, 13, 1583841, 37, 230), (2, 13, 10881, 36, 231), (2, 10, 2098624, 35, 232), (2, 14, 1731241, 34, 233), (2, 14, 1665705, 33, 234), (2, 14, 1632937, 32, 235), (2, 14, 1862393, 31, 236), (2, 14, 1600225, 30, 237), (2, 14, 27265, 29, 238), (2, 3, 15766858, 28, 239), (2, 3, 14980362, 27, 240), (2, 3, 15242570, 26, 241), (2, 3, 12620810, 25, 242), (2, 3, 12619786, 24, 243), (2, 5, 14718250, 23, 244), (2, 5, 12620842, 22, 245), (2, 5, 12619818, 21, 246), (2, 2, 1862309, 20, 247), (2, 2, 1600229, 19, 248), (2, 2, 27269, 18, 249), (2, 19, 15242538, 17, 250), (2, 19, 13145130, 16, 251), (2, 19, 13144106, 15, 252), (2, 16, 1927845, 14, 253), (2, 16, 1665765, 13, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 92805, 12, 255), (2, 20, 16291114, 11, 256), (2, 20, 14193706, 10, 257), (2, 20, 14192682, 9, 258), (2, 17, 2058917, 8, 259), (2, 17, 1796837, 7, 260), (2, 17, 223877, 6, 261), (2, 4, 1796757, 5, 262), (2, 4, 1272469, 4, 263), (2, 4, 223893, 3, 264), (2, 18, 2058901, 2, 265), (2, 18, 1534613, 1, 266), (2, 18, 486037, 0, 267)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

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
private theorem cert_dom : checkD 136 268 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 136 268 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30953

theorem PEqualNP.Outside.L_lib_30953 : let N : List (List ℕ) := [[1, 13], [2, 15], [3, 16], [4, 5], [5, 18], [6, 19], [7, 21], [8, 9], [9, 10], [10, 11], [11, 12], [0, 12], [0, 22], [1, 14], [1, 2], [2, 3], [3, 17], [3, 4], [5, 6], [6, 20], [6, 7], [7, 8], [0, 23], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30953.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
