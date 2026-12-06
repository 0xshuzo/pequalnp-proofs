import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30936

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 8], [3, 11], [4, 12], [0, 15], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 3], [3, 4], [4, 13], [0, 14], [0, 4], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [0, 1]]

def dom0 : List Nat := [2097116, 2096889, 2095091, 2093031, 2064366, 2097053, 2096955, 2097017, 2096379, 2095607, 2096115, 2095079, 2084847, 2072574, 2080750, 1998846, 1900541, 1703934, 1310717, 524286, 1048572]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 16 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 21) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 21 ∧ s.testBit y = true}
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
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 16 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 99098, 1998053, 0, 0), (0, 99098, 1996005, 0, 0), (0, 98334, 1994977, 0, 0), (0, 233465, 1835014, 0, 0), (0, 102150, 1995001, 0, 0), (0, 100374, 1996777, 0, 0), (0, 100118, 1997033, 0, 0), (0, 229601, 1838854, 0, 0), (0, 229601, 1836806, 0, 0), (0, 98326, 1998697, 0, 0), (0, 100358, 1996665, 0, 0), (0, 98326, 1998633, 0, 0), (0, 100358, 1996601, 0, 0), (0, 98326, 1998601, 0, 0), (0, 100358, 1996569, 0, 0), (0, 231589, 1865498, 0, 0), (0, 231525, 1865626, 0, 0), (0, 229601, 1867550, 0, 0), (0, 231621, 1865530, 0, 0), (0, 94986, 2002165, 0, 0), (0, 95114, 2002037, 0, 0), (0, 96010, 2001141, 0, 0), (0, 127754, 1969397, 0, 0), (0, 1143562, 953589, 0, 0), (0, 229557, 1867530, 0, 0), (0, 229601, 1867534, 0, 0), (0, 229589, 1867562, 0, 0), (0, 78602, 2018549, 0, 0), (0, 78730, 2018421, 0, 0), (0, 79626, 2017525, 0, 0), (0, 111370, 1985781, 0, 0), (0, 1127178, 969973, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 229557, 1851146, 0, 0), (0, 229601, 1851150, 0, 0), (0, 229589, 1851178, 0, 0), (0, 70410, 2026741, 0, 0), (0, 70538, 2026613, 0, 0), (0, 71434, 2025717, 0, 0), (0, 103178, 1993973, 0, 0), (0, 1118986, 978165, 0, 0), (0, 229557, 1842954, 0, 0), (0, 229601, 1842958, 0, 0), (0, 229589, 1842986, 0, 0), (0, 66314, 2030837, 0, 0), (0, 66442, 2030709, 0, 0), (0, 67338, 2029813, 0, 0), (0, 99082, 1998069, 0, 0), (0, 1114890, 982261, 0, 0), (0, 229557, 1838858, 0, 0), (0, 229601, 1838862, 0, 0), (0, 229589, 1838890, 0, 0), (0, 67330, 2029821, 0, 0), (0, 67458, 2029693, 0, 0), (0, 100098, 1997053, 0, 0), (0, 1115906, 981245, 0, 0), (0, 100114, 1997037, 0, 0), (0, 102146, 1995005, 0, 0), (0, 104210, 1992941, 0, 0), (0, 116498, 1980653, 0, 0), (0, 229557, 1836802, 0, 0), (0, 229589, 1836834, 0, 0), (0, 66306, 2030845, 0, 0), (0, 66434, 2030717, 0, 0), (0, 99074, 1998077, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1114882, 982269, 0, 0), (0, 99090, 1998061, 0, 0), (0, 101122, 1996029, 0, 0), (0, 103186, 1993965, 0, 0), (0, 115474, 1981677, 0, 0), (0, 229557, 1835778, 0, 0), (0, 229589, 1835810, 0, 0), (0, 98326, 1966080, 0, 0), (0, 65794, 2031357, 0, 0), (0, 65922, 2031229, 0, 0), (0, 98562, 1998589, 0, 0), (0, 1114370, 982781, 0, 0), (0, 98578, 1998573, 0, 0), (0, 100610, 1996541, 0, 0), (0, 102674, 1994477, 0, 0), (0, 114962, 1982189, 0, 0), (0, 229557, 1835266, 0, 0), (0, 229589, 1835298, 0, 0), (0, 98326, 917504, 0, 0), (0, 65538, 2031613, 0, 0), (0, 65666, 2031485, 0, 0), (0, 98306, 1998845, 0, 0), (0, 1114114, 983037, 0, 0), (0, 98322, 1998829, 0, 0), (0, 100354, 1996797, 0, 0), (0, 102418, 1994733, 0, 0), (0, 114706, 1982445, 0, 0), (0, 229557, 1835010, 0, 0), (0, 229589, 1835042, 0, 0), (0, 98304, 1998847, 0, 0), (0, 98324, 1998827, 0, 0), (0, 100380, 1996771, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 98548, 1998603, 0, 0), (0, 98580, 1998571, 0, 0), (0, 99348, 1997803, 0, 0), (0, 102416, 1994735, 0, 0), (0, 114704, 1982447, 0, 0), (0, 196608, 1900543, 0, 0), (0, 229376, 1867775, 0, 0), (0, 229396, 1867755, 0, 0), (0, 258248, 1838903, 0, 0), (0, 229620, 1867531, 0, 0), (0, 259016, 1838135, 0, 0), (0, 230420, 1866731, 0, 0), (0, 231424, 1865727, 0, 0), (0, 98326, 393216, 0, 0), (0, 67590, 2029561, 0, 0), (0, 65542, 2031609, 0, 0), (0, 65566, 2031585, 0, 0), (0, 78603, 1985780, 0, 0), (0, 1831880, 265271, 0, 0), (0, 198430, 1898721, 0, 0), (0, 227086, 1870065, 0, 0), (0, 65630, 2029729, 0, 0), (0, 229429, 1867722, 0, 0), (2, 5, 2029729, 117, 118), (2, 14, 227086, 116, 119), (2, 4, 198430, 115, 120), (2, 17, 1831880, 114, 121), (2, 20, 1985780, 113, 122), (2, 4, 65566, 112, 123), (2, 2, 65542, 111, 124), (2, 11, 67590, 110, 125), (0, 196833, 1900318, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 78603, 2018548, 0, 0), (0, 1799112, 298039, 0, 0), (0, 226058, 1871093, 0, 0), (0, 229557, 1867594, 0, 0), (0, 209674, 1887477, 0, 0), (0, 196702, 1896481, 0, 0), (0, 127818, 1969333, 0, 0), (0, 196641, 1867726, 0, 0), (2, 5, 1969333, 134, 135), (2, 5, 1896481, 133, 136), (2, 13, 209674, 132, 137), (2, 6, 1867594, 131, 138), (2, 14, 226058, 130, 139), (2, 17, 1799112, 129, 140), (2, 20, 2018548, 128, 141), (2, 15, 1900318, 127, 142), (2, 7, 2029537, 126, 143), (2, 18, 393216, 109, 144), (2, 17, 231424, 108, 145), (2, 17, 230420, 107, 146), (2, 17, 259016, 106, 147), (2, 17, 229620, 105, 148), (2, 17, 258248, 104, 149), (2, 17, 229396, 103, 150), (2, 17, 229376, 102, 151), (2, 17, 196608, 101, 152), (2, 16, 114704, 100, 153), (2, 16, 102416, 99, 154), (2, 16, 99348, 98, 155), (2, 16, 98580, 97, 156), (2, 16, 98548, 96, 157), (2, 16, 100380, 95, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 98324, 94, 159), (2, 16, 98304, 93, 160), (2, 1, 1835042, 92, 161), (2, 1, 1835010, 91, 162), (2, 1, 114706, 90, 163), (2, 1, 102418, 89, 164), (2, 1, 100354, 88, 165), (2, 1, 98322, 87, 166), (2, 1, 1114114, 86, 167), (2, 1, 98306, 85, 168), (2, 1, 65666, 84, 169), (2, 1, 65538, 83, 170), (2, 19, 917504, 82, 171), (2, 8, 1835298, 81, 172), (2, 8, 1835266, 80, 173), (2, 8, 114962, 79, 174), (2, 8, 102674, 78, 175), (2, 8, 100610, 77, 176), (2, 8, 98578, 76, 177), (2, 8, 1114370, 75, 178), (2, 8, 98562, 74, 179), (2, 8, 65922, 73, 180), (2, 8, 65794, 72, 181), (2, 20, 1966080, 71, 182), (2, 9, 1835810, 70, 183), (2, 9, 1835778, 69, 184), (2, 9, 115474, 68, 185), (2, 9, 103186, 67, 186), (2, 9, 101122, 66, 187), (2, 9, 99090, 65, 188), (2, 9, 1114882, 64, 189), (2, 9, 99074, 63, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 66434, 62, 191), (2, 9, 66306, 61, 192), (2, 10, 1836834, 60, 193), (2, 10, 1836802, 59, 194), (2, 10, 116498, 58, 195), (2, 10, 104210, 57, 196), (2, 10, 102146, 56, 197), (2, 10, 100114, 55, 198), (2, 10, 1115906, 54, 199), (2, 10, 100098, 53, 200), (2, 10, 67458, 52, 201), (2, 10, 67330, 51, 202), (2, 3, 1838890, 50, 203), (2, 3, 1838862, 49, 204), (2, 3, 1838858, 48, 205), (2, 3, 1114890, 47, 206), (2, 3, 99082, 46, 207), (2, 3, 67338, 45, 208), (2, 3, 66442, 44, 209), (2, 3, 66314, 43, 210), (2, 12, 1842986, 42, 211), (2, 12, 1842958, 41, 212), (2, 12, 1842954, 40, 213), (2, 12, 1118986, 39, 214), (2, 12, 103178, 38, 215), (2, 12, 71434, 37, 216), (2, 12, 70538, 36, 217), (2, 12, 70410, 35, 218), (2, 13, 1851178, 34, 219), (2, 13, 1851150, 33, 220), (2, 13, 1851146, 32, 221), (2, 13, 1127178, 31, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 111370, 30, 223), (2, 13, 79626, 29, 224), (2, 13, 78730, 28, 225), (2, 13, 78602, 27, 226), (2, 14, 1867562, 26, 227), (2, 14, 1867534, 25, 228), (2, 14, 1867530, 24, 229), (2, 14, 1143562, 23, 230), (2, 14, 127754, 22, 231), (2, 14, 96010, 21, 232), (2, 14, 95114, 20, 233), (2, 14, 94986, 19, 234), (2, 4, 1865530, 18, 235), (2, 4, 1867550, 17, 236), (2, 4, 1865626, 16, 237), (2, 4, 1865498, 15, 238), (2, 0, 1996569, 14, 239), (2, 0, 1998601, 13, 240), (2, 5, 1996601, 12, 241), (2, 5, 1998633, 11, 242), (2, 6, 1996665, 10, 243), (2, 6, 1998697, 9, 244), (2, 2, 1836806, 8, 245), (2, 11, 1838854, 7, 246), (2, 7, 1997033, 6, 247), (2, 7, 1996777, 5, 248), (2, 7, 1995001, 4, 249), (2, 2, 1835014, 3, 250), (2, 7, 1994977, 2, 251), (2, 2, 1996005, 1, 252), (2, 11, 1998053, 0, 253)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 21) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 21) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 21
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
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 21) (hI : Inv m d)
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
    (List.range 21).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 21).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 21).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 21) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 21, (∀ w ∈ m x, w < 21 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 121 254 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 121 254 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30936

theorem PEqualNP.Outside.L_lib_30936 : let N : List (List ℕ) := [[1, 5], [2, 8], [3, 11], [4, 12], [0, 15], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 3], [3, 4], [4, 13], [0, 14], [0, 4], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30936.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
