import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30995

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]

def dom0 : List Nat := [2097144, 2097137, 2097123, 2097095, 2097039, 2096927, 2096703, 2096255, 2095359, 2093567, 2089983, 2082815, 2068479, 2039807, 1982463, 1867775, 1638399, 1179647, 262143, 524286, 1048572]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 6 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 6 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 699061, 1398090, 0, 0), (0, 699071, 1398080, 0, 0), (0, 699055, 1398096, 0, 0), (0, 699023, 1398128, 0, 0), (0, 699051, 1398100, 0, 0), (0, 699071, 349504, 0, 0), (0, 699055, 349520, 0, 0), (0, 699023, 349552, 0, 0), (0, 699051, 349524, 0, 0), (0, 436927, 87360, 0, 0), (0, 436911, 87376, 0, 0), (0, 699023, 87408, 0, 0), (0, 436907, 87380, 0, 0), (0, 1682111, 21824, 0, 0), (0, 1682095, 21840, 0, 0), (0, 699023, 21872, 0, 0), (0, 1682091, 21844, 0, 0), (0, 23, 2097128, 0, 0), (0, 524309, 1572842, 0, 0), (0, 699029, 1398122, 0, 0), (0, 1398047, 699104, 0, 0), (0, 1398047, 174816, 0, 0), (0, 1398047, 43744, 0, 0), (0, 1398047, 10976, 0, 0), (0, 1398047, 2784, 0, 0), (0, 1398047, 736, 0, 0), (0, 1698495, 5440, 0, 0), (0, 1698479, 5456, 0, 0), (0, 699023, 5488, 0, 0), (0, 1698475, 5460, 0, 0), (0, 1702591, 1344, 0, 0), (0, 1702575, 1360, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 699023, 1392, 0, 0), (0, 1702571, 1364, 0, 0), (0, 524289, 1572862, 0, 0), (0, 1048577, 1048574, 0, 0), (0, 699049, 1398102, 0, 0), (0, 3, 2097148, 0, 0), (0, 13, 2097138, 0, 0), (0, 699069, 1398082, 0, 0), (0, 699053, 1398098, 0, 0), (0, 699021, 1398130, 0, 0), (0, 29, 2097122, 0, 0), (0, 699011, 1398140, 0, 0), (0, 699011, 349564, 0, 0), (0, 699011, 87420, 0, 0), (0, 1398039, 699112, 0, 0), (0, 1398045, 699106, 0, 0), (0, 699011, 21884, 0, 0), (0, 1398039, 174824, 0, 0), (0, 1223339, 873812, 0, 0), (0, 1835011, 262140, 0, 0), (0, 1835019, 262132, 0, 0), (0, 786433, 1310718, 0, 0), (0, 436867, 5500, 0, 0), (0, 1398039, 43752, 0, 0), (0, 1092267, 1004884, 0, 0), (0, 1878699, 218452, 0, 0), (0, 2031619, 65532, 0, 0), (0, 2031627, 65524, 0, 0), (0, 720897, 1376254, 0, 0), (0, 1682051, 1404, 0, 0), (0, 1398039, 10984, 0, 0), (0, 1059499, 1037652, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1845931, 251220, 0, 0), (0, 2042539, 54612, 0, 0), (0, 2080771, 16380, 0, 0), (0, 2080779, 16372, 0, 0), (0, 770049, 1327102, 0, 0), (0, 1398039, 2792, 0, 0), (0, 1051307, 1045844, 0, 0), (0, 1837739, 259412, 0, 0), (0, 2083499, 13652, 0, 0), (0, 2093059, 4092, 0, 0), (0, 2093067, 4084, 0, 0), (0, 782337, 1314814, 0, 0), (0, 1702531, 380, 0, 0), (0, 47, 2097104, 0, 0), (0, 63, 2097088, 0, 0), (0, 1835051, 262100, 0, 0), (0, 2093099, 4052, 0, 0), (0, 1702531, 124, 0, 0), (0, 1398037, 106, 0, 0), (0, 1398039, 744, 0, 0), (0, 1049259, 1047892, 0, 0), (0, 1835691, 261460, 0, 0), (0, 2093739, 3412, 0, 0), (0, 2096171, 980, 0, 0), (0, 2096131, 1020, 0, 0), (0, 2096139, 1012, 0, 0), (0, 785409, 1311742, 0, 0), (0, 5, 2097146, 0, 0), (0, 7, 2097144, 0, 0), (0, 524293, 1572858, 0, 0), (0, 699045, 1398106, 0, 0), (0, 699065, 1398086, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 831, 192, 0, 0), (0, 2096319, 832, 0, 0), (0, 785665, 1311486, 0, 0), (0, 2096427, 724, 0, 0), (0, 573, 2096578, 0, 0), (0, 567, 2096576, 0, 0), (0, 565, 2096586, 0, 0), (0, 567, 1048000, 0, 0), (0, 567, 261568, 0, 0), (0, 567, 64960, 0, 0), (0, 567, 15808, 0, 0), (0, 567, 3520, 0, 0), (0, 567, 523712, 0, 0), (0, 567, 130496, 0, 0), (0, 436739, 611836, 0, 0), (0, 567, 32192, 0, 0), (0, 1157635, 939516, 0, 0), (0, 1080835, 1015932, 0, 0), (0, 1072643, 1024124, 0, 0), (0, 1078787, 1017980, 0, 0), (0, 785835, 1311316, 0, 0), (0, 703915, 1393236, 0, 0), (0, 699819, 1397332, 0, 0), (0, 567, 7616, 0, 0), (0, 1075715, 1021436, 0, 0), (0, 567, 1472, 0, 0), (0, 1055235, 1041916, 0, 0), (0, 567, 448, 0, 0), (0, 1050115, 1047036, 0, 0), (0, 1049003, 1048148, 0, 0), (0, 1398551, 232, 0, 0), (0, 1050115, 1046780, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1440939, 656212, 0, 0), (2, 7, 1046780, 127, 128), (2, 7, 232, 126, 129), (2, 6, 1048148, 125, 130), (2, 8, 1047036, 124, 131), (2, 8, 448, 123, 132), (2, 10, 1041916, 122, 133), (2, 10, 1472, 121, 134), (2, 12, 1021436, 120, 135), (2, 12, 7616, 119, 136), (2, 6, 1397332, 118, 137), (2, 6, 1393236, 117, 138), (2, 6, 1311316, 116, 139), (2, 6, 1017980, 115, 140), (2, 6, 1024124, 114, 141), (2, 6, 1015932, 113, 142), (2, 14, 939516, 112, 143), (2, 14, 32192, 111, 144), (2, 16, 611836, 110, 145), (2, 16, 130496, 109, 146), (2, 18, 523712, 108, 147), (2, 11, 3520, 107, 148), (2, 13, 15808, 106, 149), (2, 15, 64960, 105, 150), (2, 17, 261568, 104, 151), (2, 19, 1048000, 103, 152), (2, 3, 2096586, 102, 153), (2, 20, 2096576, 101, 154), (2, 1, 2096578, 100, 155), (2, 5, 2096427, 99, 156), (2, 0, 785665, 98, 157), (2, 9, 832, 97, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 192, 96, 159), (2, 0, 699065, 95, 160), (2, 2, 699045, 94, 161), (2, 2, 524293, 93, 162), (2, 2, 7, 92, 163), (2, 2, 5, 91, 164), (2, 0, 785409, 90, 165), (2, 3, 2096139, 89, 166), (2, 1, 2096131, 88, 167), (2, 5, 2096171, 87, 168), (2, 9, 2093739, 86, 169), (2, 9, 1835691, 85, 170), (2, 9, 1049259, 84, 171), (2, 9, 744, 83, 172), (2, 6, 106, 82, 173), (2, 6, 124, 81, 174), (2, 5, 2093099, 80, 175), (2, 5, 1835051, 79, 176), (2, 5, 63, 78, 177), (2, 5, 47, 77, 178), (2, 8, 380, 76, 179), (2, 0, 782337, 75, 180), (2, 3, 2093067, 74, 181), (2, 1, 2093059, 73, 182), (2, 11, 2083499, 72, 183), (2, 11, 1837739, 71, 184), (2, 11, 1051307, 70, 185), (2, 11, 2792, 69, 186), (2, 0, 770049, 68, 187), (2, 3, 2080779, 67, 188), (2, 1, 2080771, 66, 189), (2, 13, 2042539, 65, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 1845931, 64, 191), (2, 13, 1059499, 63, 192), (2, 13, 10984, 62, 193), (2, 10, 1404, 61, 194), (2, 0, 720897, 60, 195), (2, 3, 2031627, 59, 196), (2, 1, 2031619, 58, 197), (2, 15, 1878699, 57, 198), (2, 15, 1092267, 56, 199), (2, 15, 43752, 55, 200), (2, 12, 5500, 54, 201), (2, 0, 786433, 53, 202), (2, 3, 1835019, 52, 203), (2, 1, 1835011, 51, 204), (2, 17, 1223339, 50, 205), (2, 17, 174824, 49, 206), (2, 14, 21884, 48, 207), (2, 19, 699106, 47, 208), (2, 19, 699112, 46, 209), (2, 16, 87420, 45, 210), (2, 18, 349564, 44, 211), (2, 20, 1398140, 43, 212), (2, 4, 29, 42, 213), (2, 1, 1398130, 41, 214), (2, 1, 1398098, 40, 215), (2, 1, 1398082, 39, 216), (2, 3, 13, 38, 217), (2, 1, 3, 37, 218), (2, 0, 699049, 36, 219), (2, 0, 1048577, 35, 220), (2, 0, 524289, 34, 221), (2, 10, 1364, 33, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1392, 32, 223), (2, 10, 1360, 31, 224), (2, 10, 1344, 30, 225), (2, 12, 5460, 29, 226), (2, 12, 5488, 28, 227), (2, 12, 5456, 27, 228), (2, 12, 5440, 26, 229), (2, 9, 736, 25, 230), (2, 11, 2784, 24, 231), (2, 13, 10976, 23, 232), (2, 15, 43744, 22, 233), (2, 17, 174816, 21, 234), (2, 19, 699104, 20, 235), (2, 4, 699029, 19, 236), (2, 4, 524309, 18, 237), (2, 4, 23, 17, 238), (2, 14, 21844, 16, 239), (2, 14, 21872, 15, 240), (2, 14, 21840, 14, 241), (2, 14, 21824, 13, 242), (2, 16, 87380, 12, 243), (2, 16, 87408, 11, 244), (2, 16, 87376, 10, 245), (2, 16, 87360, 9, 246), (2, 18, 349524, 8, 247), (2, 18, 349552, 7, 248), (2, 18, 349520, 6, 249), (2, 18, 349504, 5, 250), (2, 20, 1398100, 4, 251), (2, 20, 1398128, 3, 252), (2, 20, 1398096, 2, 253), (2, 20, 1398080, 1, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 1398090, 0, 255)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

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
private theorem cert_dom : checkD 130 256 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 130 256 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30995

theorem PEqualNP.Outside.L_lib_30995 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30995.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
