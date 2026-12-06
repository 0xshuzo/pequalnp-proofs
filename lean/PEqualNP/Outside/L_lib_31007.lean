import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31007

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]

def dom0 : List Nat := [2097144, 2097137, 2097123, 2097095, 2097039, 2096927, 2096703, 2096255, 2095359, 2093567, 2089983, 2082815, 2068479, 2039807, 1982463, 1867775, 1638399, 1179647, 262143, 524286, 1048572]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 8 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 8 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 699093, 1398058, 0, 0), (0, 699125, 1398026, 0, 0), (0, 699061, 1398090, 0, 0), (0, 698933, 1398218, 0, 0), (0, 699135, 1398016, 0, 0), (0, 699071, 1398080, 0, 0), (0, 698943, 1398208, 0, 0), (0, 699055, 1398096, 0, 0), (0, 698895, 1398256, 0, 0), (0, 699051, 1398100, 0, 0), (0, 699135, 349440, 0, 0), (0, 699071, 349504, 0, 0), (0, 698943, 349632, 0, 0), (0, 699055, 349520, 0, 0), (0, 698895, 349680, 0, 0), (0, 699051, 349524, 0, 0), (0, 87, 2097064, 0, 0), (0, 524373, 1572778, 0, 0), (0, 698965, 1398186, 0, 0), (0, 1397887, 699264, 0, 0), (0, 1397887, 174976, 0, 0), (0, 1397887, 43904, 0, 0), (0, 1397887, 11136, 0, 0), (0, 436991, 87296, 0, 0), (0, 436927, 87360, 0, 0), (0, 698943, 87488, 0, 0), (0, 436911, 87376, 0, 0), (0, 698895, 87536, 0, 0), (0, 436907, 87380, 0, 0), (0, 23, 2097128, 0, 0), (0, 524309, 1572842, 0, 0), (0, 699029, 1398122, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1397887, 2944, 0, 0), (0, 1682175, 21760, 0, 0), (0, 1682111, 21824, 0, 0), (0, 698943, 21952, 0, 0), (0, 1682095, 21840, 0, 0), (0, 698895, 22000, 0, 0), (0, 1682091, 21844, 0, 0), (0, 1698559, 5376, 0, 0), (0, 1698495, 5440, 0, 0), (0, 698943, 5568, 0, 0), (0, 1698479, 5456, 0, 0), (0, 698895, 5616, 0, 0), (0, 1698475, 5460, 0, 0), (0, 524289, 1572862, 0, 0), (0, 1048577, 1048574, 0, 0), (0, 699049, 1398102, 0, 0), (0, 699105, 1398046, 0, 0), (0, 3, 2097148, 0, 0), (0, 13, 2097138, 0, 0), (0, 55, 2097096, 0, 0), (0, 119, 2097032, 0, 0), (0, 699133, 1398018, 0, 0), (0, 699069, 1398082, 0, 0), (0, 698941, 1398210, 0, 0), (0, 699053, 1398098, 0, 0), (0, 698893, 1398258, 0, 0), (0, 93, 2097058, 0, 0), (0, 698883, 1398268, 0, 0), (0, 31, 2097120, 0, 0), (0, 698883, 349692, 0, 0), (0, 698883, 87548, 0, 0), (0, 698883, 22012, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 698883, 5628, 0, 0), (0, 1397855, 699296, 0, 0), (0, 1397879, 699272, 0, 0), (0, 1397885, 699266, 0, 0), (0, 1397855, 175008, 0, 0), (0, 1397847, 175016, 0, 0), (0, 1223339, 873812, 0, 0), (0, 1835011, 262140, 0, 0), (0, 1835019, 262132, 0, 0), (0, 1835051, 262100, 0, 0), (0, 786433, 1310718, 0, 0), (0, 191, 2096960, 0, 0), (0, 255, 2096896, 0, 0), (0, 1835179, 261972, 0, 0), (0, 1397855, 43936, 0, 0), (0, 1397847, 43944, 0, 0), (0, 1092267, 1004884, 0, 0), (0, 1878699, 218452, 0, 0), (0, 2031619, 65532, 0, 0), (0, 2031627, 65524, 0, 0), (0, 2031659, 65492, 0, 0), (0, 720897, 1376254, 0, 0), (0, 2031787, 65364, 0, 0), (0, 1397855, 11168, 0, 0), (0, 1397847, 11176, 0, 0), (0, 1059499, 1037652, 0, 0), (0, 1845931, 251220, 0, 0), (0, 2042539, 54612, 0, 0), (0, 2080771, 16380, 0, 0), (0, 2080779, 16372, 0, 0), (0, 2080811, 16340, 0, 0), (0, 2080939, 16212, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 770049, 1327102, 0, 0), (0, 1698307, 1532, 0, 0), (0, 1698307, 508, 0, 0), (0, 1397845, 426, 0, 0), (0, 1397855, 2976, 0, 0), (0, 1397847, 2984, 0, 0), (0, 1051307, 1045844, 0, 0), (0, 1837739, 259412, 0, 0), (0, 2083499, 13652, 0, 0), (0, 2093227, 3924, 0, 0), (0, 2093059, 4092, 0, 0), (0, 2093067, 4084, 0, 0), (0, 2093099, 4052, 0, 0), (0, 782337, 1314814, 0, 0), (0, 5, 2097146, 0, 0), (0, 7, 2097144, 0, 0), (0, 524293, 1572858, 0, 0), (0, 698917, 1398234, 0, 0), (0, 698937, 1398214, 0, 0), (0, 699109, 1398042, 0, 0), (0, 3327, 768, 0, 0), (0, 2093823, 3328, 0, 0), (0, 783361, 1313790, 0, 0), (0, 2094251, 2900, 0, 0), (0, 2301, 2094850, 0, 0), (0, 2263, 2094848, 0, 0), (0, 2293, 2094858, 0, 0), (0, 2261, 2094890, 0, 0), (0, 2263, 1046272, 0, 0), (0, 2263, 259840, 0, 0), (0, 2263, 521984, 0, 0), (0, 2263, 63232, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2263, 14080, 0, 0), (0, 2263, 128768, 0, 0), (0, 436227, 612348, 0, 0), (0, 2263, 30464, 0, 0), (0, 1157123, 940028, 0, 0), (0, 1079299, 1016316, 0, 0), (0, 1071107, 1024508, 0, 0), (0, 784043, 1313108, 0, 0), (0, 702123, 1395028, 0, 0), (0, 2263, 5888, 0, 0), (0, 1075203, 1021948, 0, 0), (0, 2263, 1792, 0, 0), (0, 1054723, 1042428, 0, 0), (0, 1050283, 1046868, 0, 0), (0, 1399895, 936, 0, 0), (0, 1054723, 1041404, 0, 0), (0, 1438379, 658772, 0, 0), (2, 9, 1041404, 143, 144), (2, 9, 936, 142, 145), (2, 8, 1046868, 141, 146), (2, 10, 1042428, 140, 147), (2, 10, 1792, 139, 148), (2, 12, 1021948, 138, 149), (2, 12, 5888, 137, 150), (2, 8, 1395028, 136, 151), (2, 8, 1313108, 135, 152), (2, 8, 1024508, 134, 153), (2, 8, 1016316, 133, 154), (2, 14, 940028, 132, 155), (2, 14, 30464, 131, 156), (2, 16, 612348, 130, 157), (2, 16, 128768, 129, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 14080, 128, 159), (2, 15, 63232, 127, 160), (2, 18, 521984, 126, 161), (2, 17, 259840, 125, 162), (2, 19, 1046272, 124, 163), (2, 5, 2094890, 123, 164), (2, 3, 2094858, 122, 165), (2, 20, 2094848, 121, 166), (2, 1, 2094850, 120, 167), (2, 7, 2094251, 119, 168), (2, 0, 783361, 118, 169), (2, 11, 3328, 117, 170), (2, 9, 768, 116, 171), (2, 2, 699109, 115, 172), (2, 0, 698937, 114, 173), (2, 2, 698917, 113, 174), (2, 2, 524293, 112, 175), (2, 2, 7, 111, 176), (2, 2, 5, 110, 177), (2, 0, 782337, 109, 178), (2, 5, 2093099, 108, 179), (2, 3, 2093067, 107, 180), (2, 1, 2093059, 106, 181), (2, 7, 2093227, 105, 182), (2, 11, 2083499, 104, 183), (2, 11, 1837739, 103, 184), (2, 11, 1051307, 102, 185), (2, 11, 2984, 101, 186), (2, 11, 2976, 100, 187), (2, 8, 426, 99, 188), (2, 8, 508, 98, 189), (2, 10, 1532, 97, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 770049, 96, 191), (2, 7, 2080939, 95, 192), (2, 5, 2080811, 94, 193), (2, 3, 2080779, 93, 194), (2, 1, 2080771, 92, 195), (2, 13, 2042539, 91, 196), (2, 13, 1845931, 90, 197), (2, 13, 1059499, 89, 198), (2, 13, 11176, 88, 199), (2, 13, 11168, 87, 200), (2, 7, 2031787, 86, 201), (2, 0, 720897, 85, 202), (2, 5, 2031659, 84, 203), (2, 3, 2031627, 83, 204), (2, 1, 2031619, 82, 205), (2, 15, 1878699, 81, 206), (2, 15, 1092267, 80, 207), (2, 15, 43944, 79, 208), (2, 15, 43936, 78, 209), (2, 7, 1835179, 77, 210), (2, 7, 255, 76, 211), (2, 7, 191, 75, 212), (2, 0, 786433, 74, 213), (2, 5, 1835051, 73, 214), (2, 3, 1835019, 72, 215), (2, 1, 1835011, 71, 216), (2, 17, 1223339, 70, 217), (2, 17, 175016, 69, 218), (2, 17, 175008, 68, 219), (2, 19, 699266, 67, 220), (2, 19, 699272, 66, 221), (2, 19, 699296, 65, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 5628, 64, 223), (2, 14, 22012, 63, 224), (2, 16, 87548, 62, 225), (2, 18, 349692, 61, 226), (2, 4, 31, 60, 227), (2, 20, 1398268, 59, 228), (2, 6, 93, 58, 229), (2, 1, 1398258, 57, 230), (2, 1, 1398098, 56, 231), (2, 1, 1398210, 55, 232), (2, 1, 1398082, 54, 233), (2, 1, 1398018, 53, 234), (2, 6, 119, 52, 235), (2, 5, 55, 51, 236), (2, 3, 13, 50, 237), (2, 1, 3, 49, 238), (2, 0, 699105, 48, 239), (2, 0, 699049, 47, 240), (2, 0, 1048577, 46, 241), (2, 0, 524289, 45, 242), (2, 12, 5460, 44, 243), (2, 12, 5616, 43, 244), (2, 12, 5456, 42, 245), (2, 12, 5568, 41, 246), (2, 12, 5440, 40, 247), (2, 12, 5376, 39, 248), (2, 14, 21844, 38, 249), (2, 14, 22000, 37, 250), (2, 14, 21840, 36, 251), (2, 14, 21952, 35, 252), (2, 14, 21824, 34, 253), (2, 14, 21760, 33, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 2944, 32, 255), (2, 4, 699029, 31, 256), (2, 4, 524309, 30, 257), (2, 4, 23, 29, 258), (2, 16, 87380, 28, 259), (2, 16, 87536, 27, 260), (2, 16, 87376, 26, 261), (2, 16, 87488, 25, 262), (2, 16, 87360, 24, 263), (2, 16, 87296, 23, 264), (2, 13, 11136, 22, 265), (2, 15, 43904, 21, 266), (2, 17, 174976, 20, 267), (2, 19, 699264, 19, 268), (2, 6, 698965, 18, 269), (2, 6, 524373, 17, 270), (2, 6, 87, 16, 271), (2, 18, 349524, 15, 272), (2, 18, 349680, 14, 273), (2, 18, 349520, 13, 274), (2, 18, 349632, 12, 275), (2, 18, 349504, 11, 276), (2, 18, 349440, 10, 277), (2, 20, 1398100, 9, 278), (2, 20, 1398256, 8, 279), (2, 20, 1398096, 7, 280), (2, 20, 1398208, 6, 281), (2, 20, 1398080, 5, 282), (2, 20, 1398016, 4, 283), (2, 3, 1398218, 3, 284), (2, 3, 1398090, 2, 285), (2, 3, 1398026, 1, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 1398058, 0, 287)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 146 288 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 146 288 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31007

theorem PEqualNP.Outside.L_lib_31007 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31007.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
