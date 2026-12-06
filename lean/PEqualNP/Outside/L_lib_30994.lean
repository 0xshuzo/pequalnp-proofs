import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30994

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]

def dom0 : List Nat := [2097144, 2097137, 2097123, 2097095, 2097039, 2096927, 2096703, 2096255, 2095359, 2093567, 2089983, 2082815, 2068479, 2039807, 1982463, 1867775, 1638399, 1179647, 262143, 524286, 1048572]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 4 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 4 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 699055, 1398096, 0, 0), (0, 699051, 1398100, 0, 0), (0, 699055, 349520, 0, 0), (0, 699051, 349524, 0, 0), (0, 436911, 87376, 0, 0), (0, 436907, 87380, 0, 0), (0, 1682095, 21840, 0, 0), (0, 1682091, 21844, 0, 0), (0, 1698479, 5456, 0, 0), (0, 1698475, 5460, 0, 0), (0, 1702575, 1360, 0, 0), (0, 1702571, 1364, 0, 0), (0, 1703599, 336, 0, 0), (0, 1703595, 340, 0, 0), (0, 524289, 1572862, 0, 0), (0, 1048577, 1048574, 0, 0), (0, 699049, 1398102, 0, 0), (0, 3, 2097148, 0, 0), (0, 699053, 1398098, 0, 0), (0, 699043, 1398108, 0, 0), (0, 699043, 349532, 0, 0), (0, 699043, 87388, 0, 0), (0, 699043, 21852, 0, 0), (0, 699043, 5468, 0, 0), (0, 699043, 1372, 0, 0), (0, 699043, 348, 0, 0), (0, 11, 2097140, 0, 0), (0, 15, 2097136, 0, 0), (0, 5, 2097146, 0, 0), (0, 7, 2097144, 0, 0), (0, 524293, 1572858, 0, 0), (0, 699045, 1398106, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1398087, 699064, 0, 0), (0, 1398085, 699066, 0, 0), (0, 1398087, 174776, 0, 0), (0, 1223339, 873812, 0, 0), (0, 786433, 1310718, 0, 0), (0, 1835011, 262140, 0, 0), (0, 1398087, 43704, 0, 0), (0, 1092267, 1004884, 0, 0), (0, 1878699, 218452, 0, 0), (0, 720897, 1376254, 0, 0), (0, 2031619, 65532, 0, 0), (0, 1398087, 10936, 0, 0), (0, 1059499, 1037652, 0, 0), (0, 1845931, 251220, 0, 0), (0, 2042539, 54612, 0, 0), (0, 770049, 1327102, 0, 0), (0, 2080771, 16380, 0, 0), (0, 1835019, 262132, 0, 0), (0, 2080779, 16372, 0, 0), (0, 1398087, 2744, 0, 0), (0, 1051307, 1045844, 0, 0), (0, 1837739, 259412, 0, 0), (0, 2083499, 13652, 0, 0), (0, 782337, 1314814, 0, 0), (0, 2093059, 4092, 0, 0), (0, 2093067, 4084, 0, 0), (0, 1398087, 696, 0, 0), (0, 1049259, 1047892, 0, 0), (0, 1835691, 261460, 0, 0), (0, 2093739, 3412, 0, 0), (0, 785409, 1311742, 0, 0), (0, 2096131, 1020, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2096139, 1012, 0, 0), (0, 1703587, 92, 0, 0), (0, 1398087, 184, 0, 0), (0, 1048747, 1048404, 0, 0), (0, 1835179, 261972, 0, 0), (0, 2096299, 852, 0, 0), (0, 2096907, 244, 0, 0), (0, 786177, 1310974, 0, 0), (0, 2096899, 252, 0, 0), (0, 1398247, 24, 0, 0), (0, 1703843, 28, 0, 0), (0, 1398085, 26, 0, 0), (0, 207, 48, 0, 0), (0, 2096943, 208, 0, 0), (0, 175, 1048400, 0, 0), (0, 175, 261968, 0, 0), (0, 175, 65360, 0, 0), (0, 175, 16208, 0, 0), (0, 175, 3920, 0, 0), (0, 175, 848, 0, 0), (0, 786241, 1310910, 0, 0), (0, 2096971, 180, 0, 0), (0, 141, 2097010, 0, 0), (0, 143, 2097008, 0, 0), (0, 143, 524144, 0, 0), (0, 143, 130928, 0, 0), (0, 436867, 611708, 0, 0), (0, 143, 32624, 0, 0), (0, 1157763, 939388, 0, 0), (0, 143, 8048, 0, 0), (0, 1075843, 1021308, 0, 0), (0, 1056643, 1040412, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1054595, 1042460, 0, 0), (0, 1056131, 1040924, 0, 0), (0, 786283, 1310868, 0, 0), (0, 700267, 1396884, 0, 0), (0, 699243, 1397908, 0, 0), (0, 143, 1904, 0, 0), (0, 1055363, 1041788, 0, 0), (0, 143, 368, 0, 0), (0, 1050243, 1046908, 0, 0), (0, 143, 112, 0, 0), (0, 1048963, 1048188, 0, 0), (0, 1048683, 1048468, 0, 0), (0, 1398215, 56, 0, 0), (0, 1048963, 1048124, 0, 0), (0, 1441579, 655572, 0, 0), (2, 5, 1048124, 109, 110), (2, 5, 56, 108, 111), (2, 4, 1048468, 107, 112), (2, 6, 1048188, 106, 113), (2, 6, 112, 105, 114), (2, 8, 1046908, 104, 115), (2, 8, 368, 103, 116), (2, 10, 1041788, 102, 117), (2, 10, 1904, 101, 118), (2, 4, 1397908, 100, 119), (2, 4, 1396884, 99, 120), (2, 4, 1310868, 98, 121), (2, 4, 1040924, 97, 122), (2, 4, 1042460, 96, 123), (2, 4, 1040412, 95, 124), (2, 12, 1021308, 94, 125), (2, 12, 8048, 93, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 939388, 92, 127), (2, 14, 32624, 91, 128), (2, 16, 611708, 90, 129), (2, 16, 130928, 89, 130), (2, 18, 524144, 88, 131), (2, 20, 2097008, 87, 132), (2, 1, 2097010, 86, 133), (2, 3, 2096971, 85, 134), (2, 0, 786241, 84, 135), (2, 9, 848, 83, 136), (2, 11, 3920, 82, 137), (2, 13, 16208, 81, 138), (2, 15, 65360, 80, 139), (2, 17, 261968, 79, 140), (2, 19, 1048400, 78, 141), (2, 7, 208, 77, 142), (2, 5, 48, 76, 143), (2, 4, 26, 75, 144), (2, 4, 28, 74, 145), (2, 4, 24, 73, 146), (2, 1, 2096899, 72, 147), (2, 0, 786177, 71, 148), (2, 3, 2096907, 70, 149), (2, 7, 2096299, 69, 150), (2, 7, 1835179, 68, 151), (2, 7, 1048747, 67, 152), (2, 7, 184, 66, 153), (2, 6, 92, 65, 154), (2, 3, 2096139, 64, 155), (2, 1, 2096131, 63, 156), (2, 0, 785409, 62, 157), (2, 9, 2093739, 61, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 1835691, 60, 159), (2, 9, 1049259, 59, 160), (2, 9, 696, 58, 161), (2, 3, 2093067, 57, 162), (2, 1, 2093059, 56, 163), (2, 0, 782337, 55, 164), (2, 11, 2083499, 54, 165), (2, 11, 1837739, 53, 166), (2, 11, 1051307, 52, 167), (2, 11, 2744, 51, 168), (2, 3, 2080779, 50, 169), (2, 3, 1835019, 49, 170), (2, 1, 2080771, 48, 171), (2, 0, 770049, 47, 172), (2, 13, 2042539, 46, 173), (2, 13, 1845931, 45, 174), (2, 13, 1059499, 44, 175), (2, 13, 10936, 43, 176), (2, 1, 2031619, 42, 177), (2, 0, 720897, 41, 178), (2, 15, 1878699, 40, 179), (2, 15, 1092267, 39, 180), (2, 15, 43704, 38, 181), (2, 1, 1835011, 37, 182), (2, 0, 786433, 36, 183), (2, 17, 1223339, 35, 184), (2, 17, 174776, 34, 185), (2, 19, 699066, 33, 186), (2, 19, 699064, 32, 187), (2, 2, 699045, 31, 188), (2, 2, 524293, 30, 189), (2, 2, 7, 29, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 5, 28, 191), (2, 3, 15, 27, 192), (2, 3, 11, 26, 193), (2, 8, 348, 25, 194), (2, 10, 1372, 24, 195), (2, 12, 5468, 23, 196), (2, 14, 21852, 22, 197), (2, 16, 87388, 21, 198), (2, 18, 349532, 20, 199), (2, 20, 1398108, 19, 200), (2, 1, 1398098, 18, 201), (2, 1, 3, 17, 202), (2, 0, 699049, 16, 203), (2, 0, 1048577, 15, 204), (2, 0, 524289, 14, 205), (2, 8, 340, 13, 206), (2, 8, 336, 12, 207), (2, 10, 1364, 11, 208), (2, 10, 1360, 10, 209), (2, 12, 5460, 9, 210), (2, 12, 5456, 8, 211), (2, 14, 21844, 7, 212), (2, 14, 21840, 6, 213), (2, 16, 87380, 5, 214), (2, 16, 87376, 4, 215), (2, 18, 349524, 3, 216), (2, 18, 349520, 2, 217), (2, 20, 1398100, 1, 218), (2, 20, 1398096, 0, 219)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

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
private theorem cert_dom : checkD 112 220 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 112 220 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30994

theorem PEqualNP.Outside.L_lib_30994 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30994.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
