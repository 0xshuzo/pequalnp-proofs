import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30725

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17, 20], [7, 8], [8, 9], [9, 10], [10, 11], [11, 18], [0, 12], [0, 19], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [11, 12], [0, 1], [6, 7]]

def dom0 : List Nat := [2097144, 2088953, 2080755, 2064359, 2031567, 1179712, 2096703, 2096255, 2095359, 2093567, 1831935, 2091006, 1568766, 2088947, 2080743, 2064335, 2031519, 1965887, 1828863, 1572860, 1048383]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 9 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 9 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 150197, 1946954, 0, 0), (0, 1067701, 1029450, 0, 0), (0, 150197, 1914186, 0, 0), (0, 1067701, 996682, 0, 0), (0, 150189, 1946962, 0, 0), (0, 1067693, 1029458, 0, 0), (0, 51853, 2045298, 0, 0), (0, 166573, 1930578, 0, 0), (0, 150189, 1938770, 0, 0), (0, 1067693, 1021266, 0, 0), (0, 51853, 2037106, 0, 0), (0, 166573, 1922386, 0, 0), (0, 150191, 1938768, 0, 0), (0, 1067695, 1021264, 0, 0), (0, 51855, 2037104, 0, 0), (0, 166571, 1930580, 0, 0), (0, 10883, 2086268, 0, 0), (0, 150191, 1414480, 0, 0), (0, 1067695, 496976, 0, 0), (0, 51855, 1512816, 0, 0), (0, 166571, 1406292, 0, 0), (0, 10883, 1561980, 0, 0), (0, 150191, 1410384, 0, 0), (0, 1067695, 492880, 0, 0), (0, 51855, 1508720, 0, 0), (0, 166571, 1402196, 0, 0), (0, 10883, 1557884, 0, 0), (0, 178858, 1918293, 0, 0), (0, 531072, 1566079, 0, 0), (0, 18965, 2078186, 0, 0), (0, 19093, 2078058, 0, 0), (0, 150165, 1946986, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1067669, 1029482, 0, 0), (0, 151215, 1147216, 0, 0), (0, 1068719, 229712, 0, 0), (0, 52879, 1245552, 0, 0), (0, 167595, 1139028, 0, 0), (0, 11907, 1294716, 0, 0), (0, 179882, 1655125, 0, 0), (0, 532096, 1302911, 0, 0), (0, 263808, 1833343, 0, 0), (0, 19989, 2077162, 0, 0), (0, 19973, 2077178, 0, 0), (0, 19077, 2078074, 0, 0), (0, 150181, 1946970, 0, 0), (0, 51845, 2045306, 0, 0), (0, 1067653, 1029498, 0, 0), (0, 3589, 2093562, 0, 0), (0, 2693, 2094458, 0, 0), (0, 133797, 1963354, 0, 0), (0, 166565, 1930586, 0, 0), (0, 1051269, 1045882, 0, 0), (0, 151215, 1146960, 0, 0), (0, 1068719, 229456, 0, 0), (0, 52879, 1245296, 0, 0), (0, 167595, 1138772, 0, 0), (0, 11907, 1294460, 0, 0), (0, 179882, 1654869, 0, 0), (0, 532096, 1302655, 0, 0), (0, 263808, 1833087, 0, 0), (0, 835423, 1245344, 0, 0), (0, 3585, 2093566, 0, 0), (0, 2689, 2094462, 0, 0), (0, 166585, 1930566, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 10881, 2086270, 0, 0), (0, 182953, 1914198, 0, 0), (0, 1051265, 1045886, 0, 0), (0, 1199855, 98320, 0, 0), (0, 1216235, 90132, 0, 0), (0, 11907, 114716, 0, 0), (0, 1228522, 606229, 0, 0), (0, 532096, 122911, 0, 0), (0, 263808, 653343, 0, 0), (0, 835547, 196640, 0, 0), (0, 52879, 196656, 0, 0), (0, 11907, 245820, 0, 0), (0, 532096, 254015, 0, 0), (0, 263808, 784447, 0, 0), (0, 835547, 1114144, 0, 0), (0, 2031423, 65728, 0, 0), (0, 52879, 1114160, 0, 0), (0, 11907, 1163324, 0, 0), (0, 532096, 1171519, 0, 0), (0, 263808, 1701951, 0, 0), (0, 1478447, 82128, 0, 0), (0, 1486635, 82132, 0, 0), (0, 2015018, 82133, 0, 0), (0, 2012970, 84181, 0, 0), (0, 2817, 2094334, 0, 0), (0, 2881, 2094270, 0, 0), (0, 19205, 2077946, 0, 0), (0, 19269, 2077882, 0, 0), (0, 2821, 2094330, 0, 0), (0, 2885, 2094266, 0, 0), (0, 19221, 2077930, 0, 0), (0, 835167, 1245600, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 19285, 2077866, 0, 0), (0, 640, 2096511, 0, 0), (0, 768, 2096383, 0, 0), (0, 189118, 1908033, 0, 0), (0, 832, 2096319, 0, 0), (0, 701098, 1396053, 0, 0), (0, 262784, 1834367, 0, 0), (0, 1049216, 1047935, 0, 0), (0, 1536, 2095615, 0, 0), (0, 1664, 2095487, 0, 0), (0, 190142, 1907009, 0, 0), (0, 702122, 1395029, 0, 0), (0, 178858, 1656149, 0, 0), (2, 10, 702122, 107, 108), (2, 10, 190142, 106, 109), (2, 10, 1664, 105, 110), (2, 10, 1536, 104, 111), (2, 9, 1049216, 103, 112), (2, 9, 262784, 102, 113), (2, 9, 701098, 101, 114), (2, 9, 832, 100, 115), (2, 9, 189118, 99, 116), (2, 9, 768, 98, 117), (2, 9, 640, 97, 118), (2, 4, 19285, 96, 119), (2, 8, 1245600, 95, 120), (2, 4, 19221, 94, 121), (2, 2, 2885, 93, 122), (2, 2, 2821, 92, 123), (2, 14, 19269, 91, 124), (2, 14, 19205, 90, 125), (2, 0, 2881, 89, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 2817, 88, 127), (2, 7, 84181, 87, 128), (2, 7, 82133, 86, 129), (2, 7, 82132, 85, 130), (2, 7, 82128, 84, 131), (2, 20, 1701951, 83, 132), (2, 20, 1171519, 82, 133), (2, 20, 1163324, 81, 134), (2, 20, 1114160, 80, 135), (2, 7, 65728, 79, 136), (2, 20, 1114144, 78, 137), (2, 17, 784447, 77, 138), (2, 17, 254015, 76, 139), (2, 17, 245820, 75, 140), (2, 17, 196656, 74, 141), (2, 17, 196640, 73, 142), (2, 16, 653343, 72, 143), (2, 16, 122911, 71, 144), (2, 16, 606229, 70, 145), (2, 16, 114716, 69, 146), (2, 16, 90132, 68, 147), (2, 16, 98320, 67, 148), (2, 0, 1051265, 66, 149), (2, 0, 182953, 65, 150), (2, 0, 10881, 64, 151), (2, 0, 166585, 63, 152), (2, 0, 2689, 62, 153), (2, 0, 3585, 61, 154), (2, 7, 1245344, 60, 155), (2, 6, 1833087, 59, 156), (2, 6, 1302655, 58, 157), (2, 6, 1654869, 57, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 1294460, 56, 159), (2, 6, 1138772, 55, 160), (2, 6, 1245296, 54, 161), (2, 6, 229456, 53, 162), (2, 6, 1146960, 52, 163), (2, 2, 1051269, 51, 164), (2, 2, 166565, 50, 165), (2, 2, 133797, 49, 166), (2, 2, 2693, 48, 167), (2, 2, 3589, 47, 168), (2, 14, 1067653, 46, 169), (2, 14, 51845, 45, 170), (2, 14, 150181, 44, 171), (2, 14, 19077, 43, 172), (2, 14, 19973, 42, 173), (2, 4, 19989, 41, 174), (2, 8, 1833343, 40, 175), (2, 8, 1302911, 39, 176), (2, 8, 1655125, 38, 177), (2, 8, 1294716, 37, 178), (2, 8, 1139028, 36, 179), (2, 8, 1245552, 35, 180), (2, 8, 229712, 34, 181), (2, 8, 1147216, 33, 182), (2, 4, 1067669, 32, 183), (2, 4, 150165, 31, 184), (2, 4, 19093, 30, 185), (2, 4, 18965, 29, 186), (2, 18, 1566079, 28, 187), (2, 18, 1918293, 27, 188), (2, 18, 1557884, 26, 189), (2, 18, 1402196, 25, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 1508720, 24, 191), (2, 18, 492880, 23, 192), (2, 18, 1410384, 22, 193), (2, 12, 1561980, 21, 194), (2, 12, 1406292, 20, 195), (2, 12, 1512816, 19, 196), (2, 12, 496976, 18, 197), (2, 12, 1414480, 17, 198), (2, 19, 2086268, 16, 199), (2, 19, 1930580, 15, 200), (2, 19, 2037104, 14, 201), (2, 19, 1021264, 13, 202), (2, 19, 1938768, 12, 203), (2, 1, 1922386, 11, 204), (2, 1, 2037106, 10, 205), (2, 1, 1021266, 9, 206), (2, 1, 1938770, 8, 207), (2, 13, 1930578, 7, 208), (2, 13, 2045298, 6, 209), (2, 13, 1029458, 5, 210), (2, 13, 1946962, 4, 211), (2, 3, 996682, 3, 212), (2, 3, 1914186, 2, 213), (2, 15, 1029450, 1, 214), (2, 15, 1946954, 0, 215)]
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
private theorem cert_dom : checkD 110 216 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 110 216 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30725

theorem PEqualNP.Outside.L_lib_30725 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17, 20], [7, 8], [8, 9], [9, 10], [10, 11], [11, 18], [0, 12], [0, 19], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [11, 12], [0, 1], [6, 7]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30725.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
