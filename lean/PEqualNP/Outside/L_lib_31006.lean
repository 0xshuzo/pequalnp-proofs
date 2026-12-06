import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31006

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 3], [0, 3], [4, 5], [2, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [1, 20], [0, 1]]

def dom0 : List Nat := [2097138, 2097140, 2097099, 2097123, 2097039, 2096927, 2096703, 2096255, 2095359, 2093567, 2089983, 2082815, 2068479, 2039807, 1982463, 1867775, 1638399, 1179647, 262143, 524285, 1048572]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 699047, 1398104, 0, 0), (0, 699047, 349528, 0, 0), (0, 436903, 87384, 0, 0), (0, 1682087, 21848, 0, 0), (0, 1698471, 5464, 0, 0), (0, 1702567, 1368, 0, 0), (0, 1703591, 344, 0, 0), (0, 1703847, 88, 0, 0), (0, 3, 2097148, 0, 0), (0, 524290, 1572861, 0, 0), (0, 1048578, 1048573, 0, 0), (0, 699046, 1398105, 0, 0), (0, 873810, 1223341, 0, 0), (0, 1398098, 699053, 0, 0), (0, 1223335, 873816, 0, 0), (0, 786434, 1310717, 0, 0), (0, 1092263, 1004888, 0, 0), (0, 1878695, 218456, 0, 0), (0, 720898, 1376253, 0, 0), (0, 218450, 1878701, 0, 0), (0, 349522, 1747629, 0, 0), (0, 1059495, 1037656, 0, 0), (0, 1845927, 251224, 0, 0), (0, 2042535, 54616, 0, 0), (0, 770050, 1327101, 0, 0), (0, 54610, 2042541, 0, 0), (0, 13650, 2080777, 0, 0), (0, 87378, 2009773, 0, 0), (0, 611666, 1485485, 0, 0), (0, 1660242, 436909, 0, 0), (0, 1051303, 1045848, 0, 0), (0, 1837735, 259416, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2083495, 13656, 0, 0), (0, 782338, 1314813, 0, 0), (0, 13650, 2083501, 0, 0), (0, 3410, 2093065, 0, 0), (0, 21842, 2075309, 0, 0), (0, 546130, 1551021, 0, 0), (0, 1594706, 502445, 0, 0), (0, 677202, 1419949, 0, 0), (0, 939346, 1157805, 0, 0), (0, 1049255, 1047896, 0, 0), (0, 1835687, 261464, 0, 0), (0, 2093735, 3416, 0, 0), (0, 785410, 1311741, 0, 0), (0, 3410, 2093741, 0, 0), (0, 850, 2096301, 0, 0), (0, 1048743, 1048408, 0, 0), (0, 786178, 1310973, 0, 0), (0, 210, 2096941, 0, 0), (0, 1048615, 1048536, 0, 0), (0, 786370, 1310781, 0, 0), (0, 50, 2097101, 0, 0), (0, 7, 1048568, 0, 0), (2, 2, 2097101, 52, 53), (2, 1, 786370, 51, 54), (2, 5, 1048615, 50, 55), (2, 5, 2096941, 49, 56), (2, 1, 786178, 48, 57), (2, 7, 1048743, 47, 58), (2, 7, 2096301, 46, 59), (2, 9, 2093741, 45, 60), (2, 1, 785410, 44, 61), (2, 9, 2093735, 43, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 1835687, 42, 63), (2, 9, 1049255, 41, 64), (2, 14, 939346, 40, 65), (2, 14, 677202, 39, 66), (2, 14, 1594706, 38, 67), (2, 14, 546130, 37, 68), (2, 14, 21842, 36, 69), (2, 3, 2093065, 35, 70), (2, 11, 2083501, 34, 71), (2, 1, 782338, 33, 72), (2, 11, 2083495, 32, 73), (2, 11, 1837735, 31, 74), (2, 11, 1051303, 30, 75), (2, 16, 1660242, 29, 76), (2, 16, 611666, 28, 77), (2, 16, 87378, 27, 78), (2, 3, 2080777, 26, 79), (2, 13, 2042541, 25, 80), (2, 1, 770050, 24, 81), (2, 13, 2042535, 23, 82), (2, 13, 1845927, 22, 83), (2, 13, 1059495, 21, 84), (2, 18, 349522, 20, 85), (2, 15, 1878701, 19, 86), (2, 1, 720898, 18, 87), (2, 15, 1878695, 17, 88), (2, 15, 1092263, 16, 89), (2, 1, 786434, 15, 90), (2, 17, 1223335, 14, 91), (2, 19, 699053, 13, 92), (2, 17, 1223341, 12, 93), (2, 1, 699046, 11, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 1048578, 10, 95), (2, 1, 524290, 9, 96), (2, 0, 3, 8, 97), (2, 6, 88, 7, 98), (2, 8, 344, 6, 99), (2, 10, 1368, 5, 100), (2, 12, 5464, 4, 101), (2, 14, 21848, 3, 102), (2, 16, 87384, 2, 103), (2, 18, 349528, 1, 104), (2, 20, 1398104, 0, 105)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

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
private theorem cert_dom : checkD 55 106 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 55 106 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31006

theorem PEqualNP.Outside.L_lib_31006 : let N : List (List ℕ) := [[2, 3], [0, 3], [4, 5], [2, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [1, 20], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31006.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
