import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31044

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4, 30], [4, 5, 30], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17, 29], [17, 18, 29], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [0, 28], [0, 1], [18, 19], [5, 6]]

def dom0 : List Nat := [2147483640, 2147483633, 1073741848, 1073741872, 2147483535, 2147483423, 2147483199, 2147482751, 2147481855, 2147480063, 2147476479, 2147469311, 2147454975, 2147426303, 2147368959, 537067520, 537264128, 2146566143, 2145648639, 2143813631, 2140143615, 2132803583, 2118123519, 2088763391, 2030043135, 1912602623, 1677721599, 1744830462, 1879048188, 1609826303, 1073741727]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 31, ∃ w < 31, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 31) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 31).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 31) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 31 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 31 ∧ s.testBit y = true}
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
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 31) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 31) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 178956987, 1968526660, 0, 0), (0, 715696827, 1431786820, 0, 0), (0, 179000667, 1968482980, 0, 0), (0, 178956971, 1968526676, 0, 0), (0, 178956987, 1700091204, 0, 0), (0, 715696827, 1163351364, 0, 0), (0, 179000667, 1700047524, 0, 0), (0, 178956971, 1700091220, 0, 0), (0, 358001339, 1789482308, 0, 0), (0, 894741179, 1252742468, 0, 0), (0, 358045019, 1789438628, 0, 0), (0, 358001323, 1789482324, 0, 0), (0, 111848123, 1632982340, 0, 0), (0, 648587963, 1096242500, 0, 0), (0, 111891803, 1632938660, 0, 0), (0, 111848107, 1632982356, 0, 0), (0, 223783611, 1655264580, 0, 0), (0, 760523451, 1118524740, 0, 0), (0, 223827291, 1655220900, 0, 0), (0, 223783595, 1655264596, 0, 0), (0, 430615227, 1616205124, 0, 0), (0, 967355067, 1079465284, 0, 0), (0, 430658907, 1616161444, 0, 0), (0, 430615211, 1616205140, 0, 0), (0, 324446907, 1621710148, 0, 0), (0, 861186747, 1084970308, 0, 0), (0, 324490587, 1621666468, 0, 0), (0, 324446891, 1621710164, 0, 0), (0, 434809531, 1612010820, 0, 0), (0, 971549371, 1075270980, 0, 0), (0, 434853211, 1611967140, 0, 0), (0, 434809515, 1612010836, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 483830459, 1613321540, 0, 0), (0, 1020570299, 1076581700, 0, 0), (0, 483874139, 1613277860, 0, 0), (0, 483830443, 1613321556, 0, 0), (0, 435858107, 1610962244, 0, 0), (0, 535210683, 1612272964, 0, 0), (0, 529967803, 1617515844, 0, 0), (0, 508996283, 1638487364, 0, 0), (0, 425110203, 1722373444, 0, 0), (0, 89565883, 2057917764, 0, 0), (0, 972597947, 1074222404, 0, 0), (0, 435901787, 1610918564, 0, 0), (0, 435858091, 1610962260, 0, 0), (0, 485927611, 1611224388, 0, 0), (0, 1022667451, 1074484548, 0, 0), (0, 485971291, 1611180708, 0, 0), (0, 485927595, 1611224404, 0, 0), (0, 1023191739, 1073960260, 0, 0), (0, 486364507, 1073916580, 0, 0), (0, 1023191723, 1073960276, 0, 0), (0, 486451899, 1610700100, 0, 0), (0, 1072868027, 1074615620, 0, 0), (0, 533375675, 1614107972, 0, 0), (0, 522889915, 1624593732, 0, 0), (0, 480946875, 1666536772, 0, 0), (0, 313174715, 1834308932, 0, 0), (0, 486495579, 1610656420, 0, 0), (0, 486451883, 1610700116, 0, 0), (0, 1023399259, 1073752740, 0, 0), (0, 2097141067, 10932, 0, 0), (0, 1023388347, 1073763652, 0, 0), (0, 1023388331, 1073763668, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1023407451, 1073744548, 0, 0), (0, 2097149259, 2740, 0, 0), (0, 1023404731, 1073747268, 0, 0), (0, 1023404715, 1073747284, 0, 0), (0, 1023409499, 1073742500, 0, 0), (0, 2097151307, 692, 0, 0), (0, 1023408827, 1073743172, 0, 0), (0, 1023408811, 1073743188, 0, 0), (0, 1023410011, 1073741988, 0, 0), (0, 2097151819, 180, 0, 0), (0, 1023409851, 1073742148, 0, 0), (0, 1023409835, 1073742164, 0, 0), (0, 1023410139, 1073741860, 0, 0), (0, 1073741627, 1073742020, 0, 0), (0, 1073740987, 1073742660, 0, 0), (0, 1073738427, 1073745220, 0, 0), (0, 1073728187, 1073755460, 0, 0), (0, 2097151947, 52, 0, 0), (0, 1023410107, 1073741892, 0, 0), (0, 1023410091, 1073741908, 0, 0), (0, 134217729, 2013265918, 0, 0), (0, 268435457, 1879048190, 0, 0), (0, 178956985, 1968526662, 0, 0), (0, 1968526657, 178956990, 0, 0), (2, 0, 178956985, 86, 87), (2, 0, 268435457, 85, 88), (2, 0, 134217729, 84, 89), (2, 6, 1073741908, 83, 90), (2, 6, 1073741892, 82, 91), (2, 5, 52, 81, 92), (2, 13, 1073755460, 80, 93), (2, 11, 1073745220, 79, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 1073742660, 78, 95), (2, 7, 1073742020, 77, 96), (2, 5, 1073741860, 76, 97), (2, 8, 1073742164, 75, 98), (2, 8, 1073742148, 74, 99), (2, 7, 180, 73, 100), (2, 7, 1073741988, 72, 101), (2, 10, 1073743188, 71, 102), (2, 10, 1073743172, 70, 103), (2, 9, 692, 69, 104), (2, 9, 1073742500, 68, 105), (2, 12, 1073747284, 67, 106), (2, 12, 1073747268, 66, 107), (2, 11, 2740, 65, 108), (2, 11, 1073744548, 64, 109), (2, 14, 1073763668, 63, 110), (2, 14, 1073763652, 62, 111), (2, 13, 10932, 61, 112), (2, 13, 1073752740, 60, 113), (2, 29, 1610700116, 59, 114), (2, 29, 1610656420, 58, 115), (2, 27, 1834308932, 57, 116), (2, 25, 1666536772, 56, 117), (2, 23, 1624593732, 55, 118), (2, 21, 1614107972, 54, 119), (2, 19, 1074615620, 53, 120), (2, 29, 1610700100, 52, 121), (2, 17, 1073960276, 51, 122), (2, 17, 1073916580, 50, 123), (2, 17, 1073960260, 49, 124), (2, 19, 1611224404, 48, 125), (2, 19, 1611180708, 47, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 1074484548, 46, 127), (2, 19, 1611224388, 45, 128), (2, 18, 1610962260, 44, 129), (2, 18, 1610918564, 43, 130), (2, 18, 1074222404, 42, 131), (2, 28, 2057917764, 41, 132), (2, 26, 1722373444, 40, 133), (2, 24, 1638487364, 39, 134), (2, 22, 1617515844, 38, 135), (2, 20, 1612272964, 37, 136), (2, 18, 1610962244, 36, 137), (2, 21, 1613321556, 35, 138), (2, 21, 1613277860, 34, 139), (2, 21, 1076581700, 33, 140), (2, 21, 1613321540, 32, 141), (2, 20, 1612010836, 31, 142), (2, 20, 1611967140, 30, 143), (2, 20, 1075270980, 29, 144), (2, 20, 1612010820, 28, 145), (2, 23, 1621710164, 27, 146), (2, 23, 1621666468, 26, 147), (2, 23, 1084970308, 25, 148), (2, 23, 1621710148, 24, 149), (2, 22, 1616205140, 23, 150), (2, 22, 1616161444, 22, 151), (2, 22, 1079465284, 21, 152), (2, 22, 1616205124, 20, 153), (2, 25, 1655264596, 19, 154), (2, 25, 1655220900, 18, 155), (2, 25, 1118524740, 17, 156), (2, 25, 1655264580, 16, 157), (2, 24, 1632982356, 15, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 24, 1632938660, 14, 159), (2, 24, 1096242500, 13, 160), (2, 24, 1632982340, 12, 161), (2, 27, 1789482324, 11, 162), (2, 27, 1789438628, 10, 163), (2, 27, 1252742468, 9, 164), (2, 27, 1789482308, 8, 165), (2, 26, 1700091220, 7, 166), (2, 26, 1700047524, 6, 167), (2, 26, 1163351364, 5, 168), (2, 26, 1700091204, 4, 169), (2, 28, 1968526676, 3, 170), (2, 28, 1968482980, 2, 171), (2, 28, 1431786820, 1, 172), (2, 28, 1968526660, 0, 173)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 31) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 31) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 31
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
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 31) (hI : Inv m d)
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
    (List.range 31).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 31).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 31).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 31) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 31, (∀ w ∈ m x, w < 31 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 89 174 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 31, (∀ w ∈ m v, w < 31 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 31, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 89 174 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31044

theorem PEqualNP.Outside.L_lib_31044 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4, 30], [4, 5, 30], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17, 29], [17, 18, 29], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [0, 28], [0, 1], [18, 19], [5, 6]]
∀ M : List (List ℕ), M.length = 31 →
  (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31044.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
