import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31212

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 16], [0, 20], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 2], [2, 17], [0, 18], [2, 19], [0, 2], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [0, 1]]

def dom0 : List Nat := [1073741812, 1073676281, 1072693242, 1073741797, 1073741771, 1073741725, 1073741627, 1073741437, 1073741051, 1073740285, 1073738747, 1073735677, 1073729531, 1073717245, 1073692667, 1073709049, 1073545211, 1073348606, 1072955387, 1073217530, 1070596094, 1067450365, 1061158910, 1048575997, 1023410174, 973078525, 872415230, 671088637, 268435454, 536870908]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 23 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 30, ∃ w < 30, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 30) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 30).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 15 && b.testBit 23 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 30) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 30 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 30 ∧ s.testBit y = true}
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 15 < 30) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 23 < 30) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3178502, 1070563321, 0, 0), (0, 3178502, 1070546937, 0, 0), (0, 3178502, 1070538745, 0, 0), (0, 3178502, 1070534649, 0, 0), (0, 3178502, 1070532601, 0, 0), (0, 3178502, 1070531577, 0, 0), (0, 3178502, 1070531065, 0, 0), (0, 3178502, 1070530809, 0, 0), (0, 3178502, 1070530681, 0, 0), (0, 3178502, 1070530617, 0, 0), (0, 3178502, 1070530585, 0, 0), (0, 3178502, 1070530569, 0, 0), (0, 3178502, 1070530561, 0, 0), (0, 32775, 1072693248, 0, 0), (0, 229379, 1073512444, 0, 0), (0, 32775, 535822336, 0, 0), (0, 229379, 536641532, 0, 0), (0, 32775, 267386880, 0, 0), (0, 229379, 268206076, 0, 0), (0, 32775, 133169152, 0, 0), (0, 229379, 133988348, 0, 0), (0, 1015810, 1072726013, 0, 0), (0, 32773, 1073709050, 0, 0), (0, 1015818, 1072726005, 0, 0), (0, 32781, 1073709042, 0, 0), (0, 1015842, 1072725981, 0, 0), (0, 1015938, 1072725885, 0, 0), (0, 1016322, 1072725501, 0, 0), (0, 1017858, 1072723965, 0, 0), (0, 1024002, 1072717821, 0, 0), (0, 1040386, 1072701437, 0, 0), (0, 49165, 1073692658, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 49157, 1073692666, 0, 0), (0, 3112962, 1070628861, 0, 0), (0, 34570242, 1039171581, 0, 0), (0, 135233538, 938508285, 0, 0), (0, 403668994, 670072829, 0, 0), (0, 537886722, 535855101, 0, 0), (0, 1016034, 1072725789, 0, 0), (0, 1016706, 1072725117, 0, 0), (0, 1019394, 1072722429, 0, 0), (0, 4192258, 1069549565, 0, 0), (0, 1041203202, 32538621, 0, 0), (0, 32797, 1073709026, 0, 0), (0, 1015858, 1072725965, 0, 0), (0, 1015858, 1072725957, 0, 0), (0, 1015826, 1072725997, 0, 0), (0, 1015954, 1072725869, 0, 0), (0, 1016338, 1072725485, 0, 0), (0, 1017874, 1072723949, 0, 0), (0, 1024018, 1072717805, 0, 0), (0, 1040402, 1072701421, 0, 0), (0, 3112978, 1070628845, 0, 0), (0, 1016722, 1072725101, 0, 0), (0, 1019410, 1072722413, 0, 0), (0, 4192274, 1069549549, 0, 0), (0, 1016018, 1072725805, 0, 0), (0, 32813, 1073709010, 0, 0), (0, 1015890, 1072725933, 0, 0), (0, 1016402, 1072725421, 0, 0), (0, 1017938, 1072723885, 0, 0), (0, 1024082, 1072717741, 0, 0), (0, 1040466, 1072701357, 0, 0), (0, 3113042, 1070628781, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1019474, 1072722349, 0, 0), (0, 4192338, 1069549485, 0, 0), (0, 1016658, 1072725165, 0, 0), (0, 32941, 1073708882, 0, 0), (0, 1016146, 1072725677, 0, 0), (0, 1018194, 1072723629, 0, 0), (0, 1024338, 1072717485, 0, 0), (0, 1040722, 1072701101, 0, 0), (0, 3113298, 1070628525, 0, 0), (0, 4192594, 1069549229, 0, 0), (0, 1019218, 1072722605, 0, 0), (0, 33453, 1073708370, 0, 0), (0, 1017170, 1072724653, 0, 0), (0, 1025362, 1072716461, 0, 0), (0, 1041746, 1072700077, 0, 0), (0, 3114322, 1070627501, 0, 0), (0, 4162898, 1069578925, 0, 0), (0, 7400109, 1066341714, 0, 0), (0, 4183378, 1069550253, 0, 0), (0, 1029458, 1072712365, 0, 0), (0, 35501, 1073706322, 0, 0), (0, 1021266, 1072720557, 0, 0), (0, 3118418, 1070623405, 0, 0), (0, 4166994, 1069574829, 0, 0), (0, 1037650, 1072704173, 0, 0), (0, 43693, 1073698130, 0, 0), (2, 13, 1072704173, 88, 89), (2, 12, 4166994, 87, 90), (2, 12, 3118418, 86, 91), (2, 12, 1021266, 85, 92), (2, 11, 35501, 84, 93), (2, 11, 1072712365, 83, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 1069550253, 82, 95), (2, 12, 1066341714, 81, 96), (2, 10, 4162898, 80, 97), (2, 10, 3114322, 79, 98), (2, 10, 1041746, 78, 99), (2, 10, 1025362, 77, 100), (2, 10, 1017170, 76, 101), (2, 9, 33453, 75, 102), (2, 9, 1072722605, 74, 103), (2, 8, 4192594, 73, 104), (2, 8, 3113298, 72, 105), (2, 8, 1040722, 71, 106), (2, 8, 1024338, 70, 107), (2, 8, 1018194, 69, 108), (2, 8, 1016146, 68, 109), (2, 7, 32941, 67, 110), (2, 7, 1072725165, 66, 111), (2, 6, 4192338, 65, 112), (2, 6, 1019474, 64, 113), (2, 6, 3113042, 63, 114), (2, 6, 1040466, 62, 115), (2, 6, 1024082, 61, 116), (2, 6, 1017938, 60, 117), (2, 6, 1016402, 59, 118), (2, 6, 1015890, 58, 119), (2, 5, 32813, 57, 120), (2, 5, 1072725805, 56, 121), (2, 4, 4192274, 55, 122), (2, 4, 1019410, 54, 123), (2, 4, 1016722, 53, 124), (2, 4, 3112978, 52, 125), (2, 4, 1040402, 51, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 1024018, 50, 127), (2, 4, 1017874, 49, 128), (2, 4, 1016338, 48, 129), (2, 4, 1015954, 47, 130), (2, 4, 1015826, 46, 131), (2, 0, 1072725957, 45, 132), (2, 3, 1072725965, 44, 133), (2, 19, 1073709026, 43, 134), (2, 19, 1041203202, 42, 135), (2, 19, 4192258, 41, 136), (2, 19, 1019394, 40, 137), (2, 19, 1016706, 39, 138), (2, 19, 1016034, 38, 139), (2, 19, 537886722, 37, 140), (2, 19, 403668994, 36, 141), (2, 19, 135233538, 35, 142), (2, 19, 34570242, 34, 143), (2, 19, 3112962, 33, 144), (2, 0, 49157, 32, 145), (2, 3, 49165, 31, 146), (2, 19, 1040386, 30, 147), (2, 19, 1024002, 29, 148), (2, 19, 1017858, 28, 149), (2, 19, 1016322, 27, 150), (2, 19, 1015938, 26, 151), (2, 19, 1015842, 25, 152), (2, 3, 32781, 24, 153), (2, 19, 1015818, 23, 154), (2, 0, 32773, 22, 155), (2, 19, 1015810, 21, 156), (2, 26, 133988348, 20, 157), (2, 26, 133169152, 19, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 27, 268206076, 18, 159), (2, 27, 267386880, 17, 160), (2, 28, 536641532, 16, 161), (2, 28, 535822336, 15, 162), (2, 29, 1073512444, 14, 163), (2, 29, 1072693248, 13, 164), (2, 0, 1070530561, 12, 165), (2, 3, 1070530569, 11, 166), (2, 4, 1070530585, 10, 167), (2, 5, 1070530617, 9, 168), (2, 6, 1070530681, 8, 169), (2, 7, 1070530809, 7, 170), (2, 8, 1070531065, 6, 171), (2, 9, 1070531577, 5, 172), (2, 10, 1070532601, 4, 173), (2, 11, 1070534649, 3, 174), (2, 12, 1070538745, 2, 175), (2, 13, 1070546937, 1, 176), (2, 14, 1070563321, 0, 177)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 30) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 30) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 30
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 30) (hI : Inv m d)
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
    (List.range 30).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 30).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 30).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 30) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 30, (∀ w ∈ m x, w < 30 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 91 178 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 30, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 91 178 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31212

theorem PEqualNP.Outside.L_lib_31212 : let N : List (List ℕ) := [[1, 3], [2, 16], [0, 20], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 2], [2, 17], [0, 18], [2, 19], [0, 2], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [0, 1]]
∀ M : List (List ℕ), M.length = 30 →
  (∀ v : ℕ, v < 30 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 30 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31212.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
