import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31216

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 23], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [1, 2], [2, 24], [0, 25], [0, 2], [0, 1]]

def dom0 : List Nat := [134217716, 125829113, 67108858, 134217701, 134217675, 134217629, 134217531, 134217341, 134216955, 134216189, 134214651, 134211581, 134205435, 134193149, 134168571, 134119421, 134021115, 133824509, 133431291, 132644861, 131071995, 127926269, 130023417, 109051899, 83886078, 100663290, 67108860]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 20 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 27, ∃ w < 27, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 27) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 27).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 20 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 27) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 27 ∧ s.testBit y = true}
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
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 20 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1048605, 133169122, 0, 0), (0, 62390274, 71827453, 0, 0), (0, 1048605, 99614690, 0, 0), (0, 28835842, 105381885, 0, 0), (0, 1048605, 82837474, 0, 0), (0, 12058626, 122159101, 0, 0), (0, 1048605, 74448866, 0, 0), (0, 3670018, 130547709, 0, 0), (0, 1048581, 133169146, 0, 0), (0, 1048645, 133169082, 0, 0), (0, 1048837, 133168890, 0, 0), (0, 1049605, 133168122, 0, 0), (0, 1052677, 133165050, 0, 0), (0, 1064965, 133152762, 0, 0), (0, 1114117, 133103610, 0, 0), (0, 1310725, 132907002, 0, 0), (0, 1835013, 132382714, 0, 0), (0, 68157445, 66060282, 0, 0), (0, 1049029, 133168698, 0, 0), (0, 1050373, 133167354, 0, 0), (0, 1055749, 133161978, 0, 0), (0, 1077253, 133140474, 0, 0), (0, 1163269, 133054458, 0, 0), (0, 1507333, 132710394, 0, 0), (0, 61866042, 71827397, 0, 0), (0, 68157444, 66060283, 0, 0), (0, 68157460, 66060267, 0, 0), (0, 68157508, 66060219, 0, 0), (0, 68157700, 66060027, 0, 0), (0, 68158468, 66059259, 0, 0), (0, 68161540, 66056187, 0, 0), (0, 68173828, 66043899, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 68222980, 65994747, 0, 0), (0, 68419588, 65798139, 0, 0), (0, 68943876, 65273851, 0, 0), (0, 76546052, 57671675, 0, 0), (0, 101711876, 32505851, 0, 0), (0, 68157468, 66060259, 0, 0), (0, 68157556, 66060171, 0, 0), (0, 68157892, 66059835, 0, 0), (0, 68159236, 66058491, 0, 0), (0, 68164612, 66053115, 0, 0), (0, 68186116, 66031611, 0, 0), (0, 68272132, 65945595, 0, 0), (0, 68616196, 65601531, 0, 0), (0, 28311555, 105381884, 0, 0), (0, 1048580, 133169147, 0, 0), (0, 1048596, 133169131, 0, 0), (0, 1048644, 133169083, 0, 0), (0, 1048836, 133168891, 0, 0), (0, 1049604, 133168123, 0, 0), (0, 1052676, 133165051, 0, 0), (0, 1064964, 133152763, 0, 0), (0, 1114116, 133103611, 0, 0), (0, 1310724, 132907003, 0, 0), (0, 1835012, 132382715, 0, 0), (0, 9437188, 124780539, 0, 0), (0, 34603012, 99614715, 0, 0), (0, 1048604, 133169123, 0, 0), (0, 1048692, 133169035, 0, 0), (0, 1049028, 133168699, 0, 0), (0, 1050372, 133167355, 0, 0), (0, 1055748, 133161979, 0, 0), (0, 1077252, 133140475, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1163268, 133054459, 0, 0), (0, 1507332, 132710395, 0, 0), (0, 28311555, 38273020, 0, 0), (0, 1572864, 132644863, 0, 0), (0, 2097145, 132120582, 0, 0), (0, 27262969, 106954758, 0, 0), (0, 35651576, 98566151, 0, 0), (0, 69206009, 65011718, 0, 0), (0, 3145728, 131071999, 0, 0), (0, 3670016, 130547711, 0, 0), (0, 4194297, 130023430, 0, 0), (0, 62914545, 71303182, 0, 0), (0, 121634808, 12582919, 0, 0), (0, 70254596, 63963131, 0, 0), (0, 84934684, 49283043, 0, 0), (0, 118489092, 15728635, 0, 0), (2, 23, 49283043, 78, 79), (2, 26, 70254596, 77, 80), (2, 21, 121634808, 76, 81), (2, 21, 62914545, 75, 82), (2, 21, 4194297, 74, 83), (2, 21, 3670016, 73, 84), (2, 21, 3145728, 72, 85), (2, 20, 69206009, 71, 86), (2, 20, 35651576, 70, 87), (2, 20, 27262969, 69, 88), (2, 20, 2097145, 68, 89), (2, 20, 1572864, 67, 90), (2, 2, 38273020, 66, 91), (2, 2, 1507332, 65, 92), (2, 2, 1163268, 64, 93), (2, 2, 1077252, 63, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 1055748, 62, 95), (2, 2, 1050372, 61, 96), (2, 2, 1049028, 60, 97), (2, 2, 1048692, 59, 98), (2, 2, 1048604, 58, 99), (2, 2, 34603012, 57, 100), (2, 2, 9437188, 56, 101), (2, 2, 1835012, 55, 102), (2, 2, 1310724, 54, 103), (2, 2, 1114116, 53, 104), (2, 2, 1064964, 52, 105), (2, 2, 1052676, 51, 106), (2, 2, 1049604, 50, 107), (2, 2, 1048836, 49, 108), (2, 2, 1048644, 48, 109), (2, 2, 1048596, 47, 110), (2, 2, 1048580, 46, 111), (2, 26, 105381884, 45, 112), (2, 26, 68616196, 44, 113), (2, 26, 68272132, 43, 114), (2, 26, 68186116, 42, 115), (2, 26, 68164612, 41, 116), (2, 26, 68159236, 40, 117), (2, 26, 68157892, 39, 118), (2, 26, 68157556, 38, 119), (2, 26, 68157468, 37, 120), (2, 26, 101711876, 36, 121), (2, 26, 76546052, 35, 122), (2, 26, 68943876, 34, 123), (2, 26, 68419588, 33, 124), (2, 26, 68222980, 32, 125), (2, 26, 68173828, 31, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 26, 68161540, 30, 127), (2, 26, 68158468, 29, 128), (2, 26, 68157700, 28, 129), (2, 26, 68157508, 27, 130), (2, 26, 68157460, 26, 131), (2, 26, 68157444, 25, 132), (2, 0, 71827397, 24, 133), (2, 0, 1507333, 23, 134), (2, 0, 1163269, 22, 135), (2, 0, 1077253, 21, 136), (2, 0, 1055749, 20, 137), (2, 0, 1050373, 19, 138), (2, 0, 1049029, 18, 139), (2, 0, 68157445, 17, 140), (2, 0, 1835013, 16, 141), (2, 0, 1310725, 15, 142), (2, 0, 1114117, 14, 143), (2, 0, 1064965, 13, 144), (2, 0, 1052677, 12, 145), (2, 0, 1049605, 11, 146), (2, 0, 1048837, 10, 147), (2, 0, 1048645, 9, 148), (2, 0, 1048581, 8, 149), (2, 1, 3670018, 7, 150), (2, 1, 74448866, 6, 151), (2, 23, 12058626, 5, 152), (2, 23, 82837474, 4, 153), (2, 24, 28835842, 3, 154), (2, 24, 99614690, 2, 155), (2, 25, 62390274, 1, 156), (2, 25, 133169122, 0, 157)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 27) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 27) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 27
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
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 27) (hI : Inv m d)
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
    (List.range 27).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 27).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 27).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 27) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 27, (∀ w ∈ m x, w < 27 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 81 158 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 81 158 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31216

theorem PEqualNP.Outside.L_lib_31216 : let N : List (List ℕ) := [[1, 3], [2, 23], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [1, 2], [2, 24], [0, 25], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 20 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31216.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
