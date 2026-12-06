import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31000

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [14, 15], [3, 19], [20, 21], [25, 26], [28, 29], [7, 31], [32, 33], [36, 37], [38, 39], [0, 1], [1, 2, 12, 13], [1, 2, 13], [1, 2], [2, 3, 15, 16], [2, 3, 16, 17], [2, 3, 17, 18], [2, 3, 18], [2, 3], [3, 4], [4, 5, 21, 22], [4, 5, 22, 23], [4, 5, 23, 24], [4, 5, 24], [4, 5], [5, 6, 26, 27], [5, 6, 27], [5, 6], [6, 7, 29, 30], [6, 7, 30], [6, 7], [7, 8], [8, 9, 33, 34], [8, 9, 34, 35], [8, 9, 35], [8, 9], [9, 10, 37], [9, 10], [0, 10, 39], [0, 10]]

def dom0 : List Nat := [1099511621630, 1099511578621, 1099511103475, 1099508482039, 1099410964463, 1098706321375, 1097364143935, 1086626725759, 893353197311, 274877906431, 1099511626748, 12294, 8198, 1099511619577, 98316, 196620, 393228, 262156, 1099511365619, 1099511103463, 6291504, 12582960, 25165872, 16777264, 1099494850511, 201326688, 134217824, 1099377409951, 1610612928, 1073742016, 1098437885759, 1097364143743, 25769804544, 51539608320, 34359739136, 1065151888639, 137438955008, 962072672767, 549755814913, 549755812862]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 40, ∃ w < 40, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 40) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 40).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 21 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 40) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 40 ∧ s.testBit y = true}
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 21 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 70901056854, 1028610570921, 0, 0), (0, 70901073238, 1028610554537, 0, 0), (0, 139620533590, 959891094185, 0, 0), (0, 820034651486, 279476976289, 0, 0), (0, 70901581146, 1028610046629, 0, 0), (0, 70901597530, 1028610030245, 0, 0), (0, 139621057882, 959890569893, 0, 0), (0, 820034139482, 279477488293, 0, 0), (0, 70901581146, 1028609522341, 0, 0), (0, 70901581142, 1028610046633, 0, 0), (0, 70900526417, 1028611101358, 0, 0), (0, 70901042517, 1028610585258, 0, 0), (0, 70900528465, 1028611099310, 0, 0), (0, 139620003153, 959891624622, 0, 0), (0, 70934080849, 1028577546926, 0, 0), (0, 70901597530, 1028609505957, 0, 0), (0, 139621057882, 959890045605, 0, 0), (0, 820034663770, 279476964005, 0, 0), (0, 70900526417, 203977380526, 0, 0), (0, 70901042517, 203976864426, 0, 0), (0, 70900528465, 203977378478, 0, 0), (0, 139620003153, 135257903790, 0, 0), (0, 70934080849, 203943826094, 0, 0), (0, 70901581142, 1028610032297, 0, 0), (0, 70901056854, 1028610556585, 0, 0), (0, 70901597526, 1028610015913, 0, 0), (0, 139621057878, 959890555561, 0, 0), (0, 70935135574, 1028576477865, 0, 0), (0, 212634447825, 2113916974, 0, 0), (0, 212634963925, 2113400874, 0, 0), (0, 212634449873, 2113914926, 0, 0), (0, 347926432725, 689308169258, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 899829203920, 139552881711, 0, 0), (0, 624951296976, 414430788655, 0, 0), (0, 416645909461, 620588692522, 0, 0), (0, 279206955733, 820304672042, 0, 0), (0, 208340543319, 66537357480, 0, 0), (0, 208340019031, 66537881768, 0, 0), (0, 208340559703, 66537341096, 0, 0), (0, 208339480401, 66538426542, 0, 0), (0, 208339996501, 66537910442, 0, 0), (0, 208339482449, 66538424494, 0, 0), (0, 620656329552, 478855298223, 0, 0), (0, 345778948949, 753732678826, 0, 0), (0, 689375806288, 410135821487, 0, 0), (0, 66605547728, 1032906080047, 0, 0), (0, 283501923029, 816009704746, 0, 0), (0, 212668002257, 2080362542, 0, 0), (0, 1375731760, 1098135896015, 0, 0), (0, 279777381045, 819734246730, 0, 0), (2, 24, 1098135896015, 48, 49), (2, 30, 2080362542, 47, 50), (2, 30, 816009704746, 46, 51), (2, 30, 1032906080047, 45, 52), (2, 35, 410135821487, 44, 53), (2, 35, 753732678826, 43, 54), (2, 35, 478855298223, 42, 55), (2, 35, 66538424494, 41, 56), (2, 35, 66537910442, 40, 57), (2, 35, 66538426542, 39, 58), (2, 35, 66537341096, 38, 59), (2, 35, 66537881768, 37, 60), (2, 35, 66537357480, 36, 61), (2, 30, 820304672042, 35, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 30, 620588692522, 34, 63), (2, 30, 414430788655, 33, 64), (2, 30, 139552881711, 32, 65), (2, 30, 689308169258, 31, 66), (2, 30, 2113914926, 30, 67), (2, 30, 2113400874, 29, 68), (2, 30, 2113916974, 28, 69), (2, 0, 1028576477865, 27, 70), (2, 0, 959890555561, 26, 71), (2, 0, 1028610015913, 25, 72), (2, 0, 1028610556585, 24, 73), (2, 0, 1028610032297, 23, 74), (2, 9, 203943826094, 22, 75), (2, 9, 135257903790, 21, 76), (2, 9, 203977378478, 20, 77), (2, 9, 203976864426, 19, 78), (2, 9, 203977380526, 18, 79), (2, 2, 279476964005, 17, 80), (2, 2, 959890045605, 16, 81), (2, 2, 1028609505957, 15, 82), (2, 39, 1028577546926, 14, 83), (2, 39, 959891624622, 13, 84), (2, 39, 1028611099310, 12, 85), (2, 39, 1028610585258, 11, 86), (2, 39, 1028611101358, 10, 87), (2, 13, 1028610046633, 9, 88), (2, 2, 1028609522341, 8, 89), (2, 19, 279477488293, 7, 90), (2, 19, 959890569893, 6, 91), (2, 19, 1028610030245, 5, 92), (2, 19, 1028610046629, 4, 93), (2, 13, 279476976289, 3, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 959891094185, 2, 95), (2, 13, 1028610554537, 1, 96), (2, 13, 1028610570921, 0, 97)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 40) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 40) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 40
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 40) (hI : Inv m d)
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
    (List.range 40).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 40).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 40).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 40) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 40, (∀ w ∈ m x, w < 40 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 51 98 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 51 98 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31000

theorem PEqualNP.Outside.L_lib_31000 : let N : List (List ℕ) := [[11, 12], [14, 15], [3, 19], [20, 21], [25, 26], [28, 29], [7, 31], [32, 33], [36, 37], [38, 39], [0, 1], [1, 2, 12, 13], [1, 2, 13], [1, 2], [2, 3, 15, 16], [2, 3, 16, 17], [2, 3, 17, 18], [2, 3, 18], [2, 3], [3, 4], [4, 5, 21, 22], [4, 5, 22, 23], [4, 5, 23, 24], [4, 5, 24], [4, 5], [5, 6, 26, 27], [5, 6, 27], [5, 6], [6, 7, 29, 30], [6, 7, 30], [6, 7], [7, 8], [8, 9, 33, 34], [8, 9, 34, 35], [8, 9, 35], [8, 9], [9, 10, 37], [9, 10], [0, 10, 39], [0, 10]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31000.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
