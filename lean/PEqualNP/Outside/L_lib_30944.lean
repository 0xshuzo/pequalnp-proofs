import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30944

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 12], [3, 4], [4, 5], [5, 13], [6, 7], [7, 8], [8, 14], [9, 15], [10, 16], [0, 1, 17], [1, 2], [2, 3], [5, 6], [8, 9], [9, 10], [0, 10, 17], [1, 11]]

def dom0 : List Nat := [260092, 258041, 262115, 262087, 253903, 261919, 261695, 245375, 228607, 195071, 131075, 260089, 258035, 253855, 244991, 227839, 132097, 129021]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 18, ∃ w < 18, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 18) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 18).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 12 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 18) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 18 ∧ s.testBit y = true}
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 12 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 22186, 239957, 0, 0), (0, 22186, 207189, 0, 0), (0, 21930, 240213, 0, 0), (0, 53674, 208469, 0, 0), (0, 38314, 223829, 0, 0), (0, 4202, 257941, 0, 0), (0, 4202, 249749, 0, 0), (0, 4222, 249729, 0, 0), (0, 38238, 223905, 0, 0), (0, 12318, 249825, 0, 0), (0, 46422, 215721, 0, 0), (0, 4222, 116609, 0, 0), (0, 38238, 90785, 0, 0), (0, 12318, 116705, 0, 0), (0, 46422, 82601, 0, 0), (0, 4222, 247680, 0, 0), (0, 38238, 221856, 0, 0), (0, 12318, 247776, 0, 0), (0, 46422, 213672, 0, 0), (0, 21160, 240983, 0, 0), (0, 21162, 240981, 0, 0), (0, 21163, 240980, 0, 0), (0, 152234, 109909, 0, 0), (0, 48124, 197635, 0, 0), (0, 40445, 213506, 0, 0), (0, 40317, 213634, 0, 0), (0, 48477, 213666, 0, 0), (0, 48469, 213674, 0, 0), (0, 21164, 240979, 0, 0), (0, 20652, 241491, 0, 0), (0, 20650, 241493, 0, 0), (0, 20651, 241492, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21674, 240469, 0, 0), (0, 53418, 208725, 0, 0), (0, 151722, 110421, 0, 0), (0, 4268, 257875, 0, 0), (0, 4266, 257877, 0, 0), (0, 4267, 257876, 0, 0), (0, 5290, 256853, 0, 0), (0, 38058, 224085, 0, 0), (0, 135338, 126805, 0, 0), (0, 4140, 258003, 0, 0), (0, 4138, 258005, 0, 0), (0, 4139, 258004, 0, 0), (0, 38698, 223445, 0, 0), (0, 54570, 207573, 0, 0), (0, 135210, 126933, 0, 0), (0, 4100, 258043, 0, 0), (0, 4120, 258023, 0, 0), (0, 12328, 249815, 0, 0), (0, 4218, 249733, 0, 0), (0, 38234, 223909, 0, 0), (0, 12312, 249831, 0, 0), (0, 48120, 197639, 0, 0), (0, 12314, 249829, 0, 0), (2, 2, 197639, 53, 54), (2, 13, 12312, 52, 55), (2, 2, 223909, 51, 56), (2, 2, 249733, 50, 57), (2, 5, 12328, 49, 58), (2, 4, 4120, 48, 59), (2, 2, 4100, 47, 60), (2, 5, 135210, 46, 61), (2, 5, 54570, 45, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 38698, 44, 63), (2, 5, 4139, 43, 64), (2, 5, 4138, 42, 65), (2, 5, 4140, 41, 66), (2, 7, 135338, 40, 67), (2, 7, 38058, 39, 68), (2, 7, 5290, 38, 69), (2, 7, 4267, 37, 70), (2, 7, 4266, 36, 71), (2, 7, 4268, 35, 72), (2, 14, 151722, 34, 73), (2, 14, 53418, 33, 74), (2, 14, 21674, 32, 75), (2, 14, 20651, 31, 76), (2, 14, 20650, 30, 77), (2, 14, 20652, 29, 78), (2, 9, 21164, 28, 79), (2, 1, 213674, 27, 80), (2, 1, 213666, 26, 81), (2, 1, 213634, 25, 82), (2, 1, 213506, 24, 83), (2, 1, 197635, 23, 84), (2, 9, 152234, 22, 85), (2, 9, 21163, 21, 86), (2, 9, 21162, 20, 87), (2, 9, 21160, 19, 88), (2, 17, 213672, 18, 89), (2, 17, 247776, 17, 90), (2, 17, 221856, 16, 91), (2, 17, 247680, 15, 92), (2, 0, 82601, 14, 93), (2, 0, 116705, 13, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 90785, 12, 95), (2, 0, 116609, 11, 96), (2, 11, 215721, 10, 97), (2, 11, 249825, 9, 98), (2, 11, 223905, 8, 99), (2, 11, 249729, 7, 100), (2, 4, 249749, 6, 101), (2, 13, 257941, 5, 102), (2, 6, 223829, 4, 103), (2, 6, 208469, 3, 104), (2, 6, 240213, 2, 105), (2, 8, 207189, 1, 106), (2, 15, 239957, 0, 107)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 18) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 18) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 18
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 18) (hI : Inv m d)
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
    (List.range 18).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 18).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 18).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 18) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 18, (∀ w ∈ m x, w < 18 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 56 108 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 56 108 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30944

theorem PEqualNP.Outside.L_lib_30944 : let N : List (List ℕ) := [[1, 11], [2, 12], [3, 4], [4, 5], [5, 13], [6, 7], [7, 8], [8, 14], [9, 15], [10, 16], [0, 1, 17], [1, 2], [2, 3], [5, 6], [8, 9], [9, 10], [0, 10, 17], [1, 11]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30944.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
