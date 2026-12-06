import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31029

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 17], [0, 24], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [0, 1]]

def dom0 : List Nat := [67108852, 66977785, 50331642, 67108837, 67108811, 67108765, 67108667, 67108477, 67108091, 67107325, 67105787, 67102717, 67096571, 67084285, 67059707, 67010557, 67043321, 66715643, 66322430, 65535995, 63963134, 60817403, 54525950, 58720250, 16777214, 33554428]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 26, ∃ w < 26, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 26) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 26).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 26) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 26 ∧ s.testBit y = true}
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 393219, 66715644, 0, 0), (0, 393219, 33161212, 0, 0), (0, 393219, 16383996, 0, 0), (0, 7, 131064, 0, 0), (0, 7, 65528, 0, 0), (0, 7, 32760, 0, 0), (0, 7, 16376, 0, 0), (0, 7, 8184, 0, 0), (0, 7, 4088, 0, 0), (0, 7, 2040, 0, 0), (0, 7, 1016, 0, 0), (0, 7, 504, 0, 0), (0, 7, 248, 0, 0), (0, 7, 120, 0, 0), (0, 7, 56, 0, 0), (0, 5, 67108858, 0, 0), (0, 67108849, 14, 0, 0), (0, 262145, 66846718, 0, 0), (0, 1048577, 66060286, 0, 0), (0, 4194305, 62914558, 0, 0), (0, 8388609, 58720254, 0, 0), (0, 16777217, 50331646, 0, 0), (0, 33554433, 33554430, 0, 0), (0, 8388593, 58720270, 0, 0), (0, 7, 67108856, 0, 0), (0, 16777201, 50331662, 0, 0), (0, 7, 58720248, 0, 0), (0, 7, 54525944, 0, 0), (0, 7, 52428792, 0, 0), (0, 7, 51380216, 0, 0), (0, 7, 50855928, 0, 0), (0, 21, 67108842, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 117, 67108746, 0, 0), (0, 453, 67108410, 0, 0), (0, 1797, 67107066, 0, 0), (0, 7173, 67101690, 0, 0), (0, 28677, 67080186, 0, 0), (0, 50446341, 16662522, 0, 0), (0, 8257537, 58851326, 0, 0), (2, 0, 50446341, 37, 38), (2, 0, 28677, 36, 39), (2, 0, 7173, 35, 40), (2, 0, 1797, 34, 41), (2, 0, 453, 33, 42), (2, 0, 117, 32, 43), (2, 0, 21, 31, 44), (2, 18, 50855928, 30, 45), (2, 19, 51380216, 29, 46), (2, 20, 52428792, 28, 47), (2, 21, 54525944, 27, 48), (2, 22, 58720248, 26, 49), (2, 16, 16777201, 25, 50), (2, 23, 67108856, 24, 51), (2, 16, 8388593, 23, 52), (2, 0, 33554433, 22, 53), (2, 0, 16777217, 21, 54), (2, 0, 8388609, 20, 55), (2, 0, 4194305, 19, 56), (2, 0, 1048577, 18, 57), (2, 0, 262145, 17, 58), (2, 2, 14, 16, 59), (2, 0, 5, 15, 60), (2, 5, 56, 14, 61), (2, 6, 120, 13, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 248, 12, 63), (2, 8, 504, 11, 64), (2, 9, 1016, 10, 65), (2, 10, 2040, 9, 66), (2, 11, 4088, 8, 67), (2, 12, 8184, 7, 68), (2, 13, 16376, 6, 69), (2, 14, 32760, 5, 70), (2, 15, 65528, 4, 71), (2, 16, 131064, 3, 72), (2, 2, 16383996, 2, 73), (2, 24, 33161212, 1, 74), (2, 25, 66715644, 0, 75)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 26) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 26) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 26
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 26) (hI : Inv m d)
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
    (List.range 26).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 26).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 26).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 26) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 26, (∀ w ∈ m x, w < 26 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 40 76 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 40 76 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31029

theorem PEqualNP.Outside.L_lib_31029 : let N : List (List ℕ) := [[1, 3], [2, 17], [0, 24], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31029.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
