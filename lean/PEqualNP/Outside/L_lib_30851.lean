import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30851

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 6], [5, 12], [3, 4], [1, 4], [1, 9], [11, 12], [2, 7], [3, 8], [2, 3], [1, 10], [1, 5], [0, 12], [0, 13], [0, 2]]

def dom0 : List Nat := [16314, 12253, 16355, 16357, 15853, 10207, 16187, 15991, 16115, 14845, 15325, 10238, 4094, 8186]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 14, ∃ w < 14, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 14) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 14).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 12 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 14) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 14 ∧ s.testBit y = true}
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
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2283, 14100, 0, 0), (0, 2283, 13076, 0, 0), (0, 2283, 12564, 0, 0), (0, 2283, 12548, 0, 0), (0, 12286, 4097, 0, 0), (0, 10, 16373, 0, 0), (0, 18, 16365, 0, 0), (0, 514, 15869, 0, 0), (0, 1026, 15357, 0, 0), (0, 203, 16180, 0, 0), (0, 394, 15989, 0, 0), (0, 2251, 14132, 0, 0), (0, 8214, 8169, 0, 0), (0, 8206, 8177, 0, 0), (0, 4083, 12300, 0, 0), (0, 14, 16369, 0, 0), (0, 8206, 7921, 0, 0), (0, 3827, 12556, 0, 0), (0, 8206, 7793, 0, 0), (0, 3699, 12684, 0, 0), (0, 8206, 7729, 0, 0), (0, 8587, 7796, 0, 0), (0, 8395, 7988, 0, 0), (0, 8643, 7740, 0, 0), (0, 3635, 12748, 0, 0), (0, 3634, 12749, 0, 0), (0, 3646, 12737, 0, 0), (0, 8198, 8185, 0, 0), (0, 8710, 7673, 0, 0), (0, 9222, 7161, 0, 0), (0, 34, 16349, 0, 0), (0, 1598, 14785, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8194, 8189, 0, 0), (0, 8202, 8181, 0, 0), (0, 8218, 8165, 0, 0), (0, 8450, 7933, 0, 0), (0, 8706, 7677, 0, 0), (0, 9218, 7165, 0, 0), (0, 8650, 7733, 0, 0), (0, 10690, 5693, 0, 0), (0, 2287, 12544, 0, 0), (0, 10722, 4109, 0, 0), (0, 10722, 5661, 0, 0), (0, 3702, 12681, 0, 0), (0, 10658, 5725, 0, 0), (0, 3894, 12489, 0, 0), (0, 10410, 4421, 0, 0), (0, 10410, 4949, 0, 0), (0, 10658, 4701, 0, 0), (0, 8226, 8157, 0, 0), (0, 491, 15892, 0, 0), (0, 10274, 6109, 0, 0), (0, 2218, 12609, 0, 0), (0, 2470, 12361, 0, 0), (2, 6, 12609, 52, 53), (2, 11, 10274, 51, 54), (2, 10, 15892, 50, 55), (2, 5, 8226, 49, 56), (2, 9, 4701, 48, 57), (2, 9, 4949, 47, 58), (2, 2, 4421, 46, 59), (2, 11, 3894, 45, 60), (2, 10, 5725, 44, 61), (2, 11, 3702, 43, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 5661, 42, 63), (2, 3, 4109, 41, 64), (2, 13, 12544, 40, 65), (2, 13, 10690, 39, 66), (2, 13, 8650, 38, 67), (2, 13, 9218, 37, 68), (2, 13, 8706, 36, 69), (2, 13, 8450, 35, 70), (2, 13, 8218, 34, 71), (2, 13, 8202, 33, 72), (2, 13, 8194, 32, 73), (2, 5, 1598, 31, 74), (2, 5, 34, 30, 75), (2, 2, 9222, 29, 76), (2, 2, 8710, 28, 77), (2, 2, 8198, 27, 78), (2, 11, 3646, 26, 79), (2, 11, 3634, 25, 80), (2, 0, 3635, 24, 81), (2, 12, 7740, 23, 82), (2, 12, 7988, 22, 83), (2, 12, 7796, 21, 84), (2, 0, 7729, 20, 85), (2, 6, 3699, 19, 86), (2, 6, 7793, 18, 87), (2, 7, 3827, 17, 88), (2, 7, 7921, 16, 89), (2, 1, 14, 15, 90), (2, 8, 4083, 14, 91), (2, 8, 8177, 13, 92), (2, 3, 8169, 12, 93), (2, 1, 2251, 11, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 394, 10, 95), (2, 1, 203, 9, 96), (2, 1, 1026, 8, 97), (2, 1, 514, 7, 98), (2, 1, 18, 6, 99), (2, 1, 10, 5, 100), (2, 0, 4097, 4, 101), (2, 2, 12548, 3, 102), (2, 4, 12564, 2, 103), (2, 9, 13076, 1, 104), (2, 10, 14100, 0, 105)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 14) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 14) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 14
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
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 14) (hI : Inv m d)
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
    (List.range 14).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 14).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 14).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 14) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 14, (∀ w ∈ m x, w < 14 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 55 106 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30851

theorem PEqualNP.Outside.L_lib_30851 : let N : List (List ℕ) := [[2, 6], [5, 12], [3, 4], [1, 4], [1, 9], [11, 12], [2, 7], [3, 8], [2, 3], [1, 10], [1, 5], [0, 12], [0, 13], [0, 2]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30851.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
