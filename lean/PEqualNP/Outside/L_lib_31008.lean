import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31008

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [13, 14], [16, 17], [4, 19], [5, 6], [6, 20], [21, 22], [8, 23], [24, 25], [10, 11], [11, 12], [27, 28], [33, 34], [2, 3, 14, 15], [2, 3, 15], [2, 3], [3, 4, 17, 18], [3, 4, 18], [3, 4], [4, 5], [6, 7], [7, 8, 22], [7, 8], [8, 9], [9, 10, 25, 26], [9, 10, 26], [9, 10], [0, 12, 28, 29], [0, 12, 29, 30, 35], [0, 12, 30, 31, 35], [0, 12, 31, 32], [0, 12, 32], [0, 12], [0, 1, 34], [0, 1], [0, 12, 31, 32]]

def dom0 : List Nat := [68719476728, 68719452157, 68719280123, 68718952423, 68719476623, 68718428063, 68713185215, 68711087743, 68669144831, 68719473151, 68719469567, 68316821503, 42949668863, 49164, 32780, 68719443955, 393240, 262168, 68719214567, 68718952399, 68718427967, 4194688, 68715282047, 68711087359, 100664832, 67110400, 68652366335, 805310465, 35970355201, 37580967937, 6442455041, 4294971393, 64424505342, 17179869187, 51539607548, 6442455041]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 36, ∃ w < 36, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 36) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 36).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 20 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 36) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 36 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 36 ∧ s.testBit y = true}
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
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 36) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 20 < 36) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8608822618, 60110654117, 0, 0), (0, 8608830810, 60110645925, 0, 0), (0, 17198757210, 51520719525, 0, 0), (0, 8625599834, 60093876901, 0, 0), (0, 68573263226, 146213509, 0, 0), (0, 8608888150, 60110588585, 0, 0), (0, 8609150278, 60110326457, 0, 0), (0, 8608953686, 60110523049, 0, 0), (0, 8608896342, 60110580393, 0, 0), (0, 17198822742, 51520653993, 0, 0), (0, 8625665366, 60093811369, 0, 0), (0, 68573721982, 145754753, 0, 0), (0, 8609346922, 60110129813, 0, 0), (0, 8609355114, 60110121621, 0, 0), (0, 17199281514, 51520195221, 0, 0), (0, 8626124138, 60093352597, 0, 0), (0, 68573656426, 145820309, 0, 0), (0, 8608822618, 60110195365, 0, 0), (0, 8608830810, 60110187173, 0, 0), (0, 17198757210, 51520260773, 0, 0), (0, 8625599834, 60093418149, 0, 0), (0, 68573721978, 145754757, 0, 0), (0, 8743034177, 17295205054, 0, 0), (0, 17332968769, 8705270462, 0, 0), (0, 153161045, 68566315690, 0, 0), (0, 68707941759, 11534976, 0, 0), (0, 68693261695, 26215040, 0, 0), (0, 8743032641, 17194541246, 0, 0), (0, 17332967233, 8604606654, 0, 0), (0, 153158485, 68566318250, 0, 0), (0, 68707942271, 11534464, 0, 0), (0, 25788953951, 42930277024, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 25788757335, 42930719400, 0, 0), (0, 25789019463, 42930457272, 0, 0), (0, 25788822871, 42930653864, 0, 0), (0, 25788765527, 42930711208, 0, 0), (0, 8608814401, 60110662334, 0, 0), (0, 17198748993, 51520727742, 0, 0), (0, 6327110976, 62392365759, 0, 0), (0, 287378773, 68432097962, 0, 0), (0, 18875200, 68700601535, 0, 0), (0, 35652416, 68683824319, 0, 0), (0, 18875200, 68692212927, 0, 0), (0, 35652416, 68675435711, 0, 0), (0, 68716330879, 3145856, 0, 0), (0, 25805731167, 42913499808, 0, 0), (0, 60252222847, 8467253888, 0, 0), (0, 23069632, 68688018495, 0, 0), (0, 39846848, 68671241279, 0, 0), (0, 136383189, 68583093546, 0, 0), (0, 12583104, 68706893631, 0, 0), (2, 20, 68583093546, 49, 50), (2, 20, 68671241279, 48, 51), (2, 20, 68688018495, 47, 52), (2, 32, 8467253888, 46, 53), (2, 32, 42913499808, 45, 54), (2, 7, 3145856, 44, 55), (2, 7, 68675435711, 43, 56), (2, 7, 68692212927, 42, 57), (2, 23, 68683824319, 41, 58), (2, 23, 68700601535, 40, 59), (2, 9, 68432097962, 39, 60), (2, 9, 62392365759, 38, 61), (2, 32, 51520727742, 37, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 32, 60110662334, 36, 63), (2, 32, 42930711208, 35, 64), (2, 32, 42930653864, 34, 65), (2, 32, 42930457272, 33, 66), (2, 32, 42930719400, 32, 67), (2, 32, 42930277024, 31, 68), (2, 23, 11534464, 30, 69), (2, 23, 68566318250, 29, 70), (2, 23, 8604606654, 28, 71), (2, 23, 17194541246, 27, 72), (2, 9, 26215040, 26, 73), (2, 9, 11534976, 25, 74), (2, 9, 68566315690, 24, 75), (2, 9, 8705270462, 23, 76), (2, 9, 17295205054, 22, 77), (2, 2, 145754757, 21, 78), (2, 2, 60093418149, 20, 79), (2, 2, 51520260773, 19, 80), (2, 2, 60110187173, 18, 81), (2, 2, 60110195365, 17, 82), (2, 4, 145820309, 16, 83), (2, 4, 60093352597, 15, 84), (2, 4, 51520195221, 14, 85), (2, 4, 60110121621, 13, 86), (2, 4, 60110129813, 12, 87), (2, 0, 145754753, 11, 88), (2, 0, 60093811369, 10, 89), (2, 0, 51520653993, 9, 90), (2, 0, 60110580393, 8, 91), (2, 0, 60110523049, 7, 92), (2, 0, 60110326457, 6, 93), (2, 0, 60110588585, 5, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 146213509, 4, 95), (2, 18, 60093876901, 3, 96), (2, 18, 51520719525, 2, 97), (2, 18, 60110645925, 1, 98), (2, 18, 60110654117, 0, 99)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 36) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 36) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 36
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
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 36) (hI : Inv m d)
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
    (List.range 36).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 36).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 36).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 36) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 36, (∀ w ∈ m x, w < 36 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 52 100 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 36, (∀ w ∈ m v, w < 36 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 36, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 52 100 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31008

theorem PEqualNP.Outside.L_lib_31008 : let N : List (List ℕ) := [[1, 2], [13, 14], [16, 17], [4, 19], [5, 6], [6, 20], [21, 22], [8, 23], [24, 25], [10, 11], [11, 12], [27, 28], [33, 34], [2, 3, 14, 15], [2, 3, 15], [2, 3], [3, 4, 17, 18], [3, 4, 18], [3, 4], [4, 5], [6, 7], [7, 8, 22], [7, 8], [8, 9], [9, 10, 25, 26], [9, 10, 26], [9, 10], [0, 12, 28, 29], [0, 12, 29, 30, 35], [0, 12, 30, 31, 35], [0, 12, 31, 32], [0, 12, 32], [0, 12], [0, 1, 34], [0, 1], [0, 12, 31, 32]]
∀ M : List (List ℕ), M.length = 36 →
  (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31008.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
