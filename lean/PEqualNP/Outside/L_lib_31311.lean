import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31311

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 29], [0, 33], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [2, 25], [1, 26], [2, 27], [1, 28], [1, 2], [2, 30], [0, 31], [2, 32], [0, 2], [0, 34], [1, 35], [0, 36], [1, 37], [0, 38], [0, 1]]

def dom0 : List Nat := [549755813876, 549218942969, 541165879290, 549755813861, 549755813835, 549755813789, 549755813691, 549755813501, 549755813115, 549755812349, 549755810811, 549755807741, 549755801595, 549755789309, 549755764731, 549755715581, 549755617275, 549755420669, 549755027451, 549754241021, 549752668155, 549749522429, 549743230971, 549730648061, 549705482235, 549655150589, 549554487291, 549353160701, 549487378425, 548145201147, 546534588414, 543313362939, 545460846586, 523986010110, 498216206333, 446676598782, 343597383677, 137438953470, 274877906940]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 24 ∧ q 0 = 28 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 39, ∃ w < 39, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 39) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 39).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 24 && b.testBit 28 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 39) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 39 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 39 ∧ s.testBit y = true}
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
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 24 < 39) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 28 < 39) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16777245, 549739036642, 0, 0), (0, 8111783938, 541644029949, 0, 0), (0, 16777245, 545444069346, 0, 0), (0, 3816816642, 545938997245, 0, 0), (0, 16777245, 543296585698, 0, 0), (0, 1669332994, 548086480893, 0, 0), (0, 16777245, 542222843874, 0, 0), (0, 595591170, 549160222717, 0, 0), (0, 16777245, 541685972962, 0, 0), (0, 58720258, 549697093629, 0, 0), (0, 541182656516, 8573157371, 0, 0), (0, 541182656532, 8573157355, 0, 0), (0, 541182656580, 8573157307, 0, 0), (0, 541182656772, 8573157115, 0, 0), (0, 541182657540, 8573156347, 0, 0), (0, 541182660612, 8573153275, 0, 0), (0, 541182672900, 8573140987, 0, 0), (0, 541182722052, 8573091835, 0, 0), (0, 541182918660, 8572895227, 0, 0), (0, 541183705092, 8572108795, 0, 0), (0, 541186850820, 8568963067, 0, 0), (0, 541195239428, 8560574459, 0, 0), (0, 541249765380, 8506048507, 0, 0), (0, 541719527428, 8036286459, 0, 0), (0, 543330140164, 6425673723, 0, 0), (0, 545477623812, 4278190075, 0, 0), (0, 541182656540, 8573157347, 0, 0), (0, 541182656628, 8573157259, 0, 0), (0, 541182656964, 8573156923, 0, 0), (0, 541182658308, 8573155579, 0, 0), (0, 541182663684, 8573150203, 0, 0), (0, 541182685188, 8573128699, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 541182771204, 8573042683, 0, 0), (0, 541183115268, 8572698619, 0, 0), (0, 541184491524, 8571322363, 0, 0), (0, 541189996548, 8565817339, 0, 0), (0, 541283319812, 8472494075, 0, 0), (0, 1660944387, 548086480892, 0, 0), (0, 542256398340, 7499415547, 0, 0), (0, 546551365660, 1056964579, 0, 0), (0, 544403881988, 5351931899, 0, 0), (0, 542256398356, 7499415531, 0, 0), (0, 546551365636, 3204448251, 0, 0), (0, 542256398364, 7499415523, 0, 0), (2, 30, 546551365636, 42, 43), (2, 30, 542256398356, 41, 44), (2, 29, 5351931899, 40, 45), (2, 29, 1056964579, 39, 46), (2, 30, 542256398340, 38, 47), (2, 38, 548086480892, 37, 48), (2, 38, 541283319812, 36, 49), (2, 38, 541189996548, 35, 50), (2, 38, 541184491524, 34, 51), (2, 38, 541183115268, 33, 52), (2, 38, 541182771204, 32, 53), (2, 38, 541182685188, 31, 54), (2, 38, 541182663684, 30, 55), (2, 38, 541182658308, 29, 56), (2, 38, 541182656964, 28, 57), (2, 38, 541182656628, 27, 58), (2, 38, 541182656540, 26, 59), (2, 38, 545477623812, 25, 60), (2, 38, 543330140164, 24, 61), (2, 38, 541719527428, 23, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 38, 541249765380, 22, 63), (2, 38, 541195239428, 21, 64), (2, 38, 541186850820, 20, 65), (2, 38, 541183705092, 19, 66), (2, 38, 541182918660, 18, 67), (2, 38, 541182722052, 17, 68), (2, 38, 541182672900, 16, 69), (2, 38, 541182660612, 15, 70), (2, 38, 541182657540, 14, 71), (2, 38, 541182656772, 13, 72), (2, 38, 541182656580, 12, 73), (2, 38, 541182656532, 11, 74), (2, 38, 541182656516, 10, 75), (2, 1, 58720258, 9, 76), (2, 1, 541685972962, 8, 77), (2, 29, 595591170, 7, 78), (2, 29, 542222843874, 6, 79), (2, 30, 1669332994, 5, 80), (2, 30, 543296585698, 4, 81), (2, 31, 3816816642, 3, 82), (2, 31, 545444069346, 2, 83), (2, 32, 8111783938, 1, 84), (2, 32, 549739036642, 0, 85)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 39) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 39) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 39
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
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 39) (hI : Inv m d)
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
    (List.range 39).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 39).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 39).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 39) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 39, (∀ w ∈ m x, w < 39 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 45 86 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 39, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 45 86 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31311

theorem PEqualNP.Outside.L_lib_31311 : let N : List (List ℕ) := [[1, 3], [2, 29], [0, 33], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [2, 25], [1, 26], [2, 27], [1, 28], [1, 2], [2, 30], [0, 31], [2, 32], [0, 2], [0, 34], [1, 35], [0, 36], [1, 37], [0, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 24 ∧ q 0 = 28 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31311.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
