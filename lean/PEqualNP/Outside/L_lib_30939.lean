import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30939

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 13], [2, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 16], [9, 17], [10, 11], [11, 18], [0, 12], [0, 19], [1, 2], [2, 3], [3, 4], [8, 9], [9, 10], [11, 12], [0, 1]]

def dom0 : List Nat := [1040380, 1032185, 1015795, 1048519, 1048463, 1048351, 1048127, 982655, 916735, 1044991, 783359, 1042430, 520190, 1040377, 1032179, 1015783, 982271, 915967, 780287, 524284]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 9 && b.testBit 17 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 20) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 20 ∧ s.testBit y = true}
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 9 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 17 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 43861, 1004714, 0, 0), (0, 43861, 939178, 0, 0), (0, 43733, 1004842, 0, 0), (0, 43573, 1005002, 0, 0), (0, 43533, 1005042, 0, 0), (0, 76461, 972114, 0, 0), (0, 43533, 988658, 0, 0), (0, 76461, 955730, 0, 0), (0, 43535, 988656, 0, 0), (0, 76459, 972116, 0, 0), (0, 27139, 1021436, 0, 0), (0, 84651, 963924, 0, 0), (0, 43535, 464368, 0, 0), (0, 76459, 447828, 0, 0), (0, 27139, 497148, 0, 0), (0, 84651, 439636, 0, 0), (0, 43535, 460272, 0, 0), (0, 76459, 443732, 0, 0), (0, 27139, 493052, 0, 0), (0, 84651, 435540, 0, 0), (0, 88746, 959829, 0, 0), (0, 530944, 517631, 0, 0), (0, 263680, 784895, 0, 0), (0, 44629, 1003946, 0, 0), (0, 110165, 938410, 0, 0), (0, 44565, 1004010, 0, 0), (0, 110485, 938090, 0, 0), (0, 44549, 1004026, 0, 0), (0, 110469, 938106, 0, 0), (0, 110565, 938010, 0, 0), (0, 11781, 1036794, 0, 0), (0, 77701, 970874, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 77797, 970778, 0, 0), (0, 11777, 1036798, 0, 0), (0, 77697, 970878, 0, 0), (0, 28161, 1020414, 0, 0), (0, 77817, 970758, 0, 0), (0, 110249, 938326, 0, 0), (0, 3585, 1044990, 0, 0), (0, 69505, 979070, 0, 0), (0, 69625, 978950, 0, 0), (0, 85673, 962902, 0, 0), (0, 102057, 946518, 0, 0), (0, 768, 1047807, 0, 0), (0, 66048, 982527, 0, 0), (0, 262656, 785919, 0, 0), (0, 115710, 932865, 0, 0), (0, 610986, 437589, 0, 0), (0, 90794, 957781, 0, 0), (0, 1536, 1047039, 0, 0), (0, 1792, 1046783, 0, 0), (0, 67072, 981503, 0, 0), (0, 116734, 931841, 0, 0), (0, 612010, 436565, 0, 0), (0, 88746, 697685, 0, 0), (2, 10, 612010, 53, 54), (2, 10, 116734, 52, 55), (2, 10, 67072, 51, 56), (2, 10, 1792, 50, 57), (2, 10, 1536, 49, 58), (2, 9, 90794, 48, 59), (2, 9, 610986, 47, 60), (2, 9, 115710, 46, 61), (2, 9, 262656, 45, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 66048, 44, 63), (2, 9, 768, 43, 64), (2, 0, 102057, 42, 65), (2, 0, 85673, 41, 66), (2, 0, 69625, 40, 67), (2, 0, 69505, 39, 68), (2, 0, 3585, 38, 69), (2, 13, 110249, 37, 70), (2, 13, 77817, 36, 71), (2, 13, 28161, 35, 72), (2, 13, 77697, 34, 73), (2, 13, 11777, 33, 74), (2, 2, 77797, 32, 75), (2, 2, 77701, 31, 76), (2, 2, 11781, 30, 77), (2, 15, 110565, 29, 78), (2, 15, 110469, 28, 79), (2, 15, 44549, 27, 80), (2, 4, 110485, 26, 81), (2, 4, 44565, 25, 82), (2, 6, 110165, 24, 83), (2, 6, 44629, 23, 84), (2, 17, 784895, 22, 85), (2, 18, 517631, 21, 86), (2, 18, 959829, 20, 87), (2, 18, 435540, 19, 88), (2, 18, 493052, 18, 89), (2, 18, 443732, 17, 90), (2, 18, 460272, 16, 91), (2, 12, 439636, 15, 92), (2, 12, 497148, 14, 93), (2, 12, 447828, 13, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 464368, 12, 95), (2, 19, 963924, 11, 96), (2, 19, 1021436, 10, 97), (2, 19, 972116, 9, 98), (2, 19, 988656, 8, 99), (2, 1, 955730, 7, 100), (2, 1, 988658, 6, 101), (2, 14, 972114, 5, 102), (2, 14, 1005042, 4, 103), (2, 3, 1005002, 3, 104), (2, 5, 1004842, 2, 105), (2, 7, 939178, 1, 106), (2, 16, 1004714, 0, 107)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 20) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 20) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 20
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 20) (hI : Inv m d)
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
    (List.range 20).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 20).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 20).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 20) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 20, (∀ w ∈ m x, w < 20 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 56 108 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30939

theorem PEqualNP.Outside.L_lib_30939 : let N : List (List ℕ) := [[1, 13], [2, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 16], [9, 17], [10, 11], [11, 18], [0, 12], [0, 19], [1, 2], [2, 3], [3, 4], [8, 9], [9, 10], [11, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30939.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
