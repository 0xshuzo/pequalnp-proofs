import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30829

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [14, 15], [16, 17], [18, 19], [5, 6], [6, 22], [7, 23], [24, 25], [9, 26], [0, 10], [0, 27], [1, 2, 12, 13], [1, 2, 13], [1, 2], [2, 3, 15], [2, 3], [3, 4, 17], [3, 4], [4, 5, 19, 20], [4, 5, 20, 21], [4, 5, 21], [4, 5], [6, 7], [7, 8], [8, 9, 25], [8, 9], [9, 10], [0, 1]]

def dom0 : List Nat := [268429310, 268386301, 268238843, 267649015, 268435343, 264241055, 260046655, 218103679, 201325823, 268433918, 134216702, 12294, 8198, 268427257, 32780, 268402675, 131096, 268304359, 1572912, 3145776, 2097200, 266338255, 264240959, 260046463, 33555200, 234880255, 201325055, 134217724]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 28, ∃ w < 28, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 28) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 28).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 21 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 28) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 28 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 28 ∧ s.testBit y = true}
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
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 28) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 21 < 28) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21301933, 247133522, 0, 0), (0, 38079149, 230356306, 0, 0), (0, 21564077, 246871378, 0, 0), (0, 21367469, 247067986, 0, 0), (0, 56570541, 211864914, 0, 0), (0, 21301933, 247084370, 0, 0), (0, 38079149, 230307154, 0, 0), (0, 21564077, 246822226, 0, 0), (0, 21367469, 247018834, 0, 0), (0, 56619693, 211815762, 0, 0), (0, 21351087, 247072080, 0, 0), (0, 38128303, 230294864, 0, 0), (0, 21613231, 246809936, 0, 0), (0, 21416623, 247006544, 0, 0), (0, 21252779, 247182676, 0, 0), (0, 45059, 191188988, 0, 0), (0, 12291, 191188988, 0, 0), (0, 56162979, 212272476, 0, 0), (0, 56554155, 211881300, 0, 0), (0, 56539819, 211895636, 0, 0), (0, 76020063, 192415392, 0, 0), (0, 76544351, 191891104, 0, 0), (0, 77068639, 191366816, 0, 0), (0, 92797279, 175638176, 0, 0), (0, 109574495, 158860960, 0, 0), (0, 21351087, 112853328, 0, 0), (0, 8911199, 259524256, 0, 0), (0, 9435487, 258999968, 0, 0), (0, 9959775, 258475680, 0, 0), (0, 25688415, 242747040, 0, 0), (0, 42465631, 225969824, 0, 0), (0, 21351087, 45744464, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8910943, 259524512, 0, 0), (0, 9435231, 259000224, 0, 0), (0, 9959519, 258475936, 0, 0), (0, 54905775, 12189776, 0, 0), (0, 110869077, 157566378, 0, 0), (0, 43761237, 224674218, 0, 0), (0, 94091861, 174343594, 0, 0), (0, 522335, 267913120, 0, 0), (0, 1046623, 267388832, 0, 0), (0, 1570911, 266864544, 0, 0), (0, 54905775, 3801168, 0, 0), (0, 102480469, 157566378, 0, 0), (0, 35372629, 224674218, 0, 0), (0, 85703253, 174343594, 0, 0), (0, 522271, 267913184, 0, 0), (0, 1046559, 267388896, 0, 0), (0, 1570847, 266864608, 0, 0), (0, 155569647, 3801104, 0, 0), (0, 264621983, 3670112, 0, 0), (0, 102480405, 157566442, 0, 0), (0, 85703189, 174343658, 0, 0), (0, 35372565, 224674282, 0, 0), (0, 60537493, 207897962, 0, 0), (0, 119259029, 149176426, 0, 0), (0, 56343189, 212092266, 0, 0), (0, 134596639, 133693920, 0, 0), (0, 134596639, 16253024, 0, 0), (0, 134596639, 66585056, 0, 0), (0, 134596639, 7864416, 0, 0), (0, 134596639, 133695456, 0, 0), (0, 21351087, 112854352, 0, 0), (0, 134858783, 133433312, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21416623, 112788816, 0, 0), (0, 134694943, 133728224, 0, 0), (0, 134301719, 134121448, 0, 0), (0, 21252779, 112964948, 0, 0), (0, 211529749, 52711402, 0, 0), (2, 10, 112964948, 67, 68), (2, 10, 134121448, 66, 69), (2, 10, 133728224, 65, 70), (2, 10, 112788816, 64, 71), (2, 10, 133433312, 63, 72), (2, 10, 112854352, 62, 73), (2, 10, 133695456, 61, 74), (2, 6, 7864416, 60, 75), (2, 8, 66585056, 59, 76), (2, 23, 16253024, 58, 77), (2, 26, 133693920, 57, 78), (2, 4, 56343189, 56, 79), (2, 4, 119259029, 55, 80), (2, 4, 60537493, 54, 81), (2, 4, 35372565, 53, 82), (2, 4, 85703189, 52, 83), (2, 4, 102480405, 51, 84), (2, 6, 3670112, 50, 85), (2, 4, 3801104, 49, 86), (2, 4, 1570847, 48, 87), (2, 4, 1046559, 47, 88), (2, 4, 522271, 46, 89), (2, 6, 85703253, 45, 90), (2, 6, 35372629, 44, 91), (2, 6, 102480469, 43, 92), (2, 6, 3801168, 42, 93), (2, 6, 1570911, 41, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 1046623, 40, 95), (2, 6, 522335, 39, 96), (2, 23, 94091861, 38, 97), (2, 23, 43761237, 37, 98), (2, 23, 110869077, 36, 99), (2, 23, 12189776, 35, 100), (2, 23, 9959519, 34, 101), (2, 23, 9435231, 33, 102), (2, 23, 8910943, 32, 103), (2, 8, 45744464, 31, 104), (2, 8, 42465631, 30, 105), (2, 8, 25688415, 29, 106), (2, 8, 9959775, 28, 107), (2, 8, 9435487, 27, 108), (2, 8, 8911199, 26, 109), (2, 26, 112853328, 25, 110), (2, 26, 109574495, 24, 111), (2, 26, 92797279, 23, 112), (2, 26, 77068639, 22, 113), (2, 26, 76544351, 21, 114), (2, 26, 76020063, 20, 115), (2, 27, 211895636, 19, 116), (2, 27, 211881300, 18, 117), (2, 27, 212272476, 17, 118), (2, 1, 12291, 16, 119), (2, 15, 45059, 15, 120), (2, 27, 247182676, 14, 121), (2, 27, 247006544, 13, 122), (2, 27, 246809936, 12, 123), (2, 27, 230294864, 11, 124), (2, 27, 247072080, 10, 125), (2, 1, 211815762, 9, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 247018834, 8, 127), (2, 1, 246822226, 7, 128), (2, 1, 230307154, 6, 129), (2, 1, 247084370, 5, 130), (2, 15, 211864914, 4, 131), (2, 15, 247067986, 3, 132), (2, 15, 246871378, 2, 133), (2, 15, 230356306, 1, 134), (2, 15, 247133522, 0, 135)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 28) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 28) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 28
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
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 28) (hI : Inv m d)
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
    (List.range 28).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 28).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 28).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 28) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 28, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 28, (∀ w ∈ m x, w < 28 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 70 136 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 28, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 70 136 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30829

theorem PEqualNP.Outside.L_lib_30829 : let N : List (List ℕ) := [[11, 12], [14, 15], [16, 17], [18, 19], [5, 6], [6, 22], [7, 23], [24, 25], [9, 26], [0, 10], [0, 27], [1, 2, 12, 13], [1, 2, 13], [1, 2], [2, 3, 15], [2, 3], [3, 4, 17], [3, 4], [4, 5, 19, 20], [4, 5, 20, 21], [4, 5, 21], [4, 5], [6, 7], [7, 8], [8, 9, 25], [8, 9], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 28 →
  (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30829.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
