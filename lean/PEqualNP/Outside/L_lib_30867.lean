import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30867

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 9], [3, 10], [4, 11], [5, 12], [6, 13], [7, 15], [8, 18], [0, 1], [2, 3], [3, 4], [4, 5], [5, 6], [6, 14], [6, 7], [7, 16], [8, 17], [7, 8], [8, 19], [0, 8]]

def dom0 : List Nat := [1048568, 1048057, 1047539, 1046503, 1044431, 1040287, 1015615, 786047, 1048316, 1048051, 1047527, 1046479, 1044383, 1023935, 1031999, 950143, 851711, 917119, 261887, 524030]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 17 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 17 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 224042, 824533, 0, 0), (0, 256810, 791765, 0, 0), (0, 232394, 816181, 0, 0), (0, 236362, 812213, 0, 0), (0, 158634, 889941, 0, 0), (0, 230346, 818229, 0, 0), (0, 234314, 814261, 0, 0), (0, 134122, 816149, 0, 0), (0, 232298, 816277, 0, 0), (0, 207658, 840917, 0, 0), (0, 240426, 808149, 0, 0), (0, 248650, 799925, 0, 0), (0, 246602, 801973, 0, 0), (0, 158634, 824405, 0, 0), (0, 199466, 849109, 0, 0), (0, 232234, 816341, 0, 0), (0, 240458, 808117, 0, 0), (0, 238410, 810165, 0, 0), (0, 158634, 791637, 0, 0), (0, 224106, 824469, 0, 0), (0, 230338, 818237, 0, 0), (0, 259058, 789517, 0, 0), (0, 235346, 813229, 0, 0), (0, 236370, 812205, 0, 0), (0, 229826, 818749, 0, 0), (0, 258546, 790029, 0, 0), (0, 234834, 813741, 0, 0), (0, 235858, 812717, 0, 0), (0, 134122, 787477, 0, 0), (0, 224106, 820373, 0, 0), (0, 232298, 812181, 0, 0), (0, 199642, 787461, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 132090, 789509, 0, 0), (0, 224122, 820357, 0, 0), (0, 232282, 816293, 0, 0), (0, 203546, 845029, 0, 0), (0, 131582, 786945, 0, 0), (0, 229758, 811649, 0, 0), (0, 224126, 819329, 0, 0), (0, 203550, 844001, 0, 0), (0, 233822, 813729, 0, 0), (0, 232286, 815265, 0, 0), (0, 198406, 850169, 0, 0), (0, 198407, 325880, 0, 0), (0, 234833, 289454, 0, 0), (0, 199642, 786437, 0, 0), (0, 224122, 819333, 0, 0), (0, 232282, 815269, 0, 0), (0, 203546, 844005, 0, 0), (0, 234330, 813221, 0, 0), (0, 234326, 814249, 0, 0), (0, 196865, 327422, 0, 0), (0, 131200, 917375, 0, 0), (0, 131264, 917311, 0, 0), (0, 147584, 900991, 0, 0), (0, 164032, 884543, 0, 0), (0, 229568, 819007, 0, 0), (0, 158378, 890197, 0, 0), (0, 163068, 885507, 0, 0), (0, 655489, 393086, 0, 0), (0, 655613, 361218, 0, 0), (0, 655613, 360706, 0, 0), (0, 656517, 392058, 0, 0), (0, 656629, 363274, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 655493, 393082, 0, 0), (0, 656629, 361226, 0, 0), (0, 660629, 387946, 0, 0), (0, 660693, 387882, 0, 0), (0, 656533, 392042, 0, 0), (0, 660693, 371498, 0, 0), (0, 660693, 363306, 0, 0), (0, 131328, 917247, 0, 0), (0, 677055, 368960, 0, 0), (0, 668863, 377152, 0, 0), (0, 681135, 366928, 0, 0), (0, 658575, 389488, 0, 0), (0, 682155, 366420, 0, 0), (0, 656003, 392572, 0, 0), (0, 229824, 818751, 0, 0), (0, 655616, 392959, 0, 0), (0, 163583, 884992, 0, 0), (0, 655488, 393087, 0, 0), (0, 131329, 917246, 0, 0), (0, 721025, 327550, 0, 0), (0, 721025, 270110, 0, 0), (0, 721025, 263942, 0, 0), (0, 721025, 294782, 0, 0), (0, 721025, 266014, 0, 0), (0, 721025, 294718, 0, 0), (0, 721025, 262918, 0, 0), (0, 721025, 265998, 0, 0), (0, 721025, 278334, 0, 0), (0, 721025, 263950, 0, 0), (0, 721025, 270142, 0, 0), (0, 131582, 916993, 0, 0), (0, 135646, 912929, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 132598, 915977, 0, 0), (0, 164222, 884353, 0, 0), (0, 680160, 368415, 0, 0), (0, 712928, 335647, 0, 0), (0, 682750, 365825, 0, 0), (0, 131581, 890370, 0, 0), (0, 785660, 262915, 0, 0), (0, 196993, 786432, 0, 0), (2, 19, 785660, 102, 103), (2, 9, 890370, 101, 104), (2, 19, 682750, 100, 105), (2, 19, 712928, 99, 106), (2, 19, 680160, 98, 107), (2, 16, 884353, 97, 108), (2, 16, 915977, 96, 109), (2, 16, 912929, 95, 110), (2, 16, 916993, 94, 111), (2, 5, 270142, 93, 112), (2, 3, 263950, 92, 113), (2, 13, 278334, 91, 114), (2, 11, 265998, 90, 115), (2, 2, 262918, 89, 116), (2, 14, 294718, 88, 117), (2, 4, 266014, 87, 118), (2, 6, 294782, 86, 119), (2, 10, 263942, 85, 120), (2, 12, 270110, 84, 121), (2, 15, 327550, 83, 122), (2, 0, 131329, 82, 123), (2, 19, 655488, 81, 124), (2, 7, 163583, 80, 125), (2, 18, 392959, 79, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 229824, 78, 127), (2, 8, 392572, 77, 128), (2, 8, 366420, 76, 129), (2, 8, 389488, 75, 130), (2, 8, 366928, 74, 131), (2, 8, 377152, 73, 132), (2, 8, 368960, 72, 133), (2, 8, 131328, 71, 134), (2, 5, 363306, 70, 135), (2, 13, 371498, 69, 136), (2, 4, 656533, 68, 137), (2, 14, 387882, 67, 138), (2, 12, 660629, 66, 139), (2, 3, 361226, 65, 140), (2, 2, 655493, 64, 141), (2, 11, 363274, 63, 142), (2, 10, 656517, 62, 143), (2, 1, 360706, 61, 144), (2, 9, 361218, 60, 145), (2, 0, 655489, 59, 146), (2, 7, 163068, 58, 147), (2, 7, 158378, 57, 148), (2, 7, 229568, 56, 149), (2, 7, 164032, 55, 150), (2, 7, 147584, 54, 151), (2, 7, 131264, 53, 152), (2, 7, 131200, 52, 153), (2, 18, 327422, 51, 154), (2, 0, 814249, 50, 155), (2, 2, 813221, 49, 156), (2, 2, 844005, 48, 157), (2, 2, 815269, 47, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 819333, 46, 159), (2, 2, 786437, 45, 160), (2, 18, 289454, 44, 161), (2, 18, 325880, 43, 162), (2, 0, 850169, 42, 163), (2, 0, 815265, 41, 164), (2, 0, 813729, 40, 165), (2, 0, 844001, 39, 166), (2, 0, 819329, 38, 167), (2, 0, 811649, 37, 168), (2, 0, 786945, 36, 169), (2, 10, 845029, 35, 170), (2, 10, 816293, 34, 171), (2, 10, 820357, 33, 172), (2, 10, 789509, 32, 173), (2, 10, 787461, 31, 174), (2, 4, 812181, 30, 175), (2, 4, 820373, 29, 176), (2, 4, 787477, 28, 177), (2, 1, 235858, 27, 178), (2, 1, 234834, 26, 179), (2, 1, 258546, 25, 180), (2, 1, 229826, 24, 181), (2, 9, 236370, 23, 182), (2, 9, 235346, 22, 183), (2, 9, 259058, 21, 184), (2, 9, 230338, 20, 185), (2, 12, 824469, 19, 186), (2, 6, 791637, 18, 187), (2, 3, 238410, 17, 188), (2, 11, 240458, 16, 189), (2, 5, 232234, 15, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 199466, 14, 191), (2, 15, 824405, 13, 192), (2, 3, 246602, 12, 193), (2, 11, 248650, 11, 194), (2, 13, 240426, 10, 195), (2, 13, 207658, 9, 196), (2, 12, 816277, 8, 197), (2, 12, 816149, 7, 198), (2, 3, 234314, 6, 199), (2, 3, 230346, 5, 200), (2, 16, 889941, 4, 201), (2, 11, 236362, 3, 202), (2, 11, 232394, 2, 203), (2, 14, 256810, 1, 204), (2, 14, 224042, 0, 205)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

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
private theorem cert_dom : checkD 105 206 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 105 206 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30867

theorem PEqualNP.Outside.L_lib_30867 : let N : List (List ℕ) := [[1, 2], [2, 9], [3, 10], [4, 11], [5, 12], [6, 13], [7, 15], [8, 18], [0, 1], [2, 3], [3, 4], [4, 5], [5, 6], [6, 14], [6, 7], [7, 16], [8, 17], [7, 8], [8, 19], [0, 8]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30867.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
