import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30855

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 8], [3, 14], [4, 16], [0, 17], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 11], [3, 12], [2, 13], [2, 3], [3, 15], [3, 4], [0, 4], [0, 18], [0, 1]]

def dom0 : List Nat := [524252, 524025, 507891, 458727, 393198, 524189, 524091, 524153, 523515, 522743, 521211, 518135, 511995, 516083, 475127, 491495, 458734, 131070, 262140]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 7 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 7 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 66443, 457844, 0, 0), (0, 442580, 81707, 0, 0), (0, 442518, 81769, 0, 0), (0, 66443, 195700, 0, 0), (0, 180436, 343851, 0, 0), (0, 66443, 64628, 0, 0), (0, 49364, 474923, 0, 0), (0, 442518, 81705, 0, 0), (0, 49303, 474888, 0, 0), (0, 66442, 457845, 0, 0), (0, 442518, 81673, 0, 0), (0, 442581, 81706, 0, 0), (0, 49383, 474904, 0, 0), (0, 53479, 470808, 0, 0), (0, 61671, 462616, 0, 0), (0, 328602, 195685, 0, 0), (0, 923, 130148, 0, 0), (0, 197530, 326757, 0, 0), (0, 159, 65280, 0, 0), (0, 253, 458498, 0, 0), (0, 442589, 16162, 0, 0), (0, 114892, 409395, 0, 0), (0, 49303, 16136, 0, 0), (0, 906, 523381, 0, 0), (0, 263050, 261237, 0, 0), (0, 394122, 130165, 0, 0), (0, 49389, 474898, 0, 0), (0, 442581, 16170, 0, 0), (0, 159, 57088, 0, 0), (0, 253, 450306, 0, 0), (0, 442589, 7970, 0, 0), (0, 114892, 401203, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 49389, 466706, 0, 0), (0, 16615, 507672, 0, 0), (0, 20711, 503576, 0, 0), (0, 28903, 495384, 0, 0), (0, 328602, 162917, 0, 0), (0, 197530, 293989, 0, 0), (0, 394138, 97381, 0, 0), (0, 159, 52992, 0, 0), (0, 253, 446210, 0, 0), (0, 442589, 3874, 0, 0), (0, 114892, 397107, 0, 0), (0, 49389, 462610, 0, 0), (0, 159, 50944, 0, 0), (0, 253, 444162, 0, 0), (0, 442589, 1826, 0, 0), (0, 114892, 395059, 0, 0), (0, 49389, 460562, 0, 0), (0, 898, 523389, 0, 0), (0, 394131, 130156, 0, 0), (0, 394163, 130124, 0, 0), (0, 33666, 490621, 0, 0), (0, 410514, 113773, 0, 0), (0, 459666, 64621, 0, 0), (0, 386, 523901, 0, 0), (0, 393619, 130668, 0, 0), (0, 393651, 130636, 0, 0), (0, 442770, 81517, 0, 0), (0, 459154, 65133, 0, 0), (0, 130, 524157, 0, 0), (0, 131, 524156, 0, 0), (0, 163, 524124, 0, 0), (0, 227, 524060, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 262274, 262013, 0, 0), (0, 393371, 130916, 0, 0), (0, 395419, 128868, 0, 0), (0, 465147, 59140, 0, 0), (0, 8419, 515868, 0, 0), (0, 442514, 81773, 0, 0), (0, 49604, 474683, 0, 0), (0, 16836, 507451, 0, 0), (0, 442836, 81451, 0, 0), (0, 180692, 343595, 0, 0), (0, 49620, 474667, 0, 0), (0, 483, 523804, 0, 0), (0, 49860, 474427, 0, 0), (0, 15298, 508989, 0, 0), (0, 15298, 115724, 0, 0), (0, 15298, 508956, 0, 0), (0, 15234, 509053, 0, 0), (0, 65709, 458578, 0, 0), (2, 13, 15234, 80, 81), (2, 18, 508956, 79, 82), (2, 16, 115724, 78, 83), (2, 5, 508989, 77, 84), (2, 9, 49860, 76, 85), (2, 8, 483, 75, 86), (2, 4, 49620, 74, 87), (2, 17, 180692, 73, 88), (2, 18, 442836, 72, 89), (2, 14, 16836, 71, 90), (2, 15, 49604, 70, 91), (2, 1, 442514, 69, 92), (2, 1, 8419, 68, 93), (2, 1, 465147, 67, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 395419, 66, 95), (2, 1, 393371, 65, 96), (2, 1, 262274, 64, 97), (2, 1, 227, 63, 98), (2, 1, 163, 62, 99), (2, 1, 131, 61, 100), (2, 1, 130, 60, 101), (2, 8, 459154, 59, 102), (2, 8, 442770, 58, 103), (2, 8, 393651, 57, 104), (2, 8, 393619, 56, 105), (2, 8, 386, 55, 106), (2, 9, 459666, 54, 107), (2, 9, 410514, 53, 108), (2, 9, 33666, 52, 109), (2, 9, 394163, 51, 110), (2, 9, 394131, 50, 111), (2, 9, 898, 49, 112), (2, 10, 460562, 48, 113), (2, 10, 395059, 47, 114), (2, 10, 1826, 46, 115), (2, 10, 444162, 45, 116), (2, 10, 50944, 44, 117), (2, 11, 462610, 43, 118), (2, 11, 397107, 42, 119), (2, 11, 3874, 41, 120), (2, 11, 446210, 40, 121), (2, 11, 52992, 39, 122), (2, 14, 97381, 38, 123), (2, 14, 293989, 37, 124), (2, 14, 162917, 36, 125), (2, 14, 28903, 35, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 20711, 34, 127), (2, 14, 16615, 33, 128), (2, 12, 466706, 32, 129), (2, 12, 401203, 31, 130), (2, 12, 7970, 30, 131), (2, 12, 450306, 29, 132), (2, 12, 57088, 28, 133), (2, 3, 16170, 27, 134), (2, 13, 474898, 26, 135), (2, 3, 394122, 25, 136), (2, 3, 263050, 24, 137), (2, 3, 906, 23, 138), (2, 3, 16136, 22, 139), (2, 13, 409395, 21, 140), (2, 13, 16162, 20, 141), (2, 13, 458498, 19, 142), (2, 13, 65280, 18, 143), (2, 15, 326757, 17, 144), (2, 15, 130148, 16, 145), (2, 15, 195685, 15, 146), (2, 15, 61671, 14, 147), (2, 15, 53479, 13, 148), (2, 15, 49383, 12, 149), (2, 16, 81706, 11, 150), (2, 0, 81673, 10, 151), (2, 16, 66442, 9, 152), (2, 16, 474888, 8, 153), (2, 5, 81705, 7, 154), (2, 4, 49364, 6, 155), (2, 4, 64628, 5, 156), (2, 17, 180436, 4, 157), (2, 17, 195700, 3, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 81769, 2, 159), (2, 18, 442580, 1, 160), (2, 18, 457844, 0, 161)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 83 162 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 83 162 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30855

theorem PEqualNP.Outside.L_lib_30855 : let N : List (List ℕ) := [[1, 5], [2, 8], [3, 14], [4, 16], [0, 17], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 11], [3, 12], [2, 13], [2, 3], [3, 15], [3, 4], [0, 4], [0, 18], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30855.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
