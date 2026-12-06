import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30991

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10, 21, 22], [10, 11, 21, 22], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1], [11, 12], [11, 12]]

def dom0 : List Nat := [8388600, 8388593, 8388579, 8388551, 8388495, 8388383, 8388159, 8387711, 6292992, 6294528, 8381439, 8374271, 8359935, 8331263, 8273919, 8159231, 7929855, 7471103, 6553599, 6815742, 7340028, 6285311, 4188159]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 4 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 23) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 23 ∧ s.testBit y = true}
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 4 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1398447, 6990160, 0, 0), (0, 3494575, 4894032, 0, 0), (0, 1398443, 6990164, 0, 0), (0, 700079, 7688528, 0, 0), (0, 699055, 7689552, 0, 0), (0, 700075, 7688532, 0, 0), (0, 874159, 6465872, 0, 0), (0, 2970287, 4369744, 0, 0), (0, 874155, 6465876, 0, 0), (0, 700079, 6639952, 0, 0), (0, 699055, 6640976, 0, 0), (0, 700075, 6639956, 0, 0), (0, 1267375, 6334800, 0, 0), (0, 3363503, 4238672, 0, 0), (0, 1267371, 6334804, 0, 0), (0, 437935, 6377808, 0, 0), (0, 436911, 6378832, 0, 0), (0, 437931, 6377812, 0, 0), (0, 1889967, 6302032, 0, 0), (0, 3986095, 4205904, 0, 0), (0, 1889963, 6302036, 0, 0), (0, 1683119, 6312272, 0, 0), (0, 1682095, 6313296, 0, 0), (0, 1683115, 6312276, 0, 0), (0, 1898159, 6293840, 0, 0), (0, 2084527, 6304080, 0, 0), (0, 2043567, 6345040, 0, 0), (0, 1879727, 6508880, 0, 0), (0, 1224367, 7164240, 0, 0), (0, 3994287, 4197712, 0, 0), (0, 1898155, 6293844, 0, 0), (0, 1896111, 6295888, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1895087, 6296912, 0, 0), (0, 1896107, 6295892, 0, 0), (0, 1899183, 1360, 0, 0), (0, 1899179, 1364, 0, 0), (0, 1900207, 2097488, 0, 0), (0, 1900203, 2097492, 0, 0), (0, 1900207, 4194640, 0, 0), (0, 1900203, 4194644, 0, 0), (0, 524289, 7864318, 0, 0), (0, 1048577, 7340030, 0, 0), (0, 700073, 7688534, 0, 0), (0, 699713, 7688894, 0, 0), (0, 1396737, 6991870, 0, 0), (0, 2795521, 5593086, 0, 0), (0, 4892673, 3495934, 0, 0), (0, 3, 8388604, 0, 0), (0, 700077, 7688530, 0, 0), (0, 699053, 7689554, 0, 0), (0, 699043, 7689564, 0, 0), (0, 699043, 6640988, 0, 0), (0, 699043, 6378844, 0, 0), (0, 699043, 6313308, 0, 0), (0, 699043, 6296924, 0, 0), (0, 699043, 1372, 0, 0), (0, 699043, 2097500, 0, 0), (0, 699043, 4194652, 0, 0), (0, 11, 8388596, 0, 0), (0, 15, 8388592, 0, 0), (0, 5, 8388602, 0, 0), (0, 7, 8388600, 0, 0), (0, 524293, 7864314, 0, 0), (0, 1048581, 7340026, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 700069, 7688538, 0, 0), (0, 7688517, 700090, 0, 0), (2, 2, 700069, 64, 65), (2, 2, 1048581, 63, 66), (2, 2, 524293, 62, 67), (2, 2, 7, 61, 68), (2, 2, 5, 60, 69), (2, 3, 15, 59, 70), (2, 3, 11, 58, 71), (2, 22, 4194652, 57, 72), (2, 21, 2097500, 56, 73), (2, 10, 1372, 55, 74), (2, 12, 6296924, 54, 75), (2, 14, 6313308, 53, 76), (2, 16, 6378844, 52, 77), (2, 18, 6640988, 51, 78), (2, 20, 7689564, 50, 79), (2, 1, 7689554, 49, 80), (2, 1, 7688530, 48, 81), (2, 1, 3, 47, 82), (2, 0, 4892673, 46, 83), (2, 0, 2795521, 45, 84), (2, 0, 1396737, 44, 85), (2, 0, 699713, 43, 86), (2, 0, 700073, 42, 87), (2, 0, 1048577, 41, 88), (2, 0, 524289, 40, 89), (2, 22, 4194644, 39, 90), (2, 22, 4194640, 38, 91), (2, 21, 2097492, 37, 92), (2, 21, 2097488, 36, 93), (2, 10, 1364, 35, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1360, 34, 95), (2, 12, 6295892, 33, 96), (2, 12, 6296912, 32, 97), (2, 12, 6295888, 31, 98), (2, 11, 6293844, 30, 99), (2, 11, 4197712, 29, 100), (2, 19, 7164240, 28, 101), (2, 17, 6508880, 27, 102), (2, 15, 6345040, 26, 103), (2, 13, 6304080, 25, 104), (2, 11, 6293840, 24, 105), (2, 14, 6312276, 23, 106), (2, 14, 6313296, 22, 107), (2, 14, 6312272, 21, 108), (2, 13, 6302036, 20, 109), (2, 13, 4205904, 19, 110), (2, 13, 6302032, 18, 111), (2, 16, 6377812, 17, 112), (2, 16, 6378832, 16, 113), (2, 16, 6377808, 15, 114), (2, 15, 6334804, 14, 115), (2, 15, 4238672, 13, 116), (2, 15, 6334800, 12, 117), (2, 18, 6639956, 11, 118), (2, 18, 6640976, 10, 119), (2, 18, 6639952, 9, 120), (2, 17, 6465876, 8, 121), (2, 17, 4369744, 7, 122), (2, 17, 6465872, 6, 123), (2, 20, 7688532, 5, 124), (2, 20, 7689552, 4, 125), (2, 20, 7688528, 3, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 6990164, 2, 127), (2, 19, 4894032, 1, 128), (2, 19, 6990160, 0, 129)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 23) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 23) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 23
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 23) (hI : Inv m d)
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
    (List.range 23).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 23).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 23).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 23) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 23, (∀ w ∈ m x, w < 23 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 67 130 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 67 130 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30991

theorem PEqualNP.Outside.L_lib_30991 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10, 21, 22], [10, 11, 21, 22], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1], [11, 12], [11, 12]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30991.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
