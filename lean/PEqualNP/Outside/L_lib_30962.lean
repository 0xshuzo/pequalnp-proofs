import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30962

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [21, 22], [24, 25, 29], [27, 28], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [9, 10, 22, 23], [9, 10, 23], [9, 10], [0, 10, 25, 26, 29], [0, 10, 26], [0, 10], [0, 1, 28], [0, 1], [0, 10, 26]]

def dom0 : List Nat := [1073739772, 1073737721, 1073717243, 1073709031, 1073545199, 1073479583, 1072168895, 1073740927, 1067450111, 587202560, 671087615, 1073739769, 1073737715, 16408, 1073725415, 1073709007, 131168, 1073610655, 1073479487, 1048960, 1072692863, 12584448, 8390144, 1065351679, 637535233, 67109889, 1006631934, 268435459, 805306364, 67109889]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 30, ∃ w < 30, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 30) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 30).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 8 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 30) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 30 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 30 ∧ s.testBit y = true}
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 8 < 30) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 30) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 136877418, 936864405, 0, 0), (0, 137401706, 936340117, 0, 0), (0, 271095146, 802646677, 0, 0), (0, 138974570, 934767253, 0, 0), (0, 136877418, 936667797, 0, 0), (0, 137401706, 936143509, 0, 0), (0, 271095146, 802450069, 0, 0), (0, 138974570, 934570645, 0, 0), (0, 136877434, 936667781, 0, 0), (0, 137401722, 936143493, 0, 0), (0, 136910170, 936831653, 0, 0), (0, 136549658, 937192165, 0, 0), (0, 136484122, 937257701, 0, 0), (0, 271095162, 802450053, 0, 0), (0, 138974586, 934570629, 0, 0), (0, 136877434, 936643205, 0, 0), (0, 137401722, 936118917, 0, 0), (0, 136910170, 936807077, 0, 0), (0, 136549658, 937167589, 0, 0), (0, 136484122, 937233125, 0, 0), (0, 271095162, 802425477, 0, 0), (0, 138974586, 934546053, 0, 0), (0, 136877438, 936643201, 0, 0), (0, 137401726, 936118913, 0, 0), (0, 136910174, 936807073, 0, 0), (0, 136549662, 937167585, 0, 0), (0, 136484126, 937233121, 0, 0), (0, 136914262, 936827561, 0, 0), (0, 136344838, 937396985, 0, 0), (0, 136336646, 937405177, 0, 0), (0, 271095166, 802425473, 0, 0), (0, 138974590, 934546049, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 790630145, 270528766, 0, 0), (0, 924847873, 136311038, 0, 0), (0, 589900629, 483841194, 0, 0), (0, 19475285, 1054266538, 0, 0), (0, 36252501, 1037489322, 0, 0), (0, 790630145, 270528638, 0, 0), (0, 924847873, 136310910, 0, 0), (0, 790630145, 268955774, 0, 0), (0, 924847873, 134738046, 0, 0), (0, 790630145, 268955710, 0, 0), (0, 924847873, 134737982, 0, 0), (0, 589900629, 482792490, 0, 0), (0, 19475285, 1053217834, 0, 0), (0, 36252501, 1036440618, 0, 0), (0, 136877438, 936641153, 0, 0), (0, 137401726, 936116865, 0, 0), (0, 136910174, 936805025, 0, 0), (0, 136549662, 937165537, 0, 0), (0, 136484126, 937231073, 0, 0), (0, 136914262, 936825513, 0, 0), (0, 791226197, 269932714, 0, 0), (0, 136344838, 937394937, 0, 0), (0, 136336646, 937403129, 0, 0), (0, 271095166, 802423425, 0, 0), (0, 138974590, 934544001, 0, 0), (0, 791226197, 268884010, 0, 0), (0, 405312895, 668205696, 0, 0), (0, 405837183, 667681408, 0, 0), (0, 405345631, 668369568, 0, 0), (0, 404985119, 668730080, 0, 0), (0, 404919583, 668795616, 0, 0), (0, 405349719, 668390056, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 404780295, 668959480, 0, 0), (0, 404772103, 668967672, 0, 0), (0, 136914261, 936827562, 0, 0), (0, 136318209, 937423614, 0, 0), (0, 271131989, 802609834, 0, 0), (0, 656409344, 417332479, 0, 0), (0, 591997781, 481744042, 0, 0), (2, 7, 417332479, 69, 70), (2, 26, 802609834, 68, 71), (2, 26, 937423614, 67, 72), (2, 26, 936827562, 66, 73), (2, 26, 668967672, 65, 74), (2, 26, 668959480, 64, 75), (2, 26, 668390056, 63, 76), (2, 26, 668795616, 62, 77), (2, 26, 668730080, 61, 78), (2, 26, 668369568, 60, 79), (2, 26, 667681408, 59, 80), (2, 26, 668205696, 58, 81), (2, 18, 268884010, 57, 82), (2, 0, 934544001, 56, 83), (2, 0, 802423425, 55, 84), (2, 0, 937403129, 54, 85), (2, 0, 937394937, 53, 86), (2, 7, 269932714, 52, 87), (2, 0, 936825513, 51, 88), (2, 0, 937231073, 50, 89), (2, 0, 937165537, 49, 90), (2, 0, 936805025, 48, 91), (2, 0, 936116865, 47, 92), (2, 0, 936641153, 46, 93), (2, 18, 1036440618, 45, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 1053217834, 44, 95), (2, 18, 482792490, 43, 96), (2, 18, 134737982, 42, 97), (2, 18, 268955710, 41, 98), (2, 6, 134738046, 40, 99), (2, 6, 268955774, 39, 100), (2, 20, 136310910, 38, 101), (2, 20, 270528638, 37, 102), (2, 7, 1037489322, 36, 103), (2, 7, 1054266538, 35, 104), (2, 7, 483841194, 34, 105), (2, 7, 136311038, 33, 106), (2, 7, 270528766, 32, 107), (2, 11, 934546049, 31, 108), (2, 11, 802425473, 30, 109), (2, 11, 937405177, 29, 110), (2, 11, 937396985, 28, 111), (2, 11, 936827561, 27, 112), (2, 11, 937233121, 26, 113), (2, 11, 937167585, 25, 114), (2, 11, 936807073, 24, 115), (2, 11, 936118913, 23, 116), (2, 11, 936643201, 22, 117), (2, 2, 934546053, 21, 118), (2, 2, 802425477, 20, 119), (2, 2, 937233125, 19, 120), (2, 2, 937167589, 18, 121), (2, 2, 936807077, 17, 122), (2, 2, 936118917, 16, 123), (2, 2, 936643205, 15, 124), (2, 14, 934570629, 14, 125), (2, 14, 802450053, 13, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 937257701, 12, 127), (2, 14, 937192165, 11, 128), (2, 14, 936831653, 10, 129), (2, 14, 936143493, 9, 130), (2, 14, 936667781, 8, 131), (2, 4, 934570645, 7, 132), (2, 4, 802450069, 6, 133), (2, 4, 936143509, 5, 134), (2, 4, 936667797, 4, 135), (2, 17, 934767253, 3, 136), (2, 17, 802646677, 2, 137), (2, 17, 936340117, 1, 138), (2, 17, 936864405, 0, 139)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 30) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 30) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 30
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 30) (hI : Inv m d)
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
    (List.range 30).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 30).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 30).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 30) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 30, (∀ w ∈ m x, w < 30 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 72 140 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 30, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 72 140 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30962

theorem PEqualNP.Outside.L_lib_30962 : let N : List (List ℕ) := [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [21, 22], [24, 25, 29], [27, 28], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [9, 10, 22, 23], [9, 10, 23], [9, 10], [0, 10, 25, 26, 29], [0, 10, 26], [0, 10], [0, 1, 28], [0, 1], [0, 10, 26]]
∀ M : List (List ℕ), M.length = 30 →
  (∀ v : ℕ, v < 30 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 30 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30962.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
