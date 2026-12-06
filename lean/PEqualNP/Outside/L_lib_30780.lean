import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30780

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 11], [7, 8], [0, 16], [4, 12], [13, 14], [1, 6], [1, 7], [8, 15], [9, 10], [2, 10], [0, 2], [3, 4], [4, 5], [5, 6, 14], [5, 6], [8, 9], [0, 3]]

def dom0 : List Nat := [129014, 130685, 65530, 126951, 106479, 130973, 130877, 97919, 129279, 129531, 130042, 128999, 126927, 16480, 114591, 97535, 65526]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 17) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 17 ∧ s.testBit y = true}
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 19731, 111340, 0, 0), (0, 27923, 103148, 0, 0), (0, 3347, 127724, 0, 0), (0, 12243, 86060, 0, 0), (0, 20435, 77868, 0, 0), (0, 11731, 119340, 0, 0), (0, 11603, 119468, 0, 0), (0, 33474, 97597, 0, 0), (0, 41666, 89405, 0, 0), (0, 49858, 81213, 0, 0), (0, 3331, 127740, 0, 0), (0, 3363, 127708, 0, 0), (0, 3427, 127644, 0, 0), (0, 7459, 123612, 0, 0), (0, 11555, 119516, 0, 0), (0, 19747, 111324, 0, 0), (0, 28659, 69644, 0, 0), (0, 28147, 102924, 0, 0), (0, 28019, 103052, 0, 0), (0, 11571, 119500, 0, 0), (0, 19763, 111308, 0, 0), (0, 32962, 98109, 0, 0), (0, 770, 130301, 0, 0), (0, 41154, 89917, 0, 0), (0, 49346, 81725, 0, 0), (0, 28659, 65548, 0, 0), (0, 28147, 98828, 0, 0), (0, 28019, 98956, 0, 0), (0, 11571, 115404, 0, 0), (0, 19763, 107212, 0, 0), (0, 1282, 129789, 0, 0), (0, 1314, 129757, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1378, 129693, 0, 0), (0, 30074, 100997, 0, 0), (0, 70954, 60117, 0, 0), (0, 45010, 86061, 0, 0), (0, 61426, 69645, 0, 0), (0, 61426, 65549, 0, 0), (0, 36778, 65541, 0, 0), (0, 63475, 67596, 0, 0), (0, 1283, 129788, 0, 0), (0, 1315, 129756, 0, 0), (0, 3370, 127701, 0, 0), (0, 34690, 96317, 0, 0), (0, 34690, 96285, 0, 0), (0, 34690, 67589, 0, 0), (0, 34690, 71693, 0, 0), (0, 34690, 96381, 0, 0), (0, 34690, 71709, 0, 0), (0, 43219, 87852, 0, 0), (0, 35522, 95549, 0, 0), (0, 35523, 95548, 0, 0), (0, 49874, 81197, 0, 0), (0, 70570, 27733, 0, 0), (0, 103082, 27989, 0, 0), (0, 1410, 129661, 0, 0), (0, 3459, 127612, 0, 0), (0, 19859, 111212, 0, 0), (0, 70442, 60629, 0, 0), (0, 102570, 28501, 0, 0), (0, 1922, 129149, 0, 0), (0, 3971, 127100, 0, 0), (0, 20371, 110700, 0, 0), (0, 3987, 127084, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1923, 129148, 0, 0), (0, 1507, 129564, 0, 0), (0, 5507, 125564, 0, 0), (0, 9635, 121436, 0, 0), (0, 17827, 113244, 0, 0), (0, 34, 131037, 0, 0), (0, 66, 131005, 0, 0), (0, 10323, 120748, 0, 0), (0, 28794, 102277, 0, 0), (0, 70186, 60885, 0, 0), (0, 103466, 27605, 0, 0), (0, 70570, 1028, 0, 0), (0, 34178, 516, 0, 0), (0, 1451, 64084, 0, 0), (0, 5515, 60020, 0, 0), (0, 103082, 1284, 0, 0), (0, 1323, 64212, 0, 0), (0, 130, 130941, 0, 0), (0, 162, 130909, 0, 0), (0, 194, 130877, 0, 0), (0, 10451, 120620, 0, 0), (0, 28922, 102149, 0, 0), (0, 70314, 60757, 0, 0), (0, 70442, 27861, 0, 0), (2, 7, 70314, 86, 87), (2, 7, 28922, 85, 88), (2, 7, 10451, 84, 89), (2, 7, 194, 83, 90), (2, 7, 162, 82, 91), (2, 7, 130, 81, 92), (2, 2, 64212, 80, 93), (2, 2, 1284, 79, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 60020, 78, 95), (2, 2, 64084, 77, 96), (2, 2, 516, 76, 97), (2, 2, 1028, 75, 98), (2, 1, 103466, 74, 99), (2, 1, 70186, 73, 100), (2, 1, 28794, 72, 101), (2, 1, 10323, 71, 102), (2, 1, 66, 70, 103), (2, 1, 34, 69, 104), (2, 0, 17827, 68, 105), (2, 0, 9635, 67, 106), (2, 0, 5507, 66, 107), (2, 0, 1507, 65, 108), (2, 0, 1923, 64, 109), (2, 4, 3987, 63, 110), (2, 14, 20371, 62, 111), (2, 11, 3971, 61, 112), (2, 10, 1922, 60, 113), (2, 6, 28501, 59, 114), (2, 15, 60629, 58, 115), (2, 14, 19859, 57, 116), (2, 11, 3459, 56, 117), (2, 10, 1410, 55, 118), (2, 6, 27989, 54, 119), (2, 6, 27733, 53, 120), (2, 9, 49874, 52, 121), (2, 9, 35523, 51, 122), (2, 9, 35522, 50, 123), (2, 15, 43219, 49, 124), (2, 4, 71709, 48, 125), (2, 6, 96381, 47, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 71693, 46, 127), (2, 11, 67589, 45, 128), (2, 14, 96285, 44, 129), (2, 5, 96317, 43, 130), (2, 10, 3370, 42, 131), (2, 0, 1315, 41, 132), (2, 0, 1283, 40, 133), (2, 3, 67596, 39, 134), (2, 0, 65541, 38, 135), (2, 3, 65549, 37, 136), (2, 12, 69645, 36, 137), (2, 5, 86061, 35, 138), (2, 10, 70954, 34, 139), (2, 10, 30074, 33, 140), (2, 10, 1378, 32, 141), (2, 10, 1314, 31, 142), (2, 10, 1282, 30, 143), (2, 3, 107212, 29, 144), (2, 3, 115404, 28, 145), (2, 3, 98956, 27, 146), (2, 3, 98828, 26, 147), (2, 3, 65548, 25, 148), (2, 15, 49346, 24, 149), (2, 15, 41154, 23, 150), (2, 9, 770, 22, 151), (2, 15, 32962, 21, 152), (2, 12, 111308, 20, 153), (2, 12, 119500, 19, 154), (2, 12, 103052, 18, 155), (2, 12, 102924, 17, 156), (2, 12, 69644, 16, 157), (2, 11, 19747, 15, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 11555, 14, 159), (2, 11, 7459, 13, 160), (2, 11, 3427, 12, 161), (2, 11, 3363, 11, 162), (2, 11, 3331, 10, 163), (2, 9, 49858, 9, 164), (2, 9, 41666, 8, 165), (2, 9, 33474, 7, 166), (2, 5, 119468, 6, 167), (2, 5, 119340, 5, 168), (2, 5, 77868, 4, 169), (2, 5, 86060, 3, 170), (2, 4, 3347, 2, 171), (2, 14, 27923, 1, 172), (2, 14, 19731, 0, 173)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 17) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 17) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 17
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 17) (hI : Inv m d)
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
    (List.range 17).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 17).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 17).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 17) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 17, (∀ w ∈ m x, w < 17 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 89 174 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 89 174 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30780

theorem PEqualNP.Outside.L_lib_30780 : let N : List (List ℕ) := [[3, 11], [7, 8], [0, 16], [4, 12], [13, 14], [1, 6], [1, 7], [8, 15], [9, 10], [2, 10], [0, 2], [3, 4], [4, 5], [5, 6, 14], [5, 6], [8, 9], [0, 3]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30780.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
