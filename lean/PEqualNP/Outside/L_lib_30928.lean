import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30928

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [21, 22], [24, 25, 29], [27, 28], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [9, 10, 22, 23], [9, 10, 23], [9, 10], [0, 10, 25, 26, 29], [0, 10, 26], [0, 10], [0, 1, 28], [0, 1], [0, 10, 26]]

def dom0 : List Nat := [1073739772, 1073737721, 1073717243, 1073709031, 1073545199, 1073479583, 1072168895, 1073740927, 1067450111, 587202560, 671087615, 1073739769, 1073737715, 16408, 1073725415, 1073709007, 131168, 1073610655, 1073479487, 1048960, 1072692863, 12584448, 8390144, 1065351679, 637535233, 67109889, 1006631934, 268435459, 805306364, 67109889]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 30, ∃ w < 30, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 30) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 30).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 8 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 30) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 136914262, 936827561, 0, 0), (0, 137438550, 936303273, 0, 0), (0, 136979798, 936762025, 0, 0), (0, 271131990, 802609833, 0, 0), (0, 139011414, 934730409, 0, 0), (0, 136914262, 936825513, 0, 0), (0, 137438550, 936301225, 0, 0), (0, 136979798, 936759977, 0, 0), (0, 271131990, 802607785, 0, 0), (0, 139011414, 934728361, 0, 0), (0, 405349719, 668390056, 0, 0), (0, 405874007, 667865768, 0, 0), (0, 405415255, 668324520, 0, 0), (0, 136916305, 936825518, 0, 0), (0, 136914261, 936827562, 0, 0), (0, 271134033, 802607790, 0, 0), (0, 417021271, 656720552, 0, 0), (0, 791226199, 1495208, 0, 0), (0, 791750487, 970920, 0, 0), (0, 791291735, 1429672, 0, 0), (0, 791228241, 269930670, 0, 0), (0, 791226197, 269932714, 0, 0), (0, 925445969, 135712942, 0, 0), (0, 589900629, 483841194, 0, 0), (0, 657007440, 416734383, 0, 0), (0, 668672848, 405068975, 0, 0), (0, 653992784, 419749039, 0, 0), (0, 85984000, 987757823, 0, 0), (0, 637215568, 436526255, 0, 0), (0, 133899088, 939842735, 0, 0), (0, 803213057, 270528766, 0, 0), (0, 803211009, 270530814, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1071646471, 2095352, 0, 0), (0, 1071648519, 2093304, 0, 0), (0, 1071650567, 2091256, 0, 0), (0, 1072170759, 1571064, 0, 0), (0, 1072695047, 1046776, 0, 0), (0, 1071650563, 2091260, 0, 0), (0, 1071652611, 2089212, 0, 0), (0, 1072174851, 1566972, 0, 0), (0, 1072699139, 1042684, 0, 0), (0, 486151490, 587549373, 0, 0), (0, 486085954, 587614909, 0, 0), (0, 486225234, 587516589, 0, 0), (0, 1071646467, 2095356, 0, 0), (0, 1071648515, 2093308, 0, 0), (0, 1072170755, 1571068, 0, 0), (0, 1072695043, 1046780, 0, 0), (0, 486147394, 587549373, 0, 0), (0, 486081858, 587614909, 0, 0), (0, 486221138, 587516589, 0, 0), (0, 870319872, 203421951, 0, 0), (0, 1004537600, 69204223, 0, 0), (0, 1005061888, 68679935, 0, 0), (0, 1005586176, 68155647, 0, 0), (0, 1071646464, 2095359, 0, 0), (0, 486147392, 587580091, 0, 0), (0, 486081856, 587645627, 0, 0), (0, 486227284, 587514539, 0, 0), (0, 791226199, 446504, 0, 0), (0, 791291735, 380968, 0, 0), (0, 1071945515, 1796308, 0, 0), (0, 1071947563, 1794260, 0, 0), (0, 1072469803, 1272020, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1072994091, 747732, 0, 0), (0, 804786113, 268955710, 0, 0), (0, 791228241, 268881966, 0, 0), (0, 485930282, 587811541, 0, 0), (0, 657982400, 415759423, 0, 0), (0, 804784065, 268957758, 0, 0), (0, 1073223619, 518204, 0, 0), (0, 1073219523, 522300, 0, 0), (0, 1006110656, 67631167, 0, 0), (0, 804784071, 268957752, 0, 0), (0, 804849607, 268892216, 0, 0), (0, 804915143, 268826680, 0, 0), (0, 791226197, 268621866, 0, 0), (0, 791291733, 268556330, 0, 0), (0, 1071683371, 2058452, 0, 0), (0, 1072207659, 1534164, 0, 0), (0, 485367106, 588341949, 0, 0), (0, 485363010, 588341949, 0, 0), (0, 1072731947, 1009876, 0, 0), (0, 791228241, 268619822, 0, 0), (0, 485668138, 587811541, 0, 0), (0, 486413638, 587295417, 0, 0), (0, 486409536, 587293373, 0, 0), (0, 791357301, 268490762, 0, 0), (0, 1073266639, 475184, 0, 0), (0, 1073332175, 409648, 0, 0), (0, 486448458, 587293365, 0, 0), (2, 15, 1073332175, 89, 90), (2, 15, 1073266639, 88, 91), (2, 15, 268490762, 87, 92), (2, 28, 486409536, 86, 93), (2, 2, 486413638, 85, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 485668138, 84, 95), (2, 5, 268619822, 83, 96), (2, 5, 1072731947, 82, 97), (2, 1, 485363010, 81, 98), (2, 12, 485367106, 80, 99), (2, 5, 1072207659, 79, 100), (2, 5, 1071683371, 78, 101), (2, 5, 268556330, 77, 102), (2, 5, 268621866, 76, 103), (2, 2, 804915143, 75, 104), (2, 2, 804849607, 74, 105), (2, 2, 804784071, 73, 106), (2, 28, 1006110656, 72, 107), (2, 1, 1073219523, 71, 108), (2, 12, 1073223619, 70, 109), (2, 0, 804784065, 69, 110), (2, 26, 657982400, 68, 111), (2, 18, 485930282, 67, 112), (2, 18, 268881966, 66, 113), (2, 11, 804786113, 65, 114), (2, 18, 1072994091, 64, 115), (2, 18, 1072469803, 63, 116), (2, 18, 1071947563, 62, 117), (2, 18, 1071945515, 61, 118), (2, 18, 380968, 60, 119), (2, 18, 446504, 59, 120), (2, 28, 486227284, 58, 121), (2, 28, 486081856, 57, 122), (2, 28, 486147392, 56, 123), (2, 28, 1071646464, 55, 124), (2, 28, 1005586176, 54, 125), (2, 28, 1005061888, 53, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 28, 1004537600, 52, 127), (2, 28, 870319872, 51, 128), (2, 1, 486221138, 50, 129), (2, 1, 486081858, 49, 130), (2, 1, 486147394, 48, 131), (2, 1, 1072695043, 47, 132), (2, 1, 1072170755, 46, 133), (2, 1, 1071648515, 45, 134), (2, 1, 1071646467, 44, 135), (2, 12, 486225234, 43, 136), (2, 12, 486085954, 42, 137), (2, 12, 486151490, 41, 138), (2, 12, 1072699139, 40, 139), (2, 12, 1072174851, 39, 140), (2, 12, 1071652611, 38, 141), (2, 12, 1071650563, 37, 142), (2, 2, 1072695047, 36, 143), (2, 2, 1072170759, 35, 144), (2, 2, 1071650567, 34, 145), (2, 2, 1071648519, 33, 146), (2, 2, 1071646471, 32, 147), (2, 0, 803211009, 31, 148), (2, 11, 803213057, 30, 149), (2, 7, 939842735, 29, 150), (2, 7, 436526255, 28, 151), (2, 26, 85984000, 27, 152), (2, 7, 419749039, 26, 153), (2, 7, 405068975, 25, 154), (2, 7, 416734383, 24, 155), (2, 7, 483841194, 23, 156), (2, 7, 135712942, 22, 157), (2, 7, 269932714, 21, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 269930670, 20, 159), (2, 7, 1429672, 19, 160), (2, 7, 970920, 18, 161), (2, 7, 1495208, 17, 162), (2, 26, 656720552, 16, 163), (2, 26, 802607790, 15, 164), (2, 26, 936827562, 14, 165), (2, 26, 936825518, 13, 166), (2, 26, 668324520, 12, 167), (2, 26, 667865768, 11, 168), (2, 26, 668390056, 10, 169), (2, 0, 934728361, 9, 170), (2, 0, 802607785, 8, 171), (2, 0, 936759977, 7, 172), (2, 0, 936301225, 6, 173), (2, 0, 936825513, 5, 174), (2, 11, 934730409, 4, 175), (2, 11, 802609833, 3, 176), (2, 11, 936762025, 2, 177), (2, 11, 936303273, 1, 178), (2, 11, 936827561, 0, 179)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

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
private theorem cert_dom : checkD 92 180 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 30, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 92 180 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30928

theorem PEqualNP.Outside.L_lib_30928 : let N : List (List ℕ) := [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [21, 22], [24, 25, 29], [27, 28], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [9, 10, 22, 23], [9, 10, 23], [9, 10], [0, 10, 25, 26, 29], [0, 10, 26], [0, 10], [0, 1, 28], [0, 1], [0, 10, 26]]
∀ M : List (List ℕ), M.length = 30 →
  (∀ v : ℕ, v < 30 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 30 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30928.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
