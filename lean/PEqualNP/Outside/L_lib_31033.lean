import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31033

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [9, 20], [10, 11, 25], [11, 21], [12, 22], [0, 24], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [8, 19], [8, 9], [9, 10, 25], [11, 12], [12, 23], [0, 12], [0, 1], [11, 21]]

def dom0 : List Nat := [67108856, 67100665, 67092467, 67076071, 67043279, 66977695, 67108415, 66846335, 66059519, 33557504, 65008639, 62908415, 50327550, 67100659, 67092455, 67076047, 67043231, 66977599, 66322175, 66583807, 33555968, 65005567, 54521855, 58716158, 50331644, 31455231]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 26, ∃ w < 26, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 26) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 26).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 26) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 26 ∧ s.testBit y = true}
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13536941, 53571922, 0, 0), (0, 13535917, 53572946, 0, 0), (0, 19830446, 47270225, 0, 0), (0, 53383854, 13716817, 0, 0), (0, 13536941, 53563730, 0, 0), (0, 13535917, 53564754, 0, 0), (0, 3053229, 47270224, 0, 0), (0, 36606637, 13716816, 0, 0), (0, 13536941, 53563728, 0, 0), (0, 13535917, 53564752, 0, 0), (0, 13536941, 36786512, 0, 0), (0, 13535917, 36787536, 0, 0), (0, 3053229, 38881616, 0, 0), (0, 36606637, 5328208, 0, 0), (0, 3053229, 34687312, 0, 0), (0, 36606637, 1133904, 0, 0), (0, 958125, 36782416, 0, 0), (0, 32417455, 34691408, 0, 0), (0, 957101, 36783440, 0, 0), (0, 957101, 1131856, 0, 0), (0, 958125, 34685264, 0, 0), (0, 34512557, 82256, 0, 0), (0, 33726381, 82000, 0, 0), (0, 33595373, 81936, 0, 0), (0, 5, 67108858, 0, 0), (0, 6, 67108857, 0, 0), (0, 8196, 67100667, 0, 0), (0, 13700437, 53408426, 0, 0), (0, 53383844, 13725019, 0, 0), (0, 13504165, 53604698, 0, 0), (0, 13536933, 53571930, 0, 0), (0, 52432901, 14675962, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 52432902, 14675961, 0, 0), (0, 13545134, 53563729, 0, 0), (0, 5156526, 61952337, 0, 0), (0, 4101, 67104762, 0, 0), (0, 46139397, 20969466, 0, 0), (0, 18886660, 48222203, 0, 0), (0, 18878469, 35647482, 0, 0), (0, 961198, 66147665, 0, 0), (0, 18878469, 2091002, 0, 0), (0, 960174, 66148689, 0, 0), (0, 18878469, 35644410, 0, 0), (0, 34513582, 32595281, 0, 0), (0, 18878469, 1040890, 0, 0), (0, 18878469, 1040634, 0, 0), (0, 958638, 66150225, 0, 0), (0, 18878469, 516346, 0, 0), (0, 434350, 66674513, 0, 0), (0, 18878469, 254202, 0, 0), (0, 172206, 66936657, 0, 0), (0, 18878469, 254074, 0, 0), (0, 18878469, 254010, 0, 0), (0, 172078, 66936785, 0, 0), (0, 18878469, 122938, 0, 0), (0, 41006, 67067857, 0, 0), (0, 18878469, 122906, 0, 0), (0, 18878469, 57370, 0, 0), (0, 18878469, 57354, 0, 0), (0, 40974, 67067889, 0, 0), (0, 18878469, 24586, 0, 0), (0, 12, 67108851, 0, 0), (0, 16777222, 50331641, 0, 0), (0, 2101253, 65007610, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2101253, 56619002, 0, 0), (0, 2099204, 65009659, 0, 0), (0, 2101253, 52424698, 0, 0), (0, 10487813, 23066618, 0, 0), (0, 6293509, 27260922, 0, 0), (0, 14682116, 18872315, 0, 0), (0, 10487813, 56621050, 0, 0), (0, 6293508, 60815355, 0, 0), (0, 6293509, 60815354, 0, 0), (0, 14682116, 52426747, 0, 0), (2, 25, 60815354, 72, 73), (2, 22, 6293508, 71, 74), (2, 25, 56621050, 70, 75), (2, 10, 18872315, 69, 76), (2, 10, 27260922, 68, 77), (2, 10, 23066618, 67, 78), (2, 11, 52424698, 66, 79), (2, 11, 2099204, 65, 80), (2, 22, 56619002, 64, 81), (2, 23, 65007610, 63, 82), (2, 2, 16777222, 62, 83), (0, 3061422, 64047441, 0, 0), (0, 16777221, 50331642, 0, 0), (0, 14684164, 52424699, 0, 0), (0, 6295556, 60813307, 0, 0), (0, 10489860, 56619003, 0, 0), (0, 10487812, 23066619, 0, 0), (0, 6293508, 27260923, 0, 0), (0, 10487812, 56621051, 0, 0), (2, 25, 56621051, 92, 71), (2, 10, 27260923, 91, 93), (2, 10, 23066619, 90, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 56619003, 89, 95), (2, 12, 6295556, 88, 96), (2, 11, 52424699, 87, 97), (2, 11, 2099204, 65, 98), (2, 22, 56619002, 64, 99), (2, 23, 65007610, 63, 100), (2, 2, 16777221, 86, 101), (2, 12, 3061422, 85, 102), (2, 0, 50331641, 84, 103), (2, 3, 12, 61, 104), (2, 3, 24586, 60, 105), (2, 15, 40974, 59, 106), (2, 15, 57354, 58, 107), (2, 4, 57370, 57, 108), (2, 16, 122906, 56, 109), (2, 5, 41006, 55, 110), (2, 5, 122938, 54, 111), (2, 17, 172078, 53, 112), (2, 17, 254010, 52, 113), (2, 6, 254074, 51, 114), (2, 7, 172206, 50, 115), (2, 7, 254202, 49, 116), (2, 18, 434350, 48, 117), (2, 18, 516346, 47, 118), (2, 19, 958638, 46, 119), (2, 19, 1040634, 45, 120), (2, 8, 1040890, 44, 121), (2, 25, 34513582, 43, 122), (2, 25, 35644410, 42, 123), (2, 10, 960174, 41, 124), (2, 10, 2091002, 40, 125), (2, 11, 961198, 39, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 35647482, 38, 127), (2, 24, 18886660, 37, 128), (2, 2, 46139397, 36, 129), (2, 2, 4101, 35, 130), (2, 22, 5156526, 34, 131), (2, 23, 13545134, 33, 132), (2, 0, 14675961, 32, 133), (2, 23, 14675962, 31, 134), (2, 2, 13536933, 30, 135), (2, 2, 13504165, 29, 136), (2, 24, 53383844, 28, 137), (2, 2, 13700437, 27, 138), (2, 2, 8196, 26, 139), (2, 2, 6, 25, 140), (2, 2, 5, 24, 141), (2, 16, 81936, 23, 142), (2, 6, 82000, 22, 143), (2, 8, 82256, 21, 144), (2, 25, 34685264, 20, 145), (2, 10, 1131856, 19, 146), (2, 21, 36783440, 18, 147), (2, 12, 34691408, 17, 148), (2, 21, 36782416, 16, 149), (2, 11, 1133904, 15, 150), (2, 11, 34687312, 14, 151), (2, 22, 5328208, 13, 152), (2, 22, 38881616, 12, 153), (2, 12, 36787536, 11, 154), (2, 12, 36786512, 10, 155), (2, 24, 53564752, 9, 156), (2, 24, 53563728, 8, 157), (2, 23, 13716816, 7, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 23, 47270224, 6, 159), (2, 1, 53564754, 5, 160), (2, 1, 53563730, 4, 161), (2, 0, 13716817, 3, 162), (2, 0, 47270225, 2, 163), (2, 13, 53572946, 1, 164), (2, 13, 53571922, 0, 165)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 26) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 26) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 26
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 26) (hI : Inv m d)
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
    (List.range 26).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 26).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 26).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 26) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 26, (∀ w ∈ m x, w < 26 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 76 166 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 76 166 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31033

theorem PEqualNP.Outside.L_lib_31033 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [9, 20], [10, 11, 25], [11, 21], [12, 22], [0, 24], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [8, 19], [8, 9], [9, 10, 25], [11, 12], [12, 23], [0, 12], [0, 1], [11, 21]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31033.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
