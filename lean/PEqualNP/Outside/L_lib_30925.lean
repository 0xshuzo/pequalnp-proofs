import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30925

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [12, 13], [14, 15], [18, 19], [20, 21], [6, 7], [7, 23], [8, 9], [24, 25], [26, 27], [30, 31], [1, 2], [2, 3, 13], [2, 3], [3, 4, 15, 16], [3, 4, 16, 17], [3, 4, 17], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [7, 8], [9, 10, 25], [9, 10], [0, 10, 27, 28], [0, 10, 28, 29], [0, 10, 29], [0, 10], [0, 1, 31], [0, 1]]

def dom0 : List Nat := [4294965244, 4294955005, 4294918139, 4294180855, 4291821551, 4294967071, 4286578495, 4294966399, 4244635391, 4093640191, 1073740799, 4294965241, 8204, 4294959091, 98328, 196632, 131096, 4294836199, 524336, 4294442959, 6291552, 4194400, 4290772895, 4286578303, 33555968, 4261411327, 402654209, 805307393, 536871937, 3758095358, 2147483651, 2147483644]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 31 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 32, ∃ w < 32, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 32) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 32).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 12 && b.testBit 31 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 32) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 32 ∧ s.testBit y = true}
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
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 12 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 31 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1099980117, 3194987178, 0, 0), (0, 1116757333, 3178209962, 0, 0), (0, 1101028693, 3193938602, 0, 0), (0, 1047499432, 2173723991, 0, 0), (0, 1047483048, 2173740375, 0, 0), (0, 2121249450, 2173717845, 0, 0), (0, 1099980117, 2188354218, 0, 0), (0, 1116757333, 2171577002, 0, 0), (0, 1101028693, 2187305642, 0, 0), (0, 40866472, 2173723991, 0, 0), (0, 40850088, 2173740375, 0, 0), (0, 1114616490, 2173717845, 0, 0), (0, 1938841429, 2154799274, 0, 0), (0, 93346645, 4201620650, 0, 0), (0, 1032870740, 3262096555, 0, 0), (0, 160455509, 4134511786, 0, 0), (0, 110123861, 4184843434, 0, 0), (0, 9459924, 4285507371, 0, 0), (0, 68180693, 4226786602, 0, 0), (0, 1071156, 4293896139, 0, 0), (0, 1019912, 2265999351, 0, 0), (0, 1003528, 2266015735, 0, 0), (0, 2078258506, 2216708789, 0, 0), (0, 7311400, 2265999319, 0, 0), (0, 6262824, 2267047895, 0, 0), (0, 7295016, 2266015703, 0, 0), (0, 7311528, 3012587351, 0, 0), (0, 6262952, 3013635927, 0, 0), (0, 7295144, 3012603735, 0, 0), (0, 1865788, 4292872131, 0, 0), (0, 1046540, 4293920755, 0, 0), (0, 1030156, 4293937139, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1013772, 4293953523, 0, 0), (0, 981004, 4293986291, 0, 0), (0, 915468, 4294051827, 0, 0), (0, 784396, 4294182899, 0, 0), (0, 1865788, 4292872129, 0, 0), (0, 1193277437, 2147485698, 0, 0), (0, 67402413, 4227564882, 0, 0), (0, 2914364, 4291823553, 0, 0), (0, 1100248414, 3194487457, 0, 0), (0, 817164, 4294150129, 0, 0), (0, 555020, 4294412273, 0, 0), (0, 833548, 4294133745, 0, 0), (0, 1099978070, 3194987177, 0, 0), (0, 1192253429, 2148509706, 0, 0), (0, 1192253397, 2154801194, 0, 0), (0, 1200641877, 2154801322, 0, 0), (0, 552972, 4294414321, 0, 0), (0, 1100248414, 3194489505, 0, 0), (0, 569356, 4294397937, 0, 0), (0, 1099978070, 3194989225, 0, 0), (0, 67377833, 4227589462, 0, 0), (2, 11, 3194989225, 51, 52), (2, 11, 4294397937, 50, 53), (2, 11, 3194489505, 49, 54), (2, 11, 4294414321, 48, 55), (2, 7, 2154801322, 47, 56), (2, 5, 2154801194, 46, 57), (2, 19, 2148509706, 45, 58), (2, 0, 3194987177, 44, 59), (2, 0, 4294133745, 43, 60), (2, 0, 4294412273, 42, 61), (2, 0, 4294150129, 41, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 3194487457, 40, 63), (2, 0, 4291823553, 39, 64), (2, 1, 4227564882, 38, 65), (2, 1, 2147485698, 37, 66), (2, 0, 4292872129, 36, 67), (2, 1, 4294182899, 35, 68), (2, 1, 4294051827, 34, 69), (2, 1, 4293986291, 33, 70), (2, 1, 4293953523, 32, 71), (2, 1, 4293937139, 31, 72), (2, 1, 4293920755, 30, 73), (2, 1, 4292872131, 29, 74), (2, 7, 7295144, 28, 75), (2, 7, 6262952, 27, 76), (2, 7, 7311528, 26, 77), (2, 5, 7295016, 25, 78), (2, 5, 6262824, 24, 79), (2, 5, 7311400, 23, 80), (2, 19, 2078258506, 22, 81), (2, 19, 1003528, 21, 82), (2, 19, 1019912, 20, 83), (2, 19, 4293896139, 19, 84), (2, 5, 4226786602, 18, 85), (2, 5, 4285507371, 17, 86), (2, 7, 4184843434, 16, 87), (2, 7, 4134511786, 15, 88), (2, 7, 3262096555, 14, 89), (2, 7, 4201620650, 13, 90), (2, 7, 2154799274, 12, 91), (2, 9, 1114616490, 11, 92), (2, 9, 40850088, 10, 93), (2, 9, 40866472, 9, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 2187305642, 8, 95), (2, 9, 2171577002, 7, 96), (2, 9, 2188354218, 6, 97), (2, 29, 2121249450, 5, 98), (2, 29, 1047483048, 4, 99), (2, 29, 1047499432, 3, 100), (2, 29, 3193938602, 2, 101), (2, 29, 3178209962, 1, 102), (2, 29, 3194987178, 0, 103)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 32) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 32) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 32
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
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 32) (hI : Inv m d)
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
    (List.range 32).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 32).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 32).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 32) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 32, (∀ w ∈ m x, w < 32 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 54 104 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 54 104 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30925

theorem PEqualNP.Outside.L_lib_30925 : let N : List (List ℕ) := [[1, 11], [12, 13], [14, 15], [18, 19], [20, 21], [6, 7], [7, 23], [8, 9], [24, 25], [26, 27], [30, 31], [1, 2], [2, 3, 13], [2, 3], [3, 4, 15, 16], [3, 4, 16, 17], [3, 4, 17], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [7, 8], [9, 10, 25], [9, 10], [0, 10, 27, 28], [0, 10, 28, 29], [0, 10, 29], [0, 10], [0, 1, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 31 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30925.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
