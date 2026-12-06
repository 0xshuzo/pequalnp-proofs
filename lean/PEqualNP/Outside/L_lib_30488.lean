import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30488

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7], [8, 9], [9, 10, 21], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 14 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [0, 17, 1, 18, 4, 18, 5, 18, 10, 0, 0, 19, 20, 21, 18, 16, 18, 18, 18, 18, 22, 23]), (12, [24, 0, 0, 25, 24, 25, 24, 25, 24, 25, 24, 26, 0, 2, 25, 27, 28, 29, 25, 25, 24, 30]), (15, [31, 32, 33, 0, 0, 34, 35, 36, 37, 38, 39, 40, 41, 3, 33, 0, 42, 43, 44, 45, 46, 47]), (1, [48, 0, 49, 50, 48, 48, 48, 48, 48, 48, 51, 48, 52, 0, 0, 53, 54, 55, 56, 57, 48, 58]), (15, [59, 60, 61, 0, 0, 62, 63, 64, 65, 66, 67, 68, 69, 70, 61, 0, 71, 72, 73, 74, 75, 76]), (15, [59, 60, 61, 0, 0, 62, 6, 64, 65, 66, 67, 68, 69, 70, 61, 0, 71, 72, 73, 74, 75, 76]), (4, [77, 78, 79, 80, 0, 0, 0, 81, 82, 83, 84, 85, 86, 87, 7, 88, 89, 90, 91, 92, 93, 94]), (19, [95, 96, 97, 98, 99, 99, 8, 99, 0, 0, 100, 101, 102, 103, 97, 97, 104, 105, 99, 0, 106, 107]), (18, [108, 109, 110, 111, 112, 112, 0, 0, 113, 114, 115, 116, 117, 118, 110, 110, 119, 120, 0, 9, 121, 122]), (7, [123, 124, 125, 126, 127, 127, 125, 0, 0, 128, 129, 130, 131, 132, 125, 125, 133, 134, 127, 0, 135, 136]), (15, [59, 60, 61, 0, 0, 62, 11, 64, 15, 66, 67, 68, 69, 70, 61, 0, 71, 72, 73, 74, 75, 76]), (4, [77, 78, 79, 80, 0, 0, 0, 81, 137, 83, 84, 85, 86, 87, 12, 88, 89, 90, 91, 92, 93, 94]), (19, [95, 96, 97, 98, 99, 99, 13, 99, 0, 0, 100, 101, 102, 103, 97, 97, 104, 105, 99, 0, 106, 107]), (18, [108, 109, 110, 111, 112, 112, 0, 0, 138, 114, 115, 116, 117, 118, 110, 110, 119, 120, 0, 14, 138, 139]), (7, [123, 124, 140, 126, 127, 127, 140, 0, 0, 141, 129, 130, 131, 132, 140, 140, 133, 134, 127, 0, 135, 136]), (19, [142, 143, 97, 144, 145, 145, 145, 145, 0, 0, 146, 147, 148, 149, 97, 97, 150, 151, 152, 0, 153, 154]), (2, [155, 156, 0, 0, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 0, 168, 169, 170, 171, 172, 173])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1084757, 1008298), (1092951, 1000104), (1086805, 1010346), (1084757, 1012394), (1084757, 1008296), (2141527, 2048680), (1092951, 3097256), (1054033, 1032876), (1090902, 1006249), (1056081, 1032876), (1088849, 1000108), (1121617, 967340), (1187153, 901804), (3153233, 1032876), (1124346, 55301), (1129465, 49158), (1125371, 49156), (1125723, 836260), (867001, 3196230), (1125755, 574084), (604921, 3196166), (1125883, 49668), (1129465, 50182), (1127419, 51204), (1125371, 53252), (1191259, 901796), (1125723, 967332), (1125755, 836228), (1125883, 573956), (2178041, 1098758), (1129465, 2147334), (1051635, 57348)]
private def lf_1 : List (Nat × Nat) := [(3179862, 883369), (1117179, 57348), (1052659, 57348), (1055731, 57348), (3186003, 869036), (1117171, 57348), (1182707, 57348), (1313779, 57348), (1575923, 57348), (3148787, 57348), (1049584, 63495), (1049584, 57350), (1049584, 49156), (1123674, 842405), (787120, 3210567), (1123706, 580229), (525040, 3210503), (1123834, 55813), (1049584, 64519), (1049584, 63494), (1049584, 61446), (1049584, 57348), (1189210, 907941), (1123674, 973477), (1123706, 842373), (1123834, 580101), (2098160, 1113095), (1049584, 2161671), (43031, 4146152), (40982, 4146152), (32788, 4161515), (65560, 3735495)]
private def lf_2 : List (Nat × Nat) := [(559765, 3630442), (1092887, 1000168), (35349, 4154858), (44055, 4146152), (43030, 4146152), (45078, 4146152), (40980, 4153323), (32784, 4161519), (65552, 4128751), (131088, 4063215), (821909, 3368298), (559637, 3630570), (1083925, 3106282), (2132501, 2057706), (862395, 3195716), (860346, 3202885), (1049424, 1032364), (852152, 3211079), (786608, 3211079), (863419, 3195716), (862394, 3200837), (864442, 3198789), (860344, 3202887), (852144, 3211079), (917680, 3211079), (1911995, 2147140), (2960571, 1098564), (337979, 3720132), (335930, 3727301), (524496, 507948), (327736, 3735495), (262192, 3735495)]
private def lf_3 : List (Nat × Nat) := [(1387323, 573636), (338491, 573636), (339003, 3720132), (337978, 3725253), (340026, 3723205), (335928, 3727303), (327728, 3735495), (393264, 3735495), (1387067, 573636), (2435643, 573636), (338107, 3195716), (336058, 3202885), (1911611, 49348), (327864, 3211079), (262320, 3211079), (1912123, 49860), (339131, 3195716), (338106, 3200837), (340154, 3198789), (336056, 3202887), (327856, 3211079), (393392, 3211079), (1387707, 2147140), (2436283, 1098564), (1123610, 580293), (1311536, 573636), (2360112, 573636), (1835824, 49348), (1910074, 56005), (600315, 3195652), (598266, 3202821), (590072, 3211015)]
private def lf_4 : List (Nat × Nat) := [(524528, 3211015), (601339, 3195652), (600314, 3200773), (602362, 3198725), (598264, 3202823), (590064, 3211015), (655600, 3211015), (786672, 3211015), (1649915, 2147076), (2698491, 1098500), (1082352, 30727), (1082352, 24582), (1051989, 1032872), (1123674, 809637), (819888, 3177799), (1123706, 547461), (557808, 3177735), (1123834, 23045), (1082352, 31751), (1082352, 30726), (1082352, 28678), (1082352, 24580), (1082352, 16388), (1125719, 967336), (1191255, 901800), (1123706, 809605), (1123834, 547333), (2130928, 1080327), (1082352, 2128903)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 1 (extend g_0 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 5 (extend g_0 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 10 (extend g_0 9 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_0 9 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1084757) (b := 1008298) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_2
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1086805) (b := 1010346) sub' (by decide)
  · exact good_sound (a := 1084757) (b := 1012394) sub' (by decide)
  · exact good_sound (a := 1084757) (b := 1008296) sub' (by decide)
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_4
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact good_sound (a := 1092951) (b := 1000104) sub' (by decide)
  · exact good_sound (a := 2141527) (b := 2048680) sub' (by decide)
  · exact good_sound (a := 1092951) (b := 3097256) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30488

theorem PEqualNP.Outside.L_lib_30488 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7], [8, 9], [9, 10, 21], [9, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30488.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
