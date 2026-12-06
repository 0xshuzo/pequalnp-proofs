import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30553

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [17, 18], [7, 8], [19, 20], [21, 22], [10, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [6, 7, 18], [6, 7], [8, 9, 20], [8, 9], [9, 10, 22], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 19 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [12, 1, 12, 0, 0, 13, 3, 14, 4, 12, 11, 12, 12, 15, 16, 0, 17, 18, 19, 12, 20, 21, 22, 12]), (22, [23, 2, 24, 25, 26, 27, 28, 28, 28, 0, 0, 29, 30, 31, 32, 33, 34, 35, 36, 37, 28, 38, 0, 39]), (10, [0, 0, 40, 41, 42, 43, 44, 44, 44, 45, 0, 46, 47, 48, 49, 50, 51, 52, 53, 45, 44, 44, 54, 45]), (4, [55, 56, 55, 56, 0, 0, 0, 57, 56, 55, 56, 55, 55, 58, 59, 55, 56, 60, 61, 55, 62, 63, 64, 55]), (6, [65, 66, 67, 68, 69, 70, 0, 0, 0, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 5, 81, 82, 83, 84]), (12, [85, 0, 0, 86, 87, 88, 89, 89, 6, 85, 9, 85, 0, 90, 91, 10, 92, 93, 94, 85, 89, 95, 96, 85]), (23, [0, 97, 98, 99, 100, 101, 102, 102, 7, 103, 0, 104, 105, 106, 107, 108, 109, 110, 111, 103, 102, 112, 113, 0]), (20, [114, 115, 116, 117, 118, 119, 120, 120, 0, 0, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 0, 131, 132, 8]), (9, [133, 134, 135, 136, 137, 138, 139, 139, 140, 0, 0, 141, 142, 143, 144, 145, 146, 147, 148, 149, 139, 150, 151, 0]), (22, [152, 153, 154, 155, 156, 157, 158, 158, 158, 0, 0, 159, 160, 161, 162, 163, 164, 165, 166, 167, 158, 168, 0, 169]), (2, [170, 171, 0, 0, 172, 173, 174, 175, 171, 170, 171, 170, 170, 176, 177, 0, 178, 179, 180, 170, 181, 182, 183, 170]), (22, [23, 184, 24, 25, 26, 27, 28, 28, 28, 0, 0, 185, 186, 31, 32, 33, 34, 35, 36, 37, 28, 38, 0, 39])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3155418, 8952325), (2106714, 10394277), (2106714, 10001029), (3163610, 8960517), (3155418, 8968709), (2106714, 10459813), (2106714, 10394245), (2106714, 10263173), (2106714, 10000901), (5252570, 11049477), (3155418, 13146629), (6326613, 10446506), (6324564, 10452651), (7340504, 8977927), (7340496, 8977927), (7471584, 8977927), (5243328, 8977927), (6326612, 10450603), (6328660, 10448555), (7348696, 8969735), (7356888, 8961543), (6324560, 10452655), (7406032, 8977927), (7471552, 8977927), (7602624, 8977927), (1093319, 6816000), (7340480, 8977927), (14715221, 2057898), (2131284, 10451627), (3147224, 8976903), (3147216, 8976903), (3278304, 8976903)]
private def lf_1 : List (Nat × Nat) := [(3147200, 8976903), (7381446, 8914432), (2133332, 10449579), (2135380, 10447531), (3155416, 8968711), (3163608, 8960519), (2131280, 10451631), (3212752, 8976903), (3278272, 8976903), (3409344, 8976903), (7341504, 8976903), (3352042, 8952341), (9472709, 6907162), (2303338, 10001045), (3360234, 8960533), (3352042, 8968725), (2434410, 10132117), (2303338, 10263189), (2303338, 10000917), (5449194, 11049493), (3352042, 13146645), (34901, 16738218), (8282, 16293637), (32852, 16744363), (88, 16318215), (80, 16777135), (131168, 16318215), (8424021, 8349098), (9306, 16292613), (10330, 16291589), (12378, 16289541), (41044, 16736171)]
private def lf_2 : List (Nat × Nat) := [(49236, 16727979), (32848, 16744367), (65616, 16318215), (131136, 16646079), (262208, 16515007), (9472597, 7300522), (10521173, 6251946), (12618325, 4154794), (8423509, 8349610), (3188166, 8919553), (9444057, 6874374), (9444049, 6874374), (9575137, 6874374), (9441985, 6874374), (9452249, 6866182), (9460441, 6857990), (9509585, 6874374), (9575105, 6874374), (9706177, 6874374), (5285318, 11016705), (3188166, 13113857), (9446110, 6823169), (9437916, 6823169), (9437912, 6880519), (9437904, 6880519), (9568992, 6880519), (9437888, 6880519), (3151297, 8913408), (9448158, 6821121), (9450202, 6851845), (9446108, 6823169), (9454300, 6823169)]
private def lf_3 : List (Nat × Nat) := [(9470672, 6823169), (9503440, 6880519), (9568960, 6880519), (9700032, 6880519), (5248449, 11010560), (3151297, 13107712), (1059039, 15205120), (1056990, 15212289), (1048796, 15212289), (1048792, 15269639), (1048784, 15269639), (1179872, 15269639), (1048768, 15269639), (1060063, 15205120), (1059038, 15210241), (1061086, 15205120), (1056988, 15212289), (1065180, 15212289), (1081552, 15212289), (1114320, 15269639), (1179840, 15269639), (1310912, 15269639), (10486592, 1572864), (3157215, 13107968), (5254367, 11010816), (9446622, 6822657), (1057502, 6823169), (1049308, 6823169), (1049304, 6880519), (1049296, 6880519), (1180384, 6880519), (1049280, 6880519)]
private def lf_4 : List (Nat × Nat) := [(9447647, 6816512), (1059550, 6821121), (1061594, 6851845), (1057500, 6823169), (1065692, 6823169), (1082064, 6823169), (1114832, 6880519), (1180352, 6880519), (1311424, 6880519), (3151297, 524800), (5248449, 2621952), (3151297, 4719104), (1058522, 6854917), (7381446, 8920577), (7373252, 8920577), (7340504, 8920577), (7340496, 8920577), (7471584, 8920577), (5243328, 8920577), (7383494, 8918529), (1060571, 6852868), (7381444, 8920577), (7389636, 8920577), (7373248, 8920577), (7406032, 8920577), (7471552, 8920577), (7602624, 8920577), (1054401, 6816000), (7340480, 8920577), (1058522, 15243525), (3155418, 8919557), (9476817, 6841606)]
private def lf_5 : List (Nat × Nat) := [(2106710, 10459817), (2106714, 10361509), (2106694, 10459833), (2106714, 9968261), (3163610, 8927749), (3155418, 8935941), (2106714, 10427045), (2237766, 10328761), (2368838, 10197689), (3155270, 9411257), (5252570, 11016709), (3155418, 13113861), (7348698, 8953349), (7350746, 8951301), (7352794, 8949253)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 15 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_0 15 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 4 (extend g_0 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_0 15 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3155418) (b := 8952325) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 3155418) (b := 8952325) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2106714) (b := 10394277) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_1
  · exact good_sound (a := 2106714) (b := 10001029) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_2
  · exact good_sound (a := 3155418) (b := 8952325) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3
  · exact good_sound (a := 3155418) (b := 8952325) sub' (by decide)
  · exact good_sound (a := 3155418) (b := 8952325) sub' (by decide)
  · exact good_sound (a := 3163610) (b := 8960517) sub' (by decide)
  · exact good_sound (a := 3155418) (b := 8968709) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2106714) (b := 10459813) sub' (by decide)
  · exact good_sound (a := 2106714) (b := 10394245) sub' (by decide)
  · exact good_sound (a := 2106714) (b := 10263173) sub' (by decide)
  · exact good_sound (a := 3155418) (b := 8952325) sub' (by decide)
  · exact good_sound (a := 2106714) (b := 10000901) sub' (by decide)
  · exact good_sound (a := 5252570) (b := 11049477) sub' (by decide)
  · exact good_sound (a := 3155418) (b := 13146629) sub' (by decide)
  · exact good_sound (a := 3155418) (b := 8952325) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30553

theorem PEqualNP.Outside.L_lib_30553 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [17, 18], [7, 8], [19, 20], [21, 22], [10, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [6, 7, 18], [6, 7], [8, 9, 20], [8, 9], [9, 10, 22], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30553.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
