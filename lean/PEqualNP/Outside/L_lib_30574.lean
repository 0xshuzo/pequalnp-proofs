import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30574

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 5], [5, 17], [6, 7], [7, 8], [8, 9], [18, 19], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6], [9, 10, 19], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 9 && b.testBit 11 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 13, 4, 0, 0, 0, 14, 5, 15, 6, 16, 13, 7, 13, 13, 17, 18, 19, 20, 21, 22]), (9, [0, 23, 24, 25, 26, 27, 28, 29, 30, 0, 0, 2, 31, 32, 33, 34, 35, 36, 37, 38, 39]), (14, [3, 40, 0, 0, 41, 42, 43, 44, 45, 46, 47, 40, 48, 40, 0, 49, 50, 51, 52, 53, 54]), (20, [0, 0, 55, 55, 55, 55, 55, 55, 55, 56, 55, 55, 57, 58, 59, 55, 55, 55, 55, 55, 0]), (12, [60, 0, 0, 61, 62, 63, 64, 65, 66, 60, 67, 68, 0, 69, 70, 71, 72, 73, 74, 75, 76]), (5, [77, 78, 79, 78, 79, 0, 0, 0, 80, 77, 81, 79, 77, 82, 83, 79, 79, 79, 84, 85, 86]), (7, [87, 88, 89, 88, 89, 89, 89, 0, 0, 0, 90, 89, 91, 92, 93, 89, 89, 89, 94, 95, 96]), (0, [0, 8, 97, 98, 99, 100, 101, 102, 103, 104, 105, 0, 0, 106, 107, 108, 109, 110, 111, 112, 113]), (7, [114, 88, 89, 88, 89, 89, 89, 0, 0, 0, 90, 89, 9, 92, 93, 89, 89, 89, 94, 95, 96]), (5, [115, 115, 116, 115, 116, 0, 0, 0, 117, 115, 118, 116, 10, 115, 119, 116, 116, 116, 120, 121, 122]), (9, [0, 123, 124, 25, 125, 27, 126, 29, 127, 0, 0, 11, 123, 128, 129, 34, 35, 130, 37, 38, 131]), (14, [132, 132, 0, 0, 133, 134, 135, 136, 137, 132, 138, 40, 12, 139, 0, 140, 141, 142, 143, 144, 145]), (20, [0, 0, 146, 147, 146, 146, 146, 146, 146, 148, 146, 146, 149, 58, 59, 146, 146, 146, 146, 146, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(37557, 26634), (37557, 1862986), (37557, 1862922), (37557, 1076234), (70325, 59402), (37557, 92170), (37557, 1994058), (37557, 1862666), (37557, 1600522), (37557, 1075210), (8874, 2071893), (33460, 30731), (680, 2096471), (688, 129039), (672, 2096479), (704, 129039), (640, 2096511), (262912, 129039), (12970, 2067797), (41652, 22539), (49844, 14347), (33448, 2063703), (66216, 2030935), (131744, 129039), (262656, 1834495), (524800, 1572351), (1057450, 1023317), (37389, 26626), (37389, 1994226), (37389, 1863138), (37389, 1863106), (37389, 1863042)]
private def lf_1 : List (Nat × Nat) := [(37389, 1862914), (1066498, 104461), (37389, 1076226), (1078786, 100365), (70157, 2026994), (37389, 2059762), (37389, 1994210), (37389, 1862658), (37389, 1600514), (37389, 1075202), (20995, 2067964), (1050112, 129039), (1087164, 26627), (20995, 2076156), (12811, 2084340), (4609, 2092542), (4777, 2092374), (4785, 124942), (4769, 2092382), (4801, 124942), (4737, 2092414), (267009, 124942), (5633, 124942), (1091086, 6144), (12969, 2084182), (21161, 2075990), (37545, 2059606), (70313, 2026838), (135841, 124942), (266753, 1830398), (528897, 1568254), (1053185, 124942)]
private def lf_2 : List (Nat × Nat) := [(37429, 1863050), (168661, 26666), (12939, 231476), (168661, 1862954), (168661, 1076266), (21131, 239668), (12939, 247860), (299573, 1600906), (561717, 1338762), (168661, 1075242), (1058314, 235765), (430933, 26794), (12811, 231668), (430933, 1076394), (1058314, 235764), (21003, 239860), (12811, 248052), (693077, 1338538), (430933, 1600682), (430933, 1075370), (33461, 30730), (681, 2096470), (689, 129038), (673, 2096478), (705, 129038), (641, 2096510), (262913, 129038), (513, 2096638), (1537, 129038), (41653, 22538), (49845, 14346), (33449, 2063702)]
private def lf_3 : List (Nat × Nat) := [(66217, 2030934), (131745, 129038), (262657, 1834494), (524801, 1572350), (1049089, 129038), (1062410, 231669), (8747, 235732), (12811, 231476), (271147, 235732), (9771, 235732), (12811, 247860), (270891, 235732), (533035, 235732), (1057323, 235732), (12810, 2067957), (33460, 30730), (688, 129038), (704, 260158), (262912, 260350), (41652, 22538), (49844, 14346), (131744, 129038), (1061386, 1019381), (16899, 235772), (25267, 104460), (25251, 104460), (25283, 235580), (25219, 235580), (287491, 235772), (26115, 235772), (25091, 235772), (58035, 71692)]
private def lf_4 : List (Nat × Nat) := [(90803, 38924), (156323, 104460), (287235, 235772), (549379, 235772), (1073667, 235772), (12811, 2067956), (29187, 2067964), (1050112, 260350), (8875, 2071892)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
private theorem cert_0 : check 4 1 (extend g_0 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_0 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 6 (extend g_0 3 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 8 (extend g_s1 0 1) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 6 8 _ sub' cert_4
  · exact good_sound (a := 33461) (b := 30730) sub' (by decide)
  · exact good_sound (a := 681) (b := 2096470) sub' (by decide)
  · exact good_sound (a := 689) (b := 129038) sub' (by decide)
  · exact good_sound (a := 673) (b := 2096478) sub' (by decide)
  · exact good_sound (a := 705) (b := 129038) sub' (by decide)
  · exact good_sound (a := 641) (b := 2096510) sub' (by decide)
  · exact good_sound (a := 262913) (b := 129038) sub' (by decide)
  · exact good_sound (a := 513) (b := 2096638) sub' (by decide)
  · exact good_sound (a := 1537) (b := 129038) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 41653) (b := 22538) sub' (by decide)
  · exact good_sound (a := 49845) (b := 14346) sub' (by decide)
  · exact good_sound (a := 33449) (b := 2063702) sub' (by decide)
  · exact good_sound (a := 66217) (b := 2030934) sub' (by decide)
  · exact good_sound (a := 131745) (b := 129038) sub' (by decide)
  · exact good_sound (a := 262657) (b := 1834494) sub' (by decide)
  · exact good_sound (a := 524801) (b := 1572350) sub' (by decide)
  · exact good_sound (a := 1049089) (b := 129038) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 37557) (b := 26634) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 37557) (b := 1862986) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact good_sound (a := 37557) (b := 1862922) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_3
  · exact good_sound (a := 37557) (b := 1076234) sub' (by decide)
  · exact good_sound (a := 37557) (b := 26634) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 37557) (b := 26634) sub' (by decide)
  · exact good_sound (a := 37557) (b := 26634) sub' (by decide)
  · exact good_sound (a := 70325) (b := 59402) sub' (by decide)
  · exact good_sound (a := 37557) (b := 92170) sub' (by decide)
  · exact good_sound (a := 37557) (b := 1994058) sub' (by decide)
  · exact good_sound (a := 37557) (b := 1862666) sub' (by decide)
  · exact good_sound (a := 37557) (b := 1600522) sub' (by decide)
  · exact good_sound (a := 37557) (b := 1075210) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30574

theorem PEqualNP.Outside.L_lib_30574 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 17], [6, 7], [7, 8], [8, 9], [18, 19], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6], [9, 10, 19], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30574.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
