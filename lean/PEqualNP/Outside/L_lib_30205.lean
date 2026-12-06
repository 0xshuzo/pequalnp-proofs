import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30205

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 31, 0, 0, 32, 2, 33, 3, 6, 31, 0, 34, 35, 36, 30]), (14, [0, 37, 38, 38, 38, 38, 0, 39, 40, 38, 37, 38, 38, 38, 0]), (3, [41, 42, 43, 0, 0, 0, 44, 45, 46, 43, 42, 43, 43, 43, 47]), (0, [0, 0, 48, 49, 50, 51, 52, 0, 53, 54, 4, 55, 56, 57, 58]), (4, [59, 60, 61, 61, 0, 0, 0, 62, 63, 61, 5, 61, 61, 61, 64]), (1, [65, 0, 0, 66, 67, 68, 69, 70, 71, 72, 0, 73, 74, 75, 76]), (7, [77, 0, 78, 79, 80, 81, 77, 0, 0, 7, 26, 82, 83, 84, 85]), (0, [0, 0, 86, 87, 88, 89, 90, 0, 8, 15, 22, 91, 92, 93, 94]), (6, [0, 0, 95, 96, 97, 98, 0, 99, 100, 9, 14, 101, 102, 103, 104]), (4, [59, 10, 105, 11, 0, 0, 0, 62, 106, 105, 13, 105, 105, 105, 64]), (8, [107, 108, 0, 109, 110, 111, 107, 112, 0, 0, 113, 114, 115, 116, 117]), (8, [107, 118, 0, 12, 110, 119, 107, 120, 0, 0, 118, 114, 115, 121, 122]), (13, [123, 124, 125, 0, 0, 126, 123, 127, 128, 125, 124, 125, 125, 0, 129]), (8, [107, 108, 0, 109, 110, 111, 107, 112, 0, 0, 108, 114, 115, 116, 117]), (1, [130, 0, 0, 131, 132, 133, 134, 135, 136, 72, 0, 137, 138, 139, 140]), (6, [0, 0, 95, 96, 97, 98, 0, 99, 100, 16, 21, 101, 102, 103, 104]), (4, [59, 17, 105, 18, 0, 0, 0, 62, 106, 105, 20, 105, 105, 105, 64]), (8, [112, 108, 0, 109, 110, 111, 112, 112, 0, 0, 113, 114, 115, 116, 117]), (8, [118, 118, 0, 19, 110, 119, 118, 120, 0, 0, 118, 114, 115, 121, 122]), (13, [123, 124, 125, 0, 0, 126, 123, 127, 128, 125, 124, 125, 125, 0, 129]), (8, [112, 108, 0, 109, 110, 111, 112, 112, 0, 0, 108, 114, 115, 116, 117]), (1, [130, 0, 0, 131, 132, 133, 134, 141, 136, 72, 0, 137, 138, 139, 140]), (4, [59, 60, 105, 23, 0, 0, 0, 62, 106, 105, 25, 105, 105, 105, 64]), (1, [142, 0, 0, 24, 67, 143, 69, 144, 71, 72, 0, 73, 74, 145, 146]), (13, [123, 147, 148, 0, 0, 126, 123, 149, 150, 148, 151, 148, 148, 0, 129]), (1, [152, 0, 0, 153, 67, 154, 69, 155, 71, 72, 0, 73, 74, 156, 157]), (4, [59, 158, 105, 27, 0, 0, 0, 62, 106, 105, 29, 105, 105, 105, 64]), (1, [142, 0, 0, 28, 67, 143, 69, 144, 159, 72, 0, 73, 74, 145, 146]), (13, [123, 160, 148, 0, 0, 126, 123, 161, 150, 148, 151, 148, 148, 0, 129]), (1, [152, 0, 0, 153, 67, 154, 69, 155, 159, 72, 0, 73, 74, 156, 157]), (5, [162, 163, 164, 164, 164, 0, 0, 165, 166, 164, 163, 164, 164, 164, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(477, 1538), (1106, 31661), (1090, 31677), (7250, 17325), (5202, 19373), (9298, 19373), (6613, 17962), (1091, 31292), (1091, 31676), (1091, 31548), (1122, 15245), (6613, 1546), (1123, 14860), (1098, 31669), (1123, 15244), (1123, 15116), (1122, 31629), (93, 1922), (89, 1922), (81, 1922), (97, 1922), (65, 1922), (349, 1666), (1218, 31293), (2137, 1922), (4177, 1922), (8273, 1922), (16449, 1922), (1130, 15253), (1129, 14870), (1219, 14876), (1131, 15252)]
private def lf_1 : List (Nat × Nat) := [(1219, 15132), (1130, 31637), (67, 16284), (107, 16276), (82, 32685), (99, 16284), (66, 32701), (195, 15900), (1117, 770), (477, 514), (6226, 18349), (4178, 20397), (8299, 8084), (16451, 16284), (193, 1794), (221, 1794), (217, 1794), (209, 1794), (225, 1794), (2265, 1794), (4305, 1794), (8401, 1794), (16577, 1794), (93, 1794), (89, 1794), (81, 1794), (97, 1794), (65, 1794), (2137, 1794), (4177, 1794), (8273, 1794), (16449, 1794)]
private def lf_2 : List (Nat × Nat) := [(92, 1794), (88, 1794), (80, 32687), (96, 1794), (6612, 17963), (6484, 18091), (2136, 1794), (4176, 20399), (8272, 20399), (16448, 1794), (1131, 14868), (1131, 15124), (321, 15902), (1346, 31421), (489, 15894), (1362, 31405), (481, 15902), (449, 15902), (1473, 14878), (7506, 17069), (5458, 19117), (8681, 7702), (16833, 15902), (1347, 14876), (1379, 14876), (1475, 14876), (9554, 19117), (17731, 14876), (14789, 1562), (473, 15878), (1115, 14852), (14821, 1562)]
private def lf_3 : List (Nat × Nat) := [(1115, 15236), (1115, 15108), (31173, 1562), (1116, 899), (7252, 17323), (82, 31661), (1116, 17315), (66, 31677), (349, 642), (1116, 770), (6226, 17325), (4178, 19373), (8274, 19373), (1116, 17283), (194, 31293), (67, 14876), (99, 14876), (195, 14876), (8274, 20397), (16451, 14876), (1113, 14854), (91, 14852), (91, 15236), (91, 15108), (91, 16132), (67, 16156), (107, 16148), (99, 16156), (195, 16156), (8299, 7956), (16451, 16156), (1257, 14870)]
private def lf_4 : List (Nat × Nat) := [(1245, 770), (1241, 14854), (91, 16260), (17474, 15293), (6613, 1578), (17475, 14908), (17475, 15292), (17475, 15164)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 31 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 31
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 3 (extend g_0 10 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 7 (extend g_s1 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 26 (extend g_s1 7 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 193) (b := 1794) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 221) (b := 1794) sub' (by decide)
  · exact good_sound (a := 217) (b := 1794) sub' (by decide)
  · exact good_sound (a := 209) (b := 1794) sub' (by decide)
  · exact good_sound (a := 225) (b := 1794) sub' (by decide)
  · exact good_sound (a := 193) (b := 1794) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_3
  · exact sound deg 4 26 _ sub' cert_4
  · exact good_sound (a := 2265) (b := 1794) sub' (by decide)
  · exact good_sound (a := 4305) (b := 1794) sub' (by decide)
  · exact good_sound (a := 8401) (b := 1794) sub' (by decide)
  · exact good_sound (a := 16577) (b := 1794) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 30 (extend g_0 10 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 477) (b := 1538) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 31661) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 1090) (b := 31677) sub' (by decide)
  · exact sound deg 4 3 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 477) (b := 1538) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7250) (b := 17325) sub' (by decide)
  · exact good_sound (a := 5202) (b := 19373) sub' (by decide)
  · exact good_sound (a := 9298) (b := 19373) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_5

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30205

theorem PEqualNP.Outside.L_lib_30205 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30205.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
