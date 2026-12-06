import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29887

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [6, 14], [0, 15], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 40, 2, 0, 0, 0, 41, 6, 16, 42, 40, 36, 43, 37, 38, 44]), (15, [0, 45, 46, 45, 47, 47, 0, 48, 49, 50, 45, 47, 47, 47, 47, 0]), (10, [51, 52, 0, 0, 53, 54, 55, 56, 57, 58, 0, 3, 59, 60, 61, 62]), (6, [0, 0, 63, 4, 64, 64, 0, 65, 66, 67, 68, 64, 64, 64, 64, 64]), (9, [69, 0, 0, 5, 69, 69, 69, 69, 69, 0, 70, 69, 69, 69, 69, 69]), (2, [71, 72, 0, 0, 73, 74, 75, 76, 77, 78, 79, 0, 80, 81, 82, 83]), (15, [0, 45, 84, 45, 85, 85, 0, 7, 86, 87, 45, 85, 85, 85, 85, 0]), (0, [0, 0, 88, 8, 89, 89, 89, 0, 90, 91, 10, 89, 89, 89, 89, 89]), (2, [9, 92, 0, 0, 93, 94, 95, 96, 97, 98, 99, 0, 100, 101, 102, 103]), (6, [0, 0, 104, 71, 71, 71, 0, 65, 105, 106, 107, 71, 71, 71, 71, 71]), (1, [108, 0, 0, 109, 110, 111, 112, 113, 114, 115, 0, 11, 116, 117, 118, 119]), (2, [12, 120, 0, 0, 121, 122, 123, 124, 125, 126, 13, 0, 127, 128, 129, 130]), (6, [0, 0, 104, 71, 71, 71, 0, 65, 105, 106, 107, 71, 71, 71, 71, 71]), (6, [0, 0, 104, 131, 131, 131, 0, 65, 105, 106, 14, 131, 131, 131, 131, 131]), (9, [79, 0, 0, 79, 79, 79, 79, 79, 79, 0, 15, 79, 79, 79, 79, 79]), (10, [132, 52, 0, 0, 132, 132, 132, 133, 134, 135, 0, 132, 132, 132, 132, 132]), (6, [0, 0, 63, 17, 136, 136, 0, 65, 66, 67, 29, 136, 136, 136, 136, 136]), (10, [137, 52, 0, 0, 138, 139, 55, 140, 141, 58, 0, 18, 59, 142, 143, 144]), (1, [145, 0, 0, 19, 146, 147, 148, 149, 150, 151, 0, 24, 152, 153, 154, 155]), (7, [156, 0, 157, 20, 156, 156, 156, 0, 0, 21, 158, 156, 156, 156, 156, 156]), (2, [71, 159, 0, 0, 160, 74, 161, 76, 162, 163, 164, 0, 165, 81, 82, 83]), (9, [166, 0, 0, 22, 166, 166, 166, 166, 23, 0, 167, 166, 166, 166, 166, 166]), (2, [168, 72, 0, 0, 169, 170, 75, 171, 172, 78, 79, 0, 80, 173, 174, 175]), (2, [168, 72, 0, 0, 169, 170, 75, 171, 77, 78, 79, 0, 80, 173, 174, 175]), (7, [156, 0, 176, 25, 156, 156, 156, 0, 0, 26, 158, 156, 156, 156, 156, 156]), (2, [71, 159, 0, 0, 160, 74, 161, 76, 162, 163, 164, 0, 165, 81, 82, 83]), (9, [166, 0, 0, 27, 166, 166, 166, 166, 28, 0, 167, 166, 166, 166, 166, 166]), (2, [168, 72, 0, 0, 169, 170, 75, 171, 172, 78, 79, 0, 80, 173, 174, 175]), (2, [168, 72, 0, 0, 169, 170, 75, 171, 77, 78, 79, 0, 80, 173, 174, 175]), (1, [177, 0, 0, 178, 146, 147, 148, 179, 180, 115, 0, 30, 152, 153, 181, 182]), (10, [183, 52, 0, 0, 184, 184, 184, 185, 31, 58, 0, 184, 184, 184, 184, 184]), (7, [156, 0, 176, 186, 156, 156, 156, 0, 0, 32, 34, 156, 156, 156, 156, 156])]
private def br_1 : List (Nat × List Nat) := [(9, [166, 0, 0, 33, 166, 166, 166, 166, 187, 0, 187, 166, 166, 166, 166, 166]), (2, [188, 189, 0, 0, 169, 170, 75, 190, 191, 192, 79, 0, 80, 173, 193, 194]), (2, [107, 195, 0, 0, 196, 197, 198, 199, 200, 201, 35, 0, 202, 203, 204, 205]), (9, [79, 0, 0, 79, 79, 79, 79, 79, 79, 0, 187, 79, 79, 79, 79, 79]), (2, [206, 207, 0, 0, 208, 209, 210, 211, 212, 213, 214, 0, 215, 216, 217, 218]), (5, [219, 220, 221, 220, 222, 0, 0, 223, 224, 225, 220, 222, 222, 0, 226, 227]), (13, [228, 229, 230, 229, 231, 231, 0, 232, 233, 234, 229, 231, 231, 0, 0, 39]), (15, [0, 235, 236, 235, 237, 237, 0, 238, 239, 240, 235, 237, 237, 237, 45, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1034, 64501), (1098, 64437), (1546, 63989), (5194, 60341), (33866, 31669), (58410, 7125), (1035, 63540), (15, 63536), (1035, 64436), (1035, 64308), (1035, 64052), (1027, 2060), (1026, 64509), (1138, 2060), (1122, 2060), (1090, 64445), (1154, 2060), (1794, 2060), (1538, 63997), (5186, 60349), (9282, 2060), (17411, 2060), (33795, 2060), (25643, 6228), (14, 63600), (25643, 7124), (25643, 6996), (25643, 6740), (14, 64624), (14, 64497), (14, 65521), (7, 63608)]
private def lf_1 : List (Nat × Nat) := [(6, 64505), (4182, 60329), (24615, 6232), (70, 64441), (134, 63608), (262, 63608), (518, 63608), (1030, 64505), (4166, 60345), (24583, 6264), (16391, 14456), (32775, 14456), (1162, 63540), (142, 63536), (1162, 64308), (1162, 64052), (1162, 63605), (142, 63601), (1162, 64373), (1162, 64117), (6, 63609), (4182, 59433), (57510, 6233), (70, 63545), (134, 63609), (262, 63609), (518, 63609), (1030, 63609), (4166, 59449), (57478, 6265), (49286, 14457), (32838, 30777)]
private def lf_2 : List (Nat × Nat) := [(1162, 63604), (1162, 64372), (1162, 64116), (7, 64632), (3, 64444), (138, 64629), (114, 2956), (98, 2956), (66, 65469), (130, 64637), (770, 64637), (514, 65021), (4162, 61373), (8258, 2956), (16387, 2956), (32771, 2956), (6, 64633), (4182, 60457), (57510, 7257), (70, 64569), (134, 64633), (262, 64633), (518, 64633), (4166, 60473), (57478, 7289), (49286, 15481), (32838, 31801), (1030, 63608), (142, 64625), (24623, 8144), (142, 65393), (142, 65137)]
private def lf_3 : List (Nat × Nat) := [(270, 63600), (1027, 64380), (1138, 2828), (1122, 2828), (1154, 64380), (1794, 63608), (9282, 2828), (17411, 15228), (33795, 15228), (3, 64380), (114, 2828), (98, 2828), (66, 64445), (130, 64380), (770, 63608), (514, 63997), (4162, 60349), (8258, 2828), (16387, 15228), (32771, 15228), (270, 63729), (778, 63733), (270, 64753), (6, 63737), (4182, 59561), (70, 63673), (262, 63737), (518, 63737), (1030, 63737), (4166, 59577), (270, 64241), (270, 65265)]
private def lf_4 : List (Nat × Nat) := [(7, 64376), (118, 2824), (102, 2824), (134, 64376), (262, 64249), (8262, 2824), (16391, 15224), (32775, 15224), (1802, 63733), (3, 65404), (24619, 7252), (130, 65404), (770, 64636), (16387, 16252), (32771, 16252), (1027, 2828), (270, 64624), (1154, 2828), (1794, 63737), (24623, 8016), (7, 65400), (6, 65529), (134, 65400), (262, 65273), (518, 64632), (16391, 16248), (32775, 16248), (6, 64761), (4182, 60585), (24615, 7256), (70, 64697), (134, 64632)]
private def lf_5 : List (Nat × Nat) := [(262, 64761), (518, 64761), (4166, 60601), (24583, 7288), (16391, 15480), (32775, 15480), (7, 2056), (6, 2056), (118, 2056), (102, 2056), (70, 2056), (134, 2056), (262, 2056), (518, 2056), (1030, 2056), (4166, 2056), (8262, 2056), (16391, 2056), (32775, 2056), (9290, 7093), (1066, 7125), (9290, 6196), (8270, 6192), (9290, 7092), (9290, 6964), (1578, 6613), (9290, 56245), (9290, 39861), (50250, 15285), (9258, 7125), (17419, 14388), (16399, 14384)]
private def lf_6 : List (Nat × Nat) := [(17419, 15284), (17419, 15156), (9770, 6613), (42026, 7125), (17419, 47156), (16399, 47152), (17419, 48052), (17419, 47924), (58922, 6613)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 40 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 40
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 2 (extend g_0 3 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 7

private def g_s2 : Graph := extend g_s1 15 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 8 (extend g_s2 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 10 (extend g_s2 0 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1162) (b := 63605) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_2
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1162) (b := 64373) sub' (by decide)
  · exact good_sound (a := 1162) (b := 64117) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_3
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)
  · exact good_sound (a := 142) (b := 63601) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 58410) (b := 7125) sub' (by decide)
  · exact good_sound (a := 1162) (b := 63540) sub' (by decide)
  · exact good_sound (a := 58410) (b := 7125) sub' (by decide)
  · exact good_sound (a := 142) (b := 63536) sub' (by decide)
  · exact good_sound (a := 142) (b := 63536) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 1162) (b := 64308) sub' (by decide)
  · exact good_sound (a := 1162) (b := 64052) sub' (by decide)
  · exact good_sound (a := 58410) (b := 7125) sub' (by decide)
  · exact good_sound (a := 142) (b := 63536) sub' (by decide)
  · exact good_sound (a := 142) (b := 63536) sub' (by decide)
  · exact good_sound (a := 142) (b := 63536) sub' (by decide)
  · exact good_sound (a := 142) (b := 63536) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 3 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 17 (extend g_s3 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 29 (extend g_s3 6 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25643) (b := 6228) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_4
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25643) (b := 7124) sub' (by decide)
  · exact good_sound (a := 25643) (b := 6996) sub' (by decide)
  · exact good_sound (a := 25643) (b := 6740) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_5
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)
  · exact good_sound (a := 270) (b := 63600) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 36 (extend g_0 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 37 (extend g_0 3 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 38 (extend g_0 3 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 1034) (b := 64501) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1098) (b := 64437) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 1546) (b := 63989) sub' (by decide)
  · exact good_sound (a := 1034) (b := 64501) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_6
  · exact good_sound (a := 5194) (b := 60341) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_7
  · exact sound deg 3 38 _ sub' cert_8
  · exact good_sound (a := 33866) (b := 31669) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29887

theorem PEqualNP.Outside.L_lib_29887 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [6, 14], [0, 15], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29887.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
