import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29801

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 3], [2, 9], [3, 8], [4, 5], [5, 11], [6, 13], [1, 7], [1, 2], [3, 10], [0, 2], [3, 4], [5, 12], [5, 6], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 77, 0, 0, 78, 1, 79, 2, 3, 80, 81, 82, 83, 76]), (3, [84, 85, 86, 0, 0, 0, 87, 88, 89, 90, 89, 91, 92, 93]), (13, [94, 95, 96, 94, 97, 94, 0, 0, 97, 98, 97, 97, 97, 0]), (9, [0, 99, 0, 4, 99, 43, 99, 53, 99, 0, 99, 99, 99, 65]), (12, [5, 10, 100, 11, 101, 0, 0, 102, 101, 42, 101, 101, 0, 103]), (2, [104, 6, 0, 0, 105, 106, 7, 107, 0, 9, 108, 109, 110, 111]), (7, [112, 0, 0, 113, 113, 113, 113, 0, 113, 114, 113, 113, 113, 113]), (7, [112, 0, 0, 115, 115, 115, 8, 0, 115, 116, 115, 115, 115, 115]), (13, [117, 118, 117, 117, 119, 117, 0, 0, 119, 120, 119, 119, 119, 0]), (7, [112, 0, 0, 121, 121, 121, 121, 0, 121, 122, 121, 121, 121, 121]), (6, [123, 0, 124, 123, 125, 123, 0, 0, 125, 126, 125, 125, 125, 127]), (2, [104, 128, 0, 0, 12, 129, 130, 107, 0, 131, 16, 19, 30, 111]), (3, [84, 132, 13, 0, 0, 0, 133, 14, 134, 135, 134, 136, 137, 15]), (7, [112, 0, 0, 138, 139, 139, 139, 0, 139, 140, 139, 139, 139, 139]), (13, [141, 142, 141, 143, 144, 144, 0, 0, 144, 145, 144, 144, 144, 0]), (5, [146, 147, 146, 148, 149, 0, 0, 150, 149, 151, 149, 149, 149, 0]), (10, [152, 153, 152, 0, 0, 154, 155, 156, 157, 158, 0, 17, 18, 159]), (4, [160, 161, 160, 162, 0, 0, 163, 164, 165, 166, 165, 0, 167, 168]), (11, [169, 170, 169, 171, 172, 0, 173, 174, 172, 175, 172, 0, 0, 176]), (4, [20, 177, 178, 179, 0, 0, 180, 181, 165, 182, 165, 0, 183, 184]), (10, [21, 185, 185, 0, 0, 185, 185, 185, 186, 185, 0, 185, 185, 185]), (8, [22, 187, 187, 0, 26, 187, 187, 187, 0, 187, 0, 187, 187, 187]), (3, [84, 188, 23, 0, 0, 0, 189, 24, 190, 191, 190, 192, 193, 25]), (7, [112, 0, 0, 194, 139, 139, 139, 0, 139, 195, 139, 139, 139, 139]), (13, [196, 197, 196, 198, 144, 144, 0, 0, 144, 199, 144, 144, 144, 0]), (5, [200, 201, 200, 202, 149, 0, 0, 203, 149, 204, 149, 149, 149, 0]), (3, [84, 188, 27, 0, 0, 0, 189, 28, 190, 191, 190, 192, 193, 29]), (7, [112, 0, 0, 194, 139, 139, 139, 0, 139, 195, 139, 139, 139, 139]), (13, [196, 197, 196, 198, 144, 144, 0, 0, 144, 199, 144, 144, 144, 0]), (5, [200, 201, 200, 202, 149, 0, 0, 203, 149, 204, 149, 149, 149, 0]), (11, [31, 205, 206, 207, 172, 0, 208, 209, 172, 210, 172, 0, 0, 211]), (4, [32, 212, 178, 213, 0, 0, 214, 181, 165, 215, 165, 0, 37, 184])]
private def br_1 : List (Nat × List Nat) := [(10, [33, 216, 216, 0, 0, 216, 216, 216, 186, 216, 0, 185, 216, 216]), (7, [112, 0, 0, 217, 217, 217, 34, 0, 217, 218, 217, 217, 36, 217]), (13, [117, 118, 117, 117, 219, 117, 0, 0, 219, 120, 219, 219, 35, 0]), (3, [84, 220, 139, 0, 0, 0, 221, 144, 222, 223, 222, 224, 225, 226]), (3, [84, 220, 139, 0, 0, 0, 227, 228, 229, 223, 229, 224, 230, 231]), (10, [38, 232, 232, 0, 0, 232, 232, 232, 233, 232, 0, 234, 232, 232]), (7, [112, 0, 0, 217, 217, 217, 39, 0, 217, 218, 217, 217, 41, 217]), (13, [117, 118, 117, 117, 219, 117, 0, 0, 219, 120, 219, 235, 40, 0]), (3, [84, 220, 139, 0, 0, 0, 221, 144, 222, 223, 222, 224, 225, 226]), (3, [84, 220, 139, 0, 0, 0, 227, 228, 229, 223, 229, 224, 230, 231]), (1, [236, 0, 0, 236, 237, 236, 237, 238, 237, 0, 237, 237, 237, 239]), (3, [84, 85, 240, 0, 0, 0, 87, 241, 44, 90, 45, 91, 92, 242]), (2, [104, 243, 0, 0, 134, 244, 245, 107, 0, 246, 247, 190, 229, 111]), (2, [104, 243, 0, 0, 134, 244, 245, 107, 0, 246, 46, 190, 229, 111]), (8, [47, 248, 249, 0, 250, 248, 248, 248, 0, 248, 0, 251, 252, 248]), (12, [108, 48, 108, 49, 101, 0, 0, 253, 101, 52, 101, 101, 0, 254]), (6, [255, 0, 255, 256, 125, 256, 0, 0, 125, 257, 125, 125, 125, 256]), (10, [152, 258, 152, 0, 0, 258, 258, 258, 157, 258, 0, 50, 51, 258]), (4, [259, 260, 259, 259, 0, 0, 261, 262, 165, 263, 165, 0, 264, 265]), (11, [266, 267, 266, 266, 266, 0, 268, 269, 172, 270, 172, 0, 0, 271]), (1, [236, 0, 0, 272, 237, 272, 237, 272, 237, 0, 237, 237, 237, 272]), (3, [84, 85, 240, 0, 0, 0, 87, 54, 55, 90, 56, 91, 92, 64]), (13, [273, 95, 273, 273, 144, 144, 0, 0, 144, 98, 144, 144, 144, 0]), (2, [104, 243, 0, 0, 134, 244, 245, 274, 0, 246, 247, 190, 229, 275]), (2, [104, 243, 0, 0, 134, 244, 245, 274, 0, 246, 57, 190, 229, 275]), (8, [58, 276, 249, 0, 250, 248, 277, 276, 0, 276, 0, 251, 252, 278]), (12, [108, 59, 108, 60, 101, 0, 0, 102, 101, 63, 101, 101, 0, 103]), (6, [279, 0, 279, 279, 125, 279, 0, 0, 125, 126, 125, 125, 125, 280]), (10, [152, 281, 152, 0, 0, 258, 282, 281, 157, 281, 0, 61, 62, 283]), (4, [259, 260, 259, 259, 0, 0, 261, 181, 165, 263, 165, 0, 264, 184]), (11, [266, 267, 266, 266, 266, 0, 268, 209, 172, 270, 172, 0, 0, 211]), (1, [284, 0, 0, 272, 237, 272, 237, 272, 237, 0, 237, 237, 237, 272])]
private def br_2 : List (Nat × List Nat) := [(5, [285, 286, 285, 285, 149, 0, 0, 287, 149, 288, 149, 149, 149, 0]), (3, [84, 85, 240, 0, 0, 0, 87, 241, 66, 90, 67, 91, 92, 75]), (2, [104, 243, 0, 0, 134, 244, 245, 107, 0, 246, 247, 190, 229, 275]), (2, [104, 243, 0, 0, 134, 244, 245, 107, 0, 246, 68, 190, 229, 275]), (8, [69, 278, 249, 0, 250, 248, 278, 278, 0, 278, 0, 251, 252, 278]), (12, [108, 70, 108, 71, 101, 0, 0, 253, 101, 74, 101, 101, 0, 103]), (6, [289, 0, 289, 289, 125, 289, 0, 0, 125, 257, 125, 125, 125, 256]), (10, [152, 283, 152, 0, 0, 258, 283, 283, 157, 283, 0, 72, 73, 283]), (4, [259, 260, 259, 259, 0, 0, 261, 262, 165, 263, 165, 0, 264, 184]), (11, [266, 267, 266, 266, 266, 0, 268, 269, 172, 270, 172, 0, 0, 211]), (1, [290, 0, 0, 272, 237, 272, 237, 272, 237, 0, 237, 237, 237, 272]), (5, [291, 286, 291, 291, 149, 0, 0, 292, 149, 288, 149, 149, 149, 0]), (5, [293, 286, 294, 293, 295, 0, 0, 296, 295, 288, 295, 295, 295, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(515, 15868), (6739, 9644), (579, 15804), (513, 15870), (7763, 8620), (6723, 9660), (4675, 11708), (9, 16374), (523, 15860), (611, 1292), (587, 15796), (611, 1420), (611, 1288), (521, 15862), (6731, 9652), (4683, 11700), (611, 9612), (8233, 8150), (8747, 7636), (643, 15676), (643, 15672), (8745, 7638), (8365, 8018), (619, 7444), (111, 7440), (619, 7572), (619, 15764), (5, 16378), (6165, 10218), (8357, 8026), (133, 16250), (7189, 9194)]
private def lf_1 : List (Nat × Nat) := [(6149, 10234), (4101, 12282), (8325, 8058), (8361, 8022), (7, 15864), (7, 16376), (71, 15800), (71, 16312), (8237, 7632), (8239, 7632), (71, 15672), (8749, 7632), (517, 15864), (8873, 7510), (105, 7958), (8875, 7508), (8365, 7504), (617, 7446), (8297, 7958), (7, 7448), (103, 7448), (71, 7448), (517, 7448), (245, 1802), (8373, 1866), (119, 1288), (119, 1800), (119, 7432), (119, 5384), (6231, 9640), (13, 15856), (6231, 10152)]
private def lf_2 : List (Nat × Nat) := [(8245, 1930), (6357, 10026), (6231, 9512), (141, 15664), (6231, 10024), (53, 10186), (6357, 1834), (6231, 1320), (8333, 7472), (181, 10058), (6231, 1832), (1029, 15354), (1031, 6424), (1127, 6424), (1095, 6424), (1157, 15226), (127, 1280), (1541, 6424), (9349, 7034), (1045, 9194), (3301, 794), (3175, 280), (11429, 858), (1173, 9066), (111, 1296), (3175, 792), (3175, 4376), (9365, 874), (3093, 9194), (5349, 2842), (5223, 2328), (111, 3344)]
private def lf_3 : List (Nat × Nat) := [(13477, 2906), (3221, 9066), (5223, 2840), (11413, 874), (2277, 1818), (619, 1300), (2151, 1304), (10405, 1882), (619, 1428), (2151, 1816), (2151, 5400), (619, 9620), (25, 16358), (29, 1280), (25, 15334), (2277, 1802), (10405, 1866), (2151, 1288), (2151, 1800), (6153, 10230), (2151, 5384), (6215, 9656), (6215, 10168), (10277, 1930), (6341, 10042), (6215, 9528), (6215, 10040), (2085, 10186), (6341, 1850), (6215, 1336), (2213, 10058), (6215, 1848)]
private def lf_4 : List (Nat × Nat) := [(4325, 3866), (619, 3348), (4199, 3352), (12453, 3930), (619, 3476), (4199, 3864), (619, 11668), (4325, 1818), (4199, 1304), (12453, 1882), (4199, 1816), (25, 14310), (4167, 11704), (4167, 12216), (4167, 11576), (15, 15856), (79, 15664), (12325, 1288), (525, 15856), (2061, 13808), (4109, 11760), (12301, 3568), (79, 15792), (4233, 12150), (4199, 1288), (4105, 12278), (12425, 3958), (2073, 14310), (2077, 1280), (4121, 12262), (10285, 5584), (107, 7956)]
private def lf_5 : List (Nat × Nat) := [(8365, 7506), (235, 7956), (8299, 7956), (13, 16370), (141, 16242), (8333, 8050), (7, 1288), (103, 1288), (71, 1288), (517, 1288), (1143, 264), (1037, 9186), (1033, 260), (1037, 15346), (1037, 15330), (1037, 13282), (7317, 9066), (15509, 874), (7253, 9130), (7191, 8552), (7191, 9064), (6173, 10210), (29, 16354), (539, 15844), (603, 15780), (157, 16226), (537, 15846), (4125, 12258), (8349, 8034), (2077, 14306), (2587, 13796), (2651, 13732)]
private def lf_6 : List (Nat × Nat) := [(2205, 14178), (2585, 13798), (10397, 5986), (7701, 8682), (8237, 8146), (133, 1288), (8325, 1288), (1037, 898), (1037, 962), (1037, 9154), (109, 8082), (8301, 8082), (6173, 1922), (6173, 1986), (6173, 10178), (107, 8084), (45, 8146), (555, 7636), (8779, 7604), (553, 7638), (109, 16274), (107, 16276), (45, 16338), (173, 16210), (41, 8150), (8771, 7484), (8771, 7480), (8771, 7612)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 77 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 77
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 0 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 0 8

private def g_s2 : Graph := extend g_s1 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 5 (extend g_s2 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 10 (extend g_s2 12 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 12 (extend g_s3 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 16 (extend g_s3 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 19 (extend g_s3 2 11) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 31 (extend g_s4 11 0) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 31 _ sub' cert_7
  · exact good_sound (a := 4325) (b := 3866) sub' (by decide)
  · exact good_sound (a := 619) (b := 3348) sub' (by decide)
  · exact good_sound (a := 4199) (b := 3352) sub' (by decide)
  · exact good_sound (a := 111) (b := 3344) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12453) (b := 3930) sub' (by decide)
  · exact good_sound (a := 619) (b := 3476) sub' (by decide)
  · exact good_sound (a := 111) (b := 3344) sub' (by decide)
  · exact good_sound (a := 4199) (b := 3864) sub' (by decide)
  · exact good_sound (a := 111) (b := 3344) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 619) (b := 11668) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 16378) sub' (by decide)
  · exact good_sound (a := 7) (b := 7448) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 12 _ sub' cert_4
  · exact good_sound (a := 103) (b := 7448) sub' (by decide)
  · exact good_sound (a := 71) (b := 7448) sub' (by decide)
  · exact good_sound (a := 133) (b := 16250) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 517) (b := 7448) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_5
  · exact sound deg 6 19 _ sub' cert_6
  · exact node_4 deg sub'
  · exact good_sound (a := 8325) (b := 8058) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 42 (extend g_s2 12 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 5 _ sub' cert_2
  · exact sound deg 2 10 _ sub' cert_3
  · exact good_sound (a := 619) (b := 7444) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 111) (b := 7440) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 619) (b := 7572) sub' (by decide)
  · exact good_sound (a := 111) (b := 7440) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_8
  · exact good_sound (a := 111) (b := 7440) sub' (by decide)
  · exact good_sound (a := 111) (b := 7440) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 619) (b := 15764) sub' (by decide)

private def g_s5 : Graph := extend g_s1 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 44 (extend g_s5 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 45 (extend g_s5 3 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 16374) sub' (by decide)
  · exact good_sound (a := 523) (b := 15860) sub' (by decide)
  · exact good_sound (a := 13) (b := 16370) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 587) (b := 15796) sub' (by decide)
  · exact good_sound (a := 141) (b := 16242) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_9
  · exact good_sound (a := 521) (b := 15862) sub' (by decide)
  · exact sound deg 6 45 _ sub' cert_10
  · exact good_sound (a := 6731) (b := 9652) sub' (by decide)
  · exact good_sound (a := 4683) (b := 11700) sub' (by decide)
  · exact good_sound (a := 8333) (b := 8050) sub' (by decide)

private def g_s6 : Graph := extend g_s1 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 54 (extend g_s6 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 55 (extend g_s6 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 56 (extend g_s6 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 64 (extend g_s6 3 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 16374) sub' (by decide)
  · exact good_sound (a := 523) (b := 15860) sub' (by decide)
  · exact good_sound (a := 13) (b := 16370) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 587) (b := 15796) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_11
  · exact sound deg 2 55 _ sub' cert_12
  · exact good_sound (a := 521) (b := 15862) sub' (by decide)
  · exact sound deg 6 56 _ sub' cert_13
  · exact good_sound (a := 6731) (b := 9652) sub' (by decide)
  · exact good_sound (a := 4683) (b := 11700) sub' (by decide)
  · exact sound deg 2 64 _ sub' cert_14

private def g_s7 : Graph := extend g_s1 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 66 (extend g_s7 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 67 (extend g_s7 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 75 (extend g_s7 3 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 16374) sub' (by decide)
  · exact good_sound (a := 523) (b := 15860) sub' (by decide)
  · exact good_sound (a := 13) (b := 16370) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 587) (b := 15796) sub' (by decide)
  · exact good_sound (a := 141) (b := 16242) sub' (by decide)
  · exact sound deg 2 66 _ sub' cert_15
  · exact good_sound (a := 521) (b := 15862) sub' (by decide)
  · exact sound deg 6 67 _ sub' cert_16
  · exact good_sound (a := 6731) (b := 9652) sub' (by decide)
  · exact good_sound (a := 4683) (b := 11700) sub' (by decide)
  · exact sound deg 2 75 _ sub' cert_17

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8365) (b := 8018) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 8365) (b := 8018) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 8365) (b := 8018) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 8365) (b := 8018) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8365) (b := 8018) sub' (by decide)
  · exact good_sound (a := 8365) (b := 8018) sub' (by decide)
  · exact good_sound (a := 8365) (b := 8018) sub' (by decide)
  · exact node_7 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 76 (extend g_0 0 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 515) (b := 15868) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6739) (b := 9644) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 579) (b := 15804) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact node_1 deg sub'
  · exact good_sound (a := 513) (b := 15870) sub' (by decide)
  · exact good_sound (a := 7763) (b := 8620) sub' (by decide)
  · exact good_sound (a := 6723) (b := 9660) sub' (by decide)
  · exact good_sound (a := 4675) (b := 11708) sub' (by decide)
  · exact sound deg 2 76 _ sub' cert_18

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29801

theorem PEqualNP.Outside.L_lib_29801 : let N : List (List ℕ) := [[2, 3], [2, 9], [3, 8], [4, 5], [5, 11], [6, 13], [1, 7], [1, 2], [3, 10], [0, 2], [3, 4], [5, 12], [5, 6], [6, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29801.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
