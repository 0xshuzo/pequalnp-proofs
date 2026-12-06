import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30327

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 11], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [0, 2], [0, 12], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 9 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [101, 0, 0, 101, 101, 101, 101, 0, 1, 101, 101, 3, 49]), (8, [102, 103, 0, 104, 105, 106, 107, 108, 0, 0, 2, 109, 110]), (10, [0, 111, 0, 112, 113, 114, 115, 116, 117, 118, 0, 119, 120]), (6, [121, 4, 0, 121, 121, 121, 0, 0, 22, 121, 121, 24, 42]), (8, [5, 103, 0, 6, 7, 106, 122, 123, 0, 0, 8, 109, 110]), (2, [0, 124, 0, 125, 126, 127, 128, 129, 130, 131, 131, 0, 132]), (12, [0, 0, 133, 134, 135, 136, 137, 138, 134, 133, 133, 133, 0]), (12, [0, 0, 139, 134, 140, 140, 141, 142, 140, 139, 139, 139, 0]), (10, [0, 111, 0, 9, 12, 114, 143, 144, 117, 118, 0, 119, 120]), (0, [0, 0, 145, 0, 146, 147, 148, 149, 10, 150, 150, 151, 152]), (1, [11, 0, 0, 153, 153, 153, 153, 153, 0, 153, 153, 153, 153]), (12, [0, 0, 154, 155, 155, 155, 155, 155, 154, 155, 155, 155, 0]), (12, [0, 0, 13, 156, 157, 157, 157, 157, 158, 157, 157, 157, 0]), (1, [154, 0, 0, 154, 154, 154, 154, 154, 0, 154, 154, 14, 18]), (2, [0, 159, 0, 160, 161, 162, 163, 164, 165, 15, 166, 0, 167]), (3, [168, 0, 168, 0, 0, 16, 169, 170, 168, 171, 171, 172, 172]), (4, [173, 174, 0, 175, 0, 0, 17, 176, 177, 178, 178, 174, 174]), (5, [179, 0, 179, 180, 181, 0, 0, 182, 179, 181, 181, 183, 183]), (2, [0, 159, 0, 184, 185, 186, 187, 188, 165, 19, 166, 0, 189]), (3, [168, 0, 168, 0, 0, 20, 190, 191, 168, 171, 171, 192, 172]), (4, [173, 193, 0, 175, 0, 0, 21, 176, 177, 178, 178, 174, 193]), (5, [179, 0, 179, 180, 181, 0, 0, 194, 179, 181, 181, 195, 183]), (8, [196, 103, 0, 197, 198, 106, 199, 123, 0, 0, 23, 109, 110]), (10, [0, 111, 0, 200, 201, 114, 202, 144, 117, 118, 0, 119, 120]), (8, [25, 103, 0, 26, 27, 106, 203, 123, 0, 0, 28, 109, 110]), (2, [0, 204, 0, 125, 126, 127, 128, 129, 130, 131, 131, 0, 205]), (12, [0, 0, 133, 134, 135, 136, 137, 138, 134, 133, 133, 133, 0]), (12, [0, 0, 139, 134, 140, 140, 141, 142, 140, 139, 139, 139, 0]), (10, [0, 111, 0, 29, 32, 114, 206, 144, 117, 118, 0, 119, 120]), (0, [0, 0, 145, 0, 146, 147, 148, 149, 30, 150, 150, 151, 152]), (1, [31, 0, 0, 153, 153, 153, 153, 153, 0, 153, 153, 153, 153]), (12, [0, 0, 154, 155, 155, 155, 155, 155, 154, 155, 155, 155, 0])]
private def br_1 : List (Nat × List Nat) := [(12, [0, 0, 33, 156, 157, 157, 157, 157, 158, 157, 157, 157, 0]), (1, [154, 0, 0, 154, 154, 154, 154, 154, 0, 154, 154, 34, 38]), (2, [0, 159, 0, 160, 161, 162, 163, 164, 165, 35, 166, 0, 167]), (3, [168, 0, 168, 0, 0, 36, 169, 170, 168, 171, 171, 172, 172]), (4, [173, 174, 0, 175, 0, 0, 37, 176, 177, 178, 178, 174, 174]), (5, [179, 0, 179, 180, 181, 0, 0, 182, 179, 181, 181, 207, 207]), (2, [0, 159, 0, 184, 185, 186, 187, 164, 165, 39, 166, 0, 189]), (3, [168, 0, 168, 0, 0, 40, 190, 170, 168, 171, 171, 192, 172]), (4, [173, 193, 0, 175, 0, 0, 41, 176, 177, 178, 178, 174, 193]), (5, [179, 0, 179, 180, 181, 0, 0, 182, 179, 181, 181, 195, 207]), (8, [43, 103, 0, 44, 45, 106, 203, 123, 0, 0, 46, 109, 110]), (2, [0, 208, 0, 125, 126, 127, 128, 129, 130, 131, 131, 0, 132]), (11, [0, 209, 210, 211, 212, 213, 214, 215, 210, 216, 217, 0, 0]), (11, [0, 209, 210, 211, 218, 218, 219, 215, 210, 220, 217, 0, 0]), (10, [0, 111, 0, 47, 48, 114, 206, 144, 117, 118, 0, 119, 120]), (11, [0, 209, 210, 221, 221, 221, 221, 221, 210, 221, 221, 0, 0]), (11, [0, 209, 210, 221, 222, 222, 222, 222, 210, 222, 222, 0, 0]), (6, [121, 50, 0, 121, 121, 121, 0, 0, 67, 121, 121, 69, 84]), (8, [51, 103, 0, 52, 53, 106, 122, 123, 0, 0, 54, 109, 110]), (11, [0, 223, 224, 225, 226, 227, 228, 229, 230, 224, 224, 0, 0]), (12, [0, 0, 133, 231, 135, 136, 137, 138, 231, 133, 133, 133, 0]), (12, [0, 0, 139, 231, 232, 232, 141, 142, 232, 139, 139, 139, 0]), (10, [0, 111, 0, 55, 58, 114, 143, 144, 117, 118, 0, 119, 120]), (0, [0, 0, 145, 0, 146, 147, 148, 149, 56, 150, 150, 151, 152]), (1, [57, 0, 0, 233, 233, 233, 233, 233, 0, 233, 233, 153, 233]), (12, [0, 0, 154, 234, 234, 234, 234, 234, 154, 234, 234, 155, 0]), (12, [0, 0, 59, 235, 236, 236, 236, 236, 237, 236, 236, 157, 0]), (1, [154, 0, 0, 154, 154, 154, 154, 154, 0, 154, 154, 60, 64]), (2, [0, 238, 0, 160, 161, 162, 163, 164, 165, 61, 166, 0, 167]), (3, [168, 0, 168, 0, 0, 62, 169, 170, 168, 171, 171, 172, 172]), (4, [173, 174, 0, 175, 0, 0, 63, 176, 177, 178, 178, 174, 174]), (5, [179, 0, 179, 180, 181, 0, 0, 182, 179, 181, 181, 183, 183])]
private def br_2 : List (Nat × List Nat) := [(3, [239, 0, 239, 0, 0, 65, 190, 191, 239, 171, 171, 192, 172]), (4, [173, 193, 0, 175, 0, 0, 66, 240, 177, 178, 178, 174, 193]), (5, [241, 0, 241, 180, 181, 0, 0, 194, 241, 181, 181, 195, 183]), (8, [196, 103, 0, 197, 198, 106, 199, 123, 0, 0, 68, 109, 110]), (10, [0, 111, 0, 200, 201, 114, 202, 144, 117, 118, 0, 119, 120]), (8, [70, 103, 0, 71, 72, 106, 203, 123, 0, 0, 73, 109, 110]), (2, [0, 204, 0, 125, 126, 127, 128, 129, 130, 131, 131, 0, 205]), (11, [0, 242, 230, 243, 212, 213, 214, 244, 230, 216, 245, 0, 0]), (11, [0, 242, 230, 243, 246, 246, 219, 247, 230, 220, 245, 0, 0]), (10, [0, 111, 0, 74, 77, 114, 206, 144, 117, 118, 0, 119, 120]), (0, [0, 0, 145, 0, 146, 147, 148, 149, 75, 150, 150, 151, 152]), (1, [76, 0, 0, 153, 153, 153, 153, 153, 0, 153, 153, 153, 153]), (11, [0, 242, 248, 249, 249, 249, 249, 250, 248, 249, 249, 0, 0]), (11, [0, 242, 230, 251, 252, 252, 252, 78, 230, 252, 252, 0, 0]), (12, [0, 0, 79, 156, 157, 157, 157, 157, 237, 157, 157, 157, 0]), (1, [250, 0, 0, 250, 250, 250, 154, 154, 0, 250, 250, 80, 253]), (2, [0, 159, 0, 254, 255, 256, 257, 164, 165, 81, 166, 0, 167]), (3, [168, 0, 168, 0, 0, 82, 258, 170, 168, 259, 259, 260, 261]), (4, [262, 176, 0, 175, 0, 0, 83, 176, 177, 178, 178, 176, 176]), (5, [179, 0, 179, 180, 181, 0, 0, 182, 179, 181, 181, 207, 263]), (8, [85, 103, 0, 86, 87, 106, 203, 123, 0, 0, 88, 109, 110]), (11, [0, 264, 224, 225, 226, 227, 228, 229, 230, 224, 224, 0, 0]), (12, [0, 0, 133, 265, 135, 136, 137, 138, 265, 133, 133, 133, 0]), (12, [0, 0, 139, 231, 266, 266, 141, 142, 266, 139, 139, 139, 0]), (10, [0, 111, 0, 89, 92, 114, 206, 144, 117, 118, 0, 119, 120]), (0, [0, 0, 145, 0, 146, 147, 148, 149, 90, 150, 150, 151, 152]), (1, [91, 0, 0, 233, 233, 233, 233, 233, 0, 233, 233, 153, 233]), (12, [0, 0, 154, 234, 234, 234, 234, 234, 154, 234, 234, 155, 0]), (12, [0, 0, 93, 235, 236, 236, 236, 236, 267, 236, 236, 157, 0]), (1, [154, 0, 0, 154, 154, 154, 154, 154, 0, 154, 154, 94, 98]), (2, [0, 238, 0, 160, 161, 162, 163, 164, 165, 95, 166, 0, 167]), (3, [168, 0, 168, 0, 0, 96, 169, 170, 168, 171, 171, 172, 172])]
private def br_3 : List (Nat × List Nat) := [(4, [173, 174, 0, 175, 0, 0, 97, 176, 177, 178, 178, 174, 174]), (5, [179, 0, 179, 180, 181, 0, 0, 182, 179, 181, 181, 207, 207]), (3, [239, 0, 239, 0, 0, 99, 190, 191, 239, 171, 171, 192, 172]), (4, [173, 193, 0, 175, 0, 0, 100, 240, 177, 178, 178, 174, 193]), (5, [241, 0, 241, 180, 181, 0, 0, 194, 241, 181, 181, 195, 207])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(6406, 1785), (505, 7686), (258, 7933), (504, 7687), (496, 7695), (290, 7709), (448, 7743), (384, 7807), (6402, 1789), (4354, 3837), (1282, 6909), (1528, 6663), (1520, 6671), (1314, 6685), (1472, 6719), (1408, 6783), (1280, 6911), (263, 1536), (7426, 765), (5378, 2813), (6406, 1657), (322, 7709), (386, 7805), (2553, 1542), (259, 1788), (259, 1780), (259, 1764), (259, 1732), (259, 1668), (260, 7929), (259, 1540), (2553, 5638)]
private def lf_1 : List (Nat × Nat) := [(266, 7684), (6648, 1543), (266, 7924), (266, 7908), (266, 7876), (266, 7812), (306, 7684), (6640, 1551), (306, 7876), (306, 7812), (1346, 6685), (1410, 6781), (1290, 6661), (1290, 6901), (1290, 6885), (1290, 6853), (1290, 6789), (6406, 1537), (1290, 6657), (1290, 4609), (261, 7930), (6404, 1787), (261, 7928), (263, 7928), (263, 7920), (7664, 527), (262, 7929), (284, 7683), (276, 7691), (356, 7691), (324, 7739), (388, 7803)]
private def lf_2 : List (Nat × Nat) := [(260, 7931), (1284, 6907), (4356, 3835), (269, 7922), (333, 7730), (397, 7794), (6404, 1545), (1330, 6669), (6404, 1561), (365, 7698), (263, 1560), (365, 7826), (1296, 6895), (263, 1552), (301, 7890), (263, 1592), (263, 1584), (429, 7762), (1362, 6701), (284, 5635), (276, 5643), (356, 5643), (324, 5691), (388, 5755), (4356, 3833), (333, 5682), (397, 5746), (2317, 5874), (365, 5650), (429, 5714), (2349, 5842), (377, 7686)]
private def lf_3 : List (Nat × Nat) := [(376, 7687), (368, 7695), (320, 7743), (1400, 6663), (1392, 6671), (1344, 6719), (450, 7709), (2425, 1542), (2425, 5638), (1474, 6685), (1490, 6701), (4473, 1542), (2310, 5753), (2308, 5753), (2552, 1543), (266, 3828), (266, 3812), (266, 3780), (2436, 5753), (266, 3588), (3332, 4729), (2544, 1551), (306, 3780), (306, 3588), (263, 3832), (263, 3824), (4601, 3590), (259, 3588), (259, 3836), (259, 3828), (259, 3812), (259, 3780)]
private def lf_4 : List (Nat × Nat) := [(259, 3716), (2308, 5881), (4600, 3591), (4592, 3599), (261, 5882), (261, 5880), (263, 5880), (263, 5872), (5616, 2575), (262, 5881), (269, 5874), (365, 5778), (301, 5842), (2310, 5881), (2424, 1543), (266, 3716), (3332, 4857), (2416, 1551), (306, 3716), (2308, 5883), (261, 3704), (2436, 1595), (263, 3704), (263, 3696), (2436, 5691), (284, 7811), (276, 7819), (356, 7819), (324, 7867), (333, 7858), (2436, 1545), (1330, 6797)]
private def lf_5 : List (Nat × Nat) := [(4365, 3826), (2436, 1561), (4397, 3794), (4473, 3590), (4472, 3591), (4464, 3599), (5488, 2575)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 101 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 101
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 7 8) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 7 11

private def g_s2 : Graph := extend g_s1 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s2 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_s2 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 7 (extend g_s2 8 4) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 9 (extend g_s3 10 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 13 (extend g_s4 12 2) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 13 _ sub' cert_5
  · exact good_sound (a := 263) (b := 7928) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 7664) (b := 527) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact absurd rfl hne

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 9 _ sub' cert_4
  · exact node_4 deg sub'
  · exact good_sound (a := 1314) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1346) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1410) (b := 6781) sub' (by decide)
  · exact good_sound (a := 1280) (b := 6911) sub' (by decide)
  · exact good_sound (a := 263) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7426) (b := 765) sub' (by decide)
  · exact good_sound (a := 5378) (b := 2813) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 5 _ sub' cert_1
  · exact good_sound (a := 258) (b := 7933) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 6 _ sub' cert_2
  · exact sound deg 2 7 _ sub' cert_3
  · exact good_sound (a := 290) (b := 7709) sub' (by decide)
  · exact good_sound (a := 322) (b := 7709) sub' (by decide)
  · exact good_sound (a := 386) (b := 7805) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 6402) (b := 1789) sub' (by decide)
  · exact good_sound (a := 4354) (b := 3837) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 22 (extend g_s1 6 8) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s1 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 25 (extend g_s5 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 26 (extend g_s5 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 27 (extend g_s5 8 4) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 29 (extend g_s6 10 3) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 33 (extend g_s7 12 2) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 33 _ sub' cert_11
  · exact good_sound (a := 263) (b := 7928) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 7664) (b := 527) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact absurd rfl hne

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 29 _ sub' cert_10
  · exact node_7 deg sub'
  · exact good_sound (a := 1314) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1474) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1410) (b := 6781) sub' (by decide)
  · exact good_sound (a := 1280) (b := 6911) sub' (by decide)
  · exact good_sound (a := 263) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7426) (b := 765) sub' (by decide)
  · exact good_sound (a := 5378) (b := 2813) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 25 _ sub' cert_7
  · exact good_sound (a := 258) (b := 7933) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 26 _ sub' cert_8
  · exact sound deg 2 27 _ sub' cert_9
  · exact good_sound (a := 290) (b := 7709) sub' (by decide)
  · exact good_sound (a := 450) (b := 7709) sub' (by decide)
  · exact good_sound (a := 386) (b := 7805) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 6402) (b := 1789) sub' (by decide)
  · exact good_sound (a := 4354) (b := 3837) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 42 (extend g_s1 6 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 22 _ sub' cert_6
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 4 42 _ sub' cert_12

private def g_s8 : Graph := extend g_0 7 12

private def g_s9 : Graph := extend g_s8 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 51 (extend g_s9 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 52 (extend g_s9 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 53 (extend g_s9 8 4) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 55 (extend g_s10 10 3) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 59 (extend g_s11 12 2) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 59 _ sub' cert_17
  · exact good_sound (a := 263) (b := 5880) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 5616) (b := 2575) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact absurd rfl hne

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 55 _ sub' cert_16
  · exact node_11 deg sub'
  · exact good_sound (a := 1314) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1346) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1410) (b := 6781) sub' (by decide)
  · exact good_sound (a := 1280) (b := 6911) sub' (by decide)
  · exact good_sound (a := 263) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7426) (b := 765) sub' (by decide)
  · exact good_sound (a := 5378) (b := 2813) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 51 _ sub' cert_13
  · exact good_sound (a := 258) (b := 7933) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 52 _ sub' cert_14
  · exact sound deg 2 53 _ sub' cert_15
  · exact good_sound (a := 290) (b := 7709) sub' (by decide)
  · exact good_sound (a := 322) (b := 7709) sub' (by decide)
  · exact good_sound (a := 386) (b := 7805) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 6402) (b := 1789) sub' (by decide)
  · exact good_sound (a := 4354) (b := 3837) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 67 (extend g_s8 6 8) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s8 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 70 (extend g_s12 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 71 (extend g_s12 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 72 (extend g_s12 8 4) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 4 74 (extend g_s13 10 3) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 10 4

private def g_s15 : Graph := extend g_s14 11 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 79 (extend g_s15 12 2) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 79 _ sub' cert_23
  · exact good_sound (a := 263) (b := 7928) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 5616) (b := 2575) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact absurd rfl hne

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2310) (b := 5881) sub' (by decide)
  · exact good_sound (a := 2308) (b := 5881) sub' (by decide)
  · exact good_sound (a := 263) (b := 3704) sub' (by decide)
  · exact good_sound (a := 263) (b := 3696) sub' (by decide)
  · exact good_sound (a := 263) (b := 3696) sub' (by decide)
  · exact good_sound (a := 263) (b := 3696) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 2308) (b := 5881) sub' (by decide)
  · exact good_sound (a := 263) (b := 3696) sub' (by decide)
  · exact good_sound (a := 263) (b := 3696) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 74 _ sub' cert_22
  · exact node_14 deg sub'
  · exact good_sound (a := 1314) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1474) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1410) (b := 6781) sub' (by decide)
  · exact good_sound (a := 1280) (b := 6911) sub' (by decide)
  · exact good_sound (a := 263) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7426) (b := 765) sub' (by decide)
  · exact good_sound (a := 5378) (b := 2813) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 70 _ sub' cert_19
  · exact good_sound (a := 258) (b := 7933) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 71 _ sub' cert_20
  · exact sound deg 2 72 _ sub' cert_21
  · exact good_sound (a := 290) (b := 7709) sub' (by decide)
  · exact good_sound (a := 450) (b := 7709) sub' (by decide)
  · exact good_sound (a := 386) (b := 7805) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 6402) (b := 1789) sub' (by decide)
  · exact good_sound (a := 4354) (b := 3837) sub' (by decide)

private def g_s16 : Graph := extend g_s8 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 85 (extend g_s16 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 86 (extend g_s16 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 87 (extend g_s16 8 4) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 4 89 (extend g_s17 10 3) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 6 93 (extend g_s18 12 2) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 93 _ sub' cert_28
  · exact good_sound (a := 263) (b := 5880) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 5488) (b := 2575) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 5872) sub' (by decide)
  · exact good_sound (a := 263) (b := 7920) sub' (by decide)
  · exact absurd rfl hne

private theorem node_17 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 89 _ sub' cert_27
  · exact node_18 deg sub'
  · exact good_sound (a := 1314) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1474) (b := 6685) sub' (by decide)
  · exact good_sound (a := 1410) (b := 6781) sub' (by decide)
  · exact good_sound (a := 1280) (b := 6911) sub' (by decide)
  · exact good_sound (a := 263) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7426) (b := 765) sub' (by decide)
  · exact good_sound (a := 5378) (b := 2813) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 85 _ sub' cert_24
  · exact good_sound (a := 258) (b := 7933) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 86 _ sub' cert_25
  · exact sound deg 2 87 _ sub' cert_26
  · exact good_sound (a := 290) (b := 7709) sub' (by decide)
  · exact good_sound (a := 450) (b := 7709) sub' (by decide)
  · exact good_sound (a := 386) (b := 7805) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_17 deg sub'
  · exact good_sound (a := 6402) (b := 1789) sub' (by decide)
  · exact good_sound (a := 4354) (b := 3837) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 67 _ sub' cert_18
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1657) sub' (by decide)
  · exact node_12 deg sub'
  · exact node_16 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6406) (b := 1785) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6406) (b := 1785) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1785) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1785) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1785) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 6406) (b := 1785) sub' (by decide)
  · exact good_sound (a := 6406) (b := 1785) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_8 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30327

theorem PEqualNP.Outside.L_lib_30327 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 11], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [0, 2], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30327.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
