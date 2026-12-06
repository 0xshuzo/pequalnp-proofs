import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30099

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [6, 10], [3, 8], [4, 9], [11, 13], [1, 10], [2, 10], [2, 3], [3, 4], [4, 13], [2, 7], [0, 13], [0, 1], [0, 12]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 13 ∧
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
  a.testBit 10 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [1, 82, 0, 83, 56, 57, 0, 84, 65, 85, 0, 66, 82, 82]), (8, [2, 86, 87, 0, 0, 88, 86, 89, 0, 90, 87, 46, 86, 86]), (2, [3, 91, 0, 0, 18, 92, 91, 93, 0, 94, 95, 33, 91, 91]), (1, [4, 0, 9, 96, 97, 14, 0, 98, 99, 100, 0, 101, 102, 102]), (9, [103, 5, 104, 104, 0, 105, 106, 107, 108, 0, 104, 109, 8, 0]), (11, [0, 6, 110, 110, 110, 111, 112, 113, 114, 115, 110, 0, 7, 0]), (5, [116, 0, 117, 118, 119, 0, 120, 121, 122, 123, 0, 124, 116, 116]), (5, [125, 0, 126, 127, 119, 0, 128, 129, 130, 131, 0, 124, 132, 125]), (12, [0, 0, 133, 134, 135, 136, 137, 138, 139, 140, 133, 141, 0, 142]), (9, [103, 10, 104, 104, 0, 105, 143, 107, 108, 0, 104, 109, 13, 0]), (11, [0, 11, 110, 110, 110, 111, 144, 113, 114, 115, 110, 0, 12, 0]), (5, [116, 0, 117, 118, 119, 0, 120, 121, 122, 123, 0, 124, 116, 116]), (5, [125, 0, 126, 127, 119, 0, 128, 129, 130, 131, 0, 124, 132, 125]), (12, [0, 0, 133, 134, 135, 136, 145, 138, 139, 140, 133, 141, 0, 142]), (0, [0, 0, 146, 147, 148, 0, 149, 150, 151, 152, 146, 153, 15, 17]), (9, [103, 154, 104, 104, 0, 105, 106, 107, 108, 0, 104, 109, 16, 0]), (12, [0, 0, 133, 134, 135, 136, 137, 138, 139, 140, 133, 141, 0, 142]), (9, [103, 154, 104, 104, 0, 105, 106, 107, 108, 0, 104, 109, 155, 0]), (1, [19, 0, 24, 156, 157, 29, 0, 158, 159, 160, 0, 161, 162, 162]), (9, [103, 20, 104, 104, 0, 105, 106, 107, 108, 0, 104, 109, 23, 0]), (11, [0, 21, 110, 110, 110, 111, 112, 113, 114, 115, 110, 0, 22, 0]), (5, [116, 0, 117, 163, 119, 0, 120, 164, 122, 123, 0, 124, 116, 116]), (5, [125, 0, 126, 165, 119, 0, 128, 166, 130, 131, 0, 124, 132, 125]), (12, [0, 0, 133, 133, 167, 136, 137, 168, 169, 170, 133, 171, 0, 172]), (9, [103, 25, 104, 104, 0, 105, 143, 107, 108, 0, 104, 109, 28, 0]), (11, [0, 26, 110, 110, 110, 111, 144, 113, 114, 115, 110, 0, 27, 0]), (5, [116, 0, 117, 163, 119, 0, 120, 164, 122, 123, 0, 124, 116, 116]), (5, [125, 0, 126, 165, 119, 0, 128, 166, 130, 131, 0, 124, 132, 125]), (12, [0, 0, 133, 133, 167, 136, 145, 168, 169, 170, 133, 171, 0, 172]), (0, [0, 0, 147, 147, 147, 0, 173, 174, 175, 176, 147, 147, 30, 32]), (9, [103, 154, 104, 104, 0, 105, 106, 107, 108, 0, 104, 109, 31, 0]), (12, [0, 0, 133, 133, 167, 136, 137, 168, 169, 170, 133, 171, 0, 172])]
private def br_1 : List (Nat × List Nat) := [(9, [103, 154, 104, 104, 0, 105, 106, 107, 108, 0, 104, 109, 155, 0]), (1, [34, 0, 38, 177, 157, 42, 0, 178, 179, 160, 0, 161, 162, 162]), (4, [180, 35, 181, 181, 0, 182, 183, 184, 185, 186, 181, 0, 37, 0]), (5, [187, 0, 188, 189, 36, 0, 190, 191, 192, 193, 0, 194, 187, 187]), (9, [103, 119, 195, 195, 0, 105, 196, 197, 198, 0, 195, 109, 199, 0]), (12, [0, 0, 200, 200, 200, 201, 202, 203, 204, 170, 200, 171, 0, 172]), (4, [180, 39, 181, 181, 0, 182, 205, 184, 185, 186, 181, 0, 41, 0]), (5, [187, 0, 188, 189, 40, 0, 190, 191, 192, 193, 0, 194, 187, 187]), (9, [103, 119, 195, 195, 0, 105, 206, 197, 198, 0, 195, 109, 199, 0]), (12, [0, 0, 200, 200, 200, 201, 207, 203, 204, 170, 200, 171, 0, 172]), (0, [0, 0, 147, 147, 147, 0, 173, 174, 175, 176, 147, 147, 43, 45]), (4, [180, 208, 181, 181, 0, 182, 183, 184, 185, 186, 181, 0, 44, 0]), (12, [0, 0, 200, 200, 200, 201, 202, 203, 204, 170, 200, 171, 0, 172]), (4, [180, 208, 181, 181, 0, 182, 183, 184, 185, 186, 181, 0, 209, 0]), (4, [210, 47, 181, 181, 0, 182, 49, 184, 185, 186, 181, 0, 50, 0]), (5, [187, 0, 188, 189, 48, 0, 190, 191, 211, 193, 0, 194, 187, 187]), (9, [103, 119, 195, 195, 0, 105, 206, 197, 198, 0, 195, 109, 199, 0]), (1, [183, 0, 205, 212, 213, 183, 0, 214, 215, 216, 0, 217, 183, 183]), (5, [218, 0, 219, 220, 51, 0, 221, 222, 223, 224, 0, 225, 52, 218]), (9, [103, 119, 195, 195, 0, 105, 206, 197, 198, 0, 195, 109, 199, 0]), (9, [103, 132, 104, 104, 0, 105, 226, 107, 108, 0, 104, 109, 53, 0]), (11, [0, 116, 110, 110, 110, 111, 227, 113, 114, 115, 110, 0, 54, 0]), (12, [0, 0, 200, 200, 200, 228, 55, 229, 230, 170, 200, 231, 0, 172]), (1, [232, 0, 207, 233, 234, 232, 0, 235, 236, 160, 0, 237, 162, 162]), (8, [238, 86, 239, 0, 0, 240, 86, 241, 0, 90, 239, 242, 86, 86]), (0, [0, 0, 243, 243, 243, 0, 58, 244, 245, 246, 243, 243, 60, 64]), (9, [103, 247, 104, 104, 0, 248, 59, 107, 108, 0, 104, 109, 249, 0]), (1, [106, 0, 143, 233, 196, 173, 0, 235, 250, 160, 0, 251, 162, 162]), (9, [103, 154, 104, 104, 0, 252, 253, 107, 108, 0, 104, 109, 61, 0]), (11, [0, 254, 110, 110, 110, 255, 256, 113, 114, 115, 110, 0, 62, 0]), (5, [125, 0, 257, 127, 199, 0, 128, 129, 258, 131, 0, 259, 63, 125]), (12, [0, 0, 231, 231, 231, 228, 260, 229, 230, 170, 231, 231, 0, 172])]
private def br_2 : List (Nat × List Nat) := [(9, [103, 154, 104, 104, 0, 252, 253, 107, 108, 0, 104, 109, 155, 0]), (2, [261, 91, 0, 0, 262, 263, 91, 264, 0, 94, 265, 266, 91, 91]), (8, [267, 86, 268, 0, 0, 269, 86, 270, 0, 90, 268, 67, 86, 86]), (4, [271, 68, 272, 272, 0, 273, 70, 274, 275, 276, 272, 0, 71, 0]), (5, [187, 0, 188, 189, 69, 0, 277, 191, 211, 193, 0, 194, 187, 187]), (9, [278, 119, 195, 195, 0, 279, 206, 197, 198, 0, 195, 109, 199, 0]), (1, [183, 0, 205, 212, 213, 183, 0, 214, 215, 216, 0, 217, 183, 183]), (2, [280, 91, 0, 0, 72, 281, 91, 282, 0, 94, 283, 77, 91, 91]), (12, [0, 0, 284, 284, 284, 285, 73, 286, 287, 170, 284, 74, 0, 172]), (1, [202, 0, 207, 156, 213, 202, 0, 158, 236, 160, 0, 237, 162, 162]), (9, [288, 289, 290, 290, 0, 279, 291, 292, 293, 0, 290, 109, 75, 0]), (5, [218, 0, 219, 294, 199, 0, 295, 296, 223, 224, 0, 225, 76, 218]), (11, [0, 116, 297, 297, 297, 298, 227, 299, 300, 301, 297, 0, 302, 0]), (12, [0, 0, 284, 284, 284, 285, 78, 286, 287, 170, 284, 79, 0, 172]), (1, [202, 0, 207, 233, 213, 202, 0, 235, 236, 160, 0, 237, 162, 162]), (9, [288, 289, 290, 290, 0, 279, 291, 292, 293, 0, 290, 109, 80, 0]), (5, [218, 0, 219, 220, 199, 0, 295, 222, 223, 224, 0, 225, 81, 218]), (11, [0, 116, 303, 297, 297, 298, 227, 299, 300, 301, 303, 0, 302, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(3133, 12354), (3381, 12874), (3381, 13002), (3133, 12866), (3257, 12614), (1284, 12387), (1316, 12355), (1412, 12387), (3257, 13126), (3257, 12358), (1060, 12355), (1156, 12387), (3257, 12870), (1028, 12387), (1061, 14874), (1061, 14354), (1061, 15002), (1061, 15130), (1061, 14866), (1061, 14338), (1061, 12290), (1705, 14678), (1548, 12387), (1580, 12355), (1612, 12323), (1676, 12387), (1804, 12387), (3753, 12630), (3100, 12387), (3132, 12355), (3164, 12323), (3228, 12387)]
private def lf_1 : List (Nat × Nat) := [(3356, 12387), (3612, 12387), (3102, 12321), (3226, 12581), (3350, 12841), (1550, 14385), (3102, 12385), (3350, 12969), (3102, 12577), (3102, 12833), (1550, 14369), (7198, 8225), (7322, 8485), (7446, 8745), (7198, 8289), (7446, 8873), (7198, 8481), (7198, 8737), (1550, 12321), (5644, 8291), (1031, 14872), (1031, 14352), (5676, 8259), (5708, 8227), (1031, 15000), (1031, 15128), (1031, 14864), (1031, 14336), (1031, 12288), (1736, 14647), (3288, 12583), (5832, 10551)]
private def lf_2 : List (Nat × Nat) := [(1029, 12322), (3101, 12322), (3093, 12322), (1093, 12322), (1157, 12322), (1285, 12322), (3605, 12322), (3077, 12322), (1550, 12289), (5646, 8193), (3125, 12810), (1317, 14354), (3125, 12938), (3125, 13066), (3133, 12802), (1317, 14338), (3133, 12290), (3094, 12841), (3094, 12969), (7190, 8745), (7190, 8873), (1287, 14352), (5772, 8291), (5900, 8291), (3103, 12800), (1287, 14336), (3103, 12288), (3165, 12322), (3229, 12322), (3357, 12322), (3613, 12322), (1317, 14874)]
private def lf_3 : List (Nat × Nat) := [(1317, 15002), (3109, 13082), (1209, 14406), (1052, 12387), (1084, 12355), (1116, 12323), (1180, 12387), (1308, 12387), (1564, 12387), (1054, 12321), (1178, 14629), (1302, 12841), (1054, 12385), (1302, 12969), (1054, 12577), (1054, 12833), (1054, 14369), (1548, 14451), (1612, 14387), (1676, 14451), (1804, 14451), (5646, 10289), (5148, 8291), (5180, 8259), (5212, 8227), (5276, 8291), (5404, 8291), (1240, 14631), (1612, 14385), (5336, 10535), (1054, 12289), (5150, 8193)]
private def lf_4 : List (Nat × Nat) := [(1209, 14662), (1054, 14625), (1364, 12843), (3365, 12306), (1364, 12971), (1116, 14627), (1116, 12835), (1116, 14371), (5150, 8225), (5274, 10533), (5398, 8745), (5150, 8289), (5398, 8873), (5150, 10529), (5150, 8737), (5150, 10273), (1612, 12321), (3164, 12321), (3103, 12320), (7324, 8291), (7452, 8291), (7196, 8291), (7260, 8227), (3381, 12810), (5708, 10291), (3381, 12938), (5212, 10531), (5212, 10275), (1317, 14418), (1284, 14451), (1316, 14419), (1412, 14451)]
private def lf_5 : List (Nat × Nat) := [(3365, 12370), (3101, 12386), (3229, 12386), (3357, 12386), (3613, 12386), (1674, 14677), (1704, 14679), (5770, 10581), (1612, 14643), (1612, 14371), (1580, 12289), (1612, 12289), (3102, 12289), (3132, 12289), (3164, 12289), (5770, 10549), (5646, 10545), (5646, 10273), (3103, 12384), (1061, 15194), (3125, 13130), (1060, 15195), (1156, 15227), (1028, 15227), (3109, 13146), (1317, 14402), (1284, 14435), (1316, 14403), (1412, 14435), (1085, 14402), (1052, 14435), (1084, 14403)]
private def lf_6 : List (Nat × Nat) := [(1180, 14435), (1308, 14435), (1564, 14435), (1054, 14433), (1581, 14402), (1580, 14403), (1061, 14402), (1060, 14403), (1156, 14435), (1028, 14435), (5148, 10339), (5180, 10307), (5276, 10339), (5404, 10339), (1551, 14336), (1550, 14336), (1548, 14435), (1612, 14336), (1676, 14435), (1804, 14435), (5142, 8745), (5150, 10337), (5142, 8873), (3100, 12321), (7848, 8535), (3228, 12321), (3356, 12321), (3612, 12321), (7816, 8567), (3076, 12321)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 82 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 82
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

private def g_s1 : Graph := extend g_0 6 0

private def g_s2 : Graph := extend g_s1 8 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 18 (extend g_s2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 33 (extend g_s2 2 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 3 _ sub' cert_0
  · exact good_sound (a := 3257) (b := 12358) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 18 _ sub' cert_1
  · exact good_sound (a := 1060) (b := 12355) sub' (by decide)
  · exact good_sound (a := 3257) (b := 12358) sub' (by decide)
  · exact good_sound (a := 1156) (b := 12387) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3257) (b := 12870) sub' (by decide)
  · exact good_sound (a := 1028) (b := 12387) sub' (by decide)
  · exact sound deg 5 33 _ sub' cert_2
  · exact good_sound (a := 3257) (b := 12358) sub' (by decide)
  · exact good_sound (a := 3257) (b := 12358) sub' (by decide)

private def g_s3 : Graph := extend g_s1 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 47 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 49 (extend g_s3 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 50 (extend g_s3 4 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1209) (b := 14662) sub' (by decide)
  · exact sound deg 3 47 _ sub' cert_3
  · exact good_sound (a := 1052) (b := 12387) sub' (by decide)
  · exact good_sound (a := 1052) (b := 12387) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1084) (b := 12355) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_4
  · exact good_sound (a := 1180) (b := 12387) sub' (by decide)
  · exact good_sound (a := 1308) (b := 12387) sub' (by decide)
  · exact good_sound (a := 1564) (b := 12387) sub' (by decide)
  · exact good_sound (a := 1052) (b := 12387) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 50 _ sub' cert_5
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)
  · exact good_sound (a := 1284) (b := 12387) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1316) (b := 12355) sub' (by decide)
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)
  · exact good_sound (a := 1412) (b := 12387) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3257) (b := 13126) sub' (by decide)
  · exact good_sound (a := 1284) (b := 12387) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 56 (extend g_0 6 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 57 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 65 (extend g_0 6 8) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 6 11

private def g_s5 : Graph := extend g_s4 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 68 (extend g_s5 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 70 (extend g_s5 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 71 (extend g_s5 4 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1085) (b := 14402) sub' (by decide)
  · exact sound deg 3 68 _ sub' cert_9
  · exact good_sound (a := 1052) (b := 14435) sub' (by decide)
  · exact good_sound (a := 1052) (b := 14435) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1084) (b := 14403) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_10
  · exact good_sound (a := 1180) (b := 14435) sub' (by decide)
  · exact good_sound (a := 1308) (b := 14435) sub' (by decide)
  · exact good_sound (a := 1564) (b := 14435) sub' (by decide)
  · exact good_sound (a := 1052) (b := 14435) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 71 _ sub' cert_11
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1317) (b := 14402) sub' (by decide)
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)
  · exact good_sound (a := 1284) (b := 14435) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1316) (b := 14403) sub' (by decide)
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)
  · exact good_sound (a := 1412) (b := 14435) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3257) (b := 13126) sub' (by decide)
  · exact good_sound (a := 1284) (b := 14435) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)
  · exact good_sound (a := 3257) (b := 12614) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 3133) (b := 12354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3381) (b := 12874) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_6
  · exact sound deg 6 57 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 3381) (b := 13002) sub' (by decide)
  · exact sound deg 2 65 _ sub' cert_8
  · exact good_sound (a := 3133) (b := 12866) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 3133) (b := 12354) sub' (by decide)
  · exact good_sound (a := 3133) (b := 12354) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30099

theorem PEqualNP.Outside.L_lib_30099 : let N : List (List ℕ) := [[1, 5], [6, 10], [3, 8], [4, 9], [11, 13], [1, 10], [2, 10], [2, 3], [3, 4], [4, 13], [2, 7], [0, 13], [0, 1], [0, 12]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30099.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
