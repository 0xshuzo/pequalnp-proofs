import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29844

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[8, 9], [0, 2], [4, 10], [1, 7], [5, 11], [6, 12], [3, 7], [0, 1], [2, 4, 9], [2, 4], [4, 5], [5, 6], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [72, 0, 1, 0, 73, 8, 74, 0, 75, 76, 43, 77, 68]), (9, [78, 78, 0, 2, 0, 79, 6, 80, 81, 0, 82, 7, 83]), (11, [84, 84, 85, 3, 84, 0, 0, 86, 84, 87, 88, 0, 89]), (6, [4, 90, 90, 0, 90, 90, 0, 0, 91, 92, 93, 94, 95]), (7, [0, 0, 96, 97, 98, 99, 5, 0, 100, 101, 102, 103, 104]), (12, [105, 105, 105, 106, 105, 105, 0, 0, 105, 107, 108, 109, 0]), (11, [84, 84, 110, 110, 84, 0, 0, 86, 84, 87, 110, 0, 89]), (4, [111, 111, 112, 112, 0, 0, 113, 114, 111, 115, 112, 0, 116]), (11, [117, 117, 117, 9, 117, 0, 0, 118, 117, 119, 120, 0, 121]), (4, [122, 122, 123, 10, 0, 0, 16, 124, 122, 125, 126, 0, 127]), (6, [11, 128, 128, 0, 13, 128, 0, 0, 129, 92, 128, 130, 131]), (7, [0, 0, 96, 97, 98, 99, 12, 0, 100, 132, 102, 103, 104]), (12, [105, 105, 105, 133, 105, 105, 0, 0, 105, 107, 108, 109, 0]), (9, [134, 134, 0, 90, 0, 135, 14, 136, 137, 0, 138, 139, 140]), (12, [15, 141, 106, 133, 142, 133, 0, 0, 143, 144, 145, 146, 0]), (7, [0, 0, 96, 97, 147, 99, 105, 0, 148, 149, 102, 103, 104]), (5, [17, 150, 151, 152, 21, 0, 0, 25, 153, 154, 155, 156, 0]), (9, [157, 157, 0, 158, 0, 158, 18, 159, 160, 0, 161, 162, 163]), (10, [164, 164, 164, 19, 0, 0, 165, 166, 164, 167, 0, 168, 169]), (7, [0, 0, 170, 171, 172, 20, 173, 0, 174, 175, 176, 177, 178]), (6, [179, 179, 179, 0, 179, 128, 0, 0, 179, 180, 181, 99, 131]), (10, [182, 182, 182, 22, 0, 0, 183, 184, 182, 185, 0, 186, 187]), (9, [134, 134, 0, 188, 0, 23, 189, 136, 137, 0, 190, 191, 140]), (6, [24, 192, 192, 0, 192, 128, 0, 0, 193, 92, 194, 135, 131]), (7, [0, 0, 170, 171, 98, 179, 173, 0, 100, 195, 176, 177, 178]), (6, [26, 128, 128, 0, 28, 128, 0, 0, 129, 92, 128, 31, 131]), (7, [0, 0, 196, 179, 98, 179, 27, 0, 100, 132, 197, 198, 179]), (12, [105, 105, 105, 199, 105, 199, 0, 0, 105, 107, 200, 201, 0]), (9, [134, 134, 0, 192, 0, 192, 29, 136, 137, 0, 202, 203, 140]), (12, [30, 141, 204, 199, 142, 199, 0, 0, 205, 206, 200, 201, 0]), (7, [0, 0, 196, 179, 147, 179, 105, 0, 148, 149, 197, 198, 179]), (10, [207, 207, 207, 32, 0, 0, 208, 209, 207, 210, 0, 208, 211])]
private def br_1 : List (Nat × List Nat) := [(1, [0, 0, 0, 33, 212, 213, 214, 215, 216, 217, 42, 214, 218]), (2, [219, 220, 0, 34, 0, 38, 221, 222, 219, 223, 0, 221, 224]), (9, [225, 225, 0, 94, 0, 135, 35, 226, 227, 0, 228, 37, 229]), (12, [36, 230, 231, 232, 142, 232, 0, 0, 233, 234, 235, 236, 0]), (7, [0, 0, 237, 238, 147, 99, 239, 0, 148, 240, 241, 239, 242]), (12, [243, 230, 231, 232, 244, 232, 0, 0, 233, 245, 235, 236, 0]), (9, [225, 225, 0, 94, 0, 135, 39, 226, 227, 0, 228, 41, 229]), (12, [40, 230, 231, 232, 142, 232, 0, 0, 233, 234, 235, 236, 0]), (7, [0, 0, 237, 238, 246, 99, 239, 0, 247, 240, 241, 239, 242]), (12, [243, 230, 231, 232, 244, 232, 0, 0, 233, 245, 235, 236, 0]), (2, [219, 220, 0, 248, 0, 249, 221, 222, 219, 223, 0, 221, 224]), (11, [250, 250, 250, 44, 250, 0, 0, 251, 250, 252, 60, 0, 253]), (2, [254, 255, 0, 45, 0, 256, 257, 258, 254, 259, 0, 59, 260]), (4, [261, 261, 262, 46, 0, 0, 50, 263, 261, 264, 55, 0, 265]), (6, [47, 128, 128, 0, 49, 128, 0, 0, 129, 92, 128, 130, 131]), (7, [0, 0, 266, 97, 98, 102, 48, 0, 100, 132, 102, 103, 104]), (12, [105, 105, 105, 145, 105, 105, 0, 0, 105, 107, 108, 109, 0]), (9, [267, 267, 0, 90, 0, 268, 269, 270, 271, 0, 138, 272, 273]), (9, [267, 267, 0, 51, 0, 268, 269, 270, 271, 0, 52, 274, 273]), (12, [275, 276, 231, 235, 276, 235, 0, 0, 233, 277, 235, 278, 0]), (6, [53, 202, 202, 0, 202, 128, 0, 0, 279, 92, 128, 138, 131]), (7, [0, 0, 196, 197, 98, 197, 54, 0, 100, 280, 197, 281, 197]), (12, [105, 105, 105, 200, 105, 200, 0, 0, 105, 282, 200, 283, 0]), (1, [0, 0, 0, 56, 284, 285, 286, 287, 288, 289, 284, 290, 291]), (9, [267, 267, 0, 292, 0, 268, 269, 270, 271, 0, 57, 272, 273]), (6, [58, 138, 138, 0, 138, 128, 0, 0, 293, 92, 128, 138, 131]), (7, [0, 0, 294, 295, 98, 296, 297, 0, 100, 298, 102, 299, 300]), (4, [261, 261, 262, 301, 0, 0, 302, 263, 261, 264, 301, 0, 265]), (2, [254, 255, 0, 61, 0, 256, 257, 258, 254, 259, 0, 67, 260]), (1, [0, 0, 0, 62, 303, 285, 286, 287, 304, 305, 303, 303, 291]), (9, [267, 267, 0, 88, 0, 268, 269, 270, 271, 0, 63, 66, 273]), (10, [306, 307, 308, 309, 0, 0, 310, 64, 311, 312, 0, 313, 65])]
private def br_2 : List (Nat × List Nat) := [(12, [314, 315, 316, 317, 315, 317, 0, 0, 318, 319, 317, 320, 0]), (5, [321, 321, 321, 322, 321, 0, 0, 323, 321, 324, 322, 325, 0]), (4, [261, 261, 262, 272, 0, 0, 274, 263, 261, 264, 272, 0, 265]), (4, [261, 261, 262, 301, 0, 0, 302, 263, 261, 264, 301, 0, 265]), (5, [326, 326, 326, 69, 326, 0, 0, 327, 326, 328, 329, 330, 0]), (11, [331, 331, 331, 70, 331, 0, 0, 332, 331, 333, 334, 0, 71]), (12, [335, 336, 316, 337, 338, 339, 0, 0, 340, 341, 317, 342, 0]), (12, [335, 336, 316, 337, 338, 339, 0, 0, 340, 341, 317, 342, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(5286, 2905), (5543, 2136), (4535, 72), (5799, 2392), (5543, 2648), (4535, 2120), (515, 7292), (5027, 3164), (899, 7292), (771, 7292), (6051, 2140), (4995, 3196), (2323, 5228), (2070, 905), (2451, 5228), (2835, 5228), (3094, 905), (6547, 1132), (118, 905), (374, 649), (1638, 2457), (1142, 905), (2166, 905), (4214, 905), (2387, 5292), (375, 136), (1383, 2200), (2391, 4264), (1639, 2456), (375, 648), (2391, 5288), (375, 2184)]
private def lf_1 : List (Nat × Nat) := [(375, 4232), (4407, 200), (2387, 5164), (4919, 200), (5431, 200), (6455, 200), (963, 3100), (275, 5228), (3043, 1052), (7075, 1116), (403, 5228), (787, 5228), (4499, 1132), (2327, 4200), (2455, 4200), (2839, 4200), (3351, 4200), (6551, 104), (275, 4200), (279, 4200), (407, 4200), (791, 4200), (1303, 4200), (4503, 104), (1126, 2969), (1382, 2713), (3174, 921), (5222, 2969), (1383, 2712), (2391, 4136), (515, 6264), (2134, 5033)]
private def lf_2 : List (Nat × Nat) := [(899, 6264), (771, 6264), (2134, 6057), (118, 2953), (4995, 2168), (4150, 969), (963, 6200), (2643, 5420), (2387, 5676), (2391, 5160), (963, 6184), (5415, 2264), (5671, 2520), (4407, 712), (1062, 3033), (467, 1068), (471, 40), (723, 1324), (467, 1580), (471, 1064), (471, 2088), (515, 4200), (214, 809), (899, 4200), (771, 4200), (214, 1833), (214, 2857), (4995, 104), (1287, 4200), (1222, 2873), (1415, 4200), (1799, 4200)]
private def lf_3 : List (Nat × Nat) := [(3270, 825), (5511, 104), (307, 1164), (311, 136), (1319, 2264), (311, 200), (1575, 2520), (311, 712), (311, 1160), (311, 2248), (311, 4296), (343, 4264), (855, 4264), (1367, 4264), (1287, 6264), (1479, 2104), (1415, 6264), (1799, 6264), (3527, 56), (5511, 2168), (54, 905), (963, 2104), (54, 1929), (3011, 56), (86, 5033), (342, 4777), (1110, 5033), (343, 4776), (339, 5292), (343, 5288), (343, 6312), (343, 4136)]
private def lf_4 : List (Nat × Nat) := [(343, 5160), (343, 6184), (86, 6057), (86, 7081), (339, 5164), (595, 5420), (339, 5676), (1287, 6248), (3142, 5049), (1415, 6248), (1799, 6248), (5511, 2152), (2162, 1933), (2146, 1933), (2114, 6077), (130, 6248), (2418, 1677), (2674, 1421), (4226, 2152), (263, 6248), (6, 7161), (2118, 5049), (391, 6248), (775, 6248), (4487, 2152), (515, 6248), (899, 6248), (771, 6248), (2166, 1929), (4995, 2152), (4150, 3017), (467, 5164)]
private def lf_5 : List (Nat × Nat) := [(471, 4136), (723, 5420), (467, 5676), (471, 5160), (471, 6184), (4403, 1164), (4407, 136), (4407, 2248), (4407, 2760), (4407, 1160), (2423, 4232), (214, 6953), (2883, 4152), (471, 6696), (4391, 2264), (4647, 2520), (3186, 909), (3154, 5037), (2327, 5224), (2455, 5224), (2839, 5224), (6551, 1128), (263, 7288), (6, 8185), (487, 3096), (455, 3096), (391, 7288), (775, 7288), (4487, 3192), (275, 5224), (279, 5224), (407, 5224)]
private def lf_6 : List (Nat × Nat) := [(791, 5224), (4503, 1128), (371, 140), (515, 7288), (995, 3096), (963, 3096), (899, 7288), (771, 7288), (3043, 1048), (4995, 3192), (7075, 1112), (214, 5929), (4150, 905), (471, 5672), (471, 7208), (342, 5801), (343, 5800), (343, 7336), (343, 5672), (343, 7208), (1042, 909), (226, 3096), (194, 3096), (130, 7288), (1298, 653), (1554, 397), (2274, 1048), (4226, 3192), (1046, 905), (2390, 5801), (1299, 140), (1303, 136)]
private def lf_7 : List (Nat × Nat) := [(1303, 4328), (1303, 200), (2391, 5800), (1303, 6376), (1303, 4296), (2535, 1048), (6567, 1112), (3090, 909), (3346, 653), (3602, 397), (246, 1801), (1030, 7161), (499, 1036), (503, 1032), (4535, 1096), (755, 1292), (503, 1544), (503, 3080), (2262, 5929), (4150, 1929), (2515, 5164), (2519, 5160), (2771, 5420), (2519, 5672), (6198, 1929), (311, 5192), (2519, 1064), (439, 5192), (823, 5192), (2359, 5192), (311, 4168), (439, 4168)]
private def lf_8 : List (Nat × Nat) := [(823, 4168), (1335, 4168), (2359, 4168), (2327, 4168), (2455, 4168), (2839, 4168), (3351, 4168), (1254, 6937), (5158, 3033), (503, 4104), (1511, 6168), (2519, 4136), (1767, 6424), (1511, 6680), (503, 6152)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 72 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 72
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
private theorem cert_0 : check 6 1 (extend g_0 3 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 5

private def g_s2 : Graph := extend g_s1 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 10 (extend g_s2 4 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 17 (extend g_s3 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 21 (extend g_s3 5 4) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 26 (extend g_s4 6 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 28 (extend g_s4 6 4) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 32 (extend g_s5 10 3) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1287) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1287) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1287) (b := 6248) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3142) (b := 5049) sub' (by decide)
  · exact good_sound (a := 1415) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1287) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1799) (b := 6248) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3142) (b := 5049) sub' (by decide)
  · exact good_sound (a := 5511) (b := 2152) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 26 _ sub' cert_4
  · exact good_sound (a := 1126) (b := 2969) sub' (by decide)
  · exact good_sound (a := 1126) (b := 2969) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 28 _ sub' cert_5
  · exact good_sound (a := 1126) (b := 2969) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1382) (b := 2713) sub' (by decide)
  · exact good_sound (a := 1638) (b := 2457) sub' (by decide)
  · exact good_sound (a := 1126) (b := 2969) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 5222) (b := 2969) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 17 _ sub' cert_2
  · exact good_sound (a := 1062) (b := 3033) sub' (by decide)
  · exact good_sound (a := 467) (b := 1068) sub' (by decide)
  · exact good_sound (a := 471) (b := 40) sub' (by decide)
  · exact sound deg 5 21 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 723) (b := 1324) sub' (by decide)
  · exact good_sound (a := 467) (b := 1580) sub' (by decide)
  · exact good_sound (a := 471) (b := 1064) sub' (by decide)
  · exact good_sound (a := 471) (b := 2088) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 275) (b := 4200) sub' (by decide)
  · exact good_sound (a := 275) (b := 4200) sub' (by decide)
  · exact good_sound (a := 279) (b := 4200) sub' (by decide)
  · exact sound deg 5 10 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 407) (b := 4200) sub' (by decide)
  · exact good_sound (a := 275) (b := 4200) sub' (by decide)
  · exact good_sound (a := 791) (b := 4200) sub' (by decide)
  · exact good_sound (a := 1303) (b := 4200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4503) (b := 104) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2327) (b := 4200) sub' (by decide)
  · exact good_sound (a := 2327) (b := 4200) sub' (by decide)
  · exact good_sound (a := 2327) (b := 4200) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2327) (b := 4200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2455) (b := 4200) sub' (by decide)
  · exact good_sound (a := 2327) (b := 4200) sub' (by decide)
  · exact good_sound (a := 2839) (b := 4200) sub' (by decide)
  · exact good_sound (a := 3351) (b := 4200) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6551) (b := 104) sub' (by decide)

private def g_s6 : Graph := extend g_0 3 10

private def g_s7 : Graph := extend g_s6 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 45 (extend g_s7 2 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 59 (extend g_s7 2 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 263) (b := 7288) sub' (by decide)
  · exact good_sound (a := 6) (b := 8185) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 45 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 487) (b := 3096) sub' (by decide)
  · exact good_sound (a := 455) (b := 3096) sub' (by decide)
  · exact good_sound (a := 391) (b := 7288) sub' (by decide)
  · exact good_sound (a := 263) (b := 7288) sub' (by decide)
  · exact good_sound (a := 775) (b := 7288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 59 _ sub' cert_8
  · exact good_sound (a := 4487) (b := 3192) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 60 (extend g_s6 11 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2327) (b := 5224) sub' (by decide)
  · exact good_sound (a := 2327) (b := 5224) sub' (by decide)
  · exact good_sound (a := 2327) (b := 5224) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 2327) (b := 5224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2455) (b := 5224) sub' (by decide)
  · exact good_sound (a := 2327) (b := 5224) sub' (by decide)
  · exact good_sound (a := 2839) (b := 5224) sub' (by decide)
  · exact sound deg 6 60 _ sub' cert_9
  · exact absurd rfl hne
  · exact good_sound (a := 6551) (b := 1128) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 68 (extend g_0 3 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5286) (b := 2905) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact good_sound (a := 5543) (b := 2136) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4535) (b := 72) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5799) (b := 2392) sub' (by decide)
  · exact good_sound (a := 5543) (b := 2648) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4535) (b := 2120) sub' (by decide)
  · exact sound deg 4 68 _ sub' cert_10

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29844

theorem PEqualNP.Outside.L_lib_29844 : let N : List (List ℕ) := [[8, 9], [0, 2], [4, 10], [1, 7], [5, 11], [6, 12], [3, 7], [0, 1], [2, 4, 9], [2, 4], [4, 5], [5, 6], [6, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29844.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
