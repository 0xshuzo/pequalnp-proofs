import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29850

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 8 ∧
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
  a.testBit 6 && b.testBit 8 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [65, 1, 66, 20, 66, 0, 0, 67, 66, 66, 52, 66, 0]), (6, [0, 0, 68, 69, 70, 71, 0, 2, 4, 19, 72, 73, 74]), (7, [75, 0, 76, 77, 78, 79, 80, 0, 0, 3, 81, 82, 83]), (9, [84, 0, 0, 85, 86, 87, 84, 88, 89, 0, 90, 91, 92]), (3, [5, 93, 13, 0, 0, 0, 93, 16, 17, 94, 93, 95, 96]), (5, [0, 6, 97, 8, 97, 0, 0, 98, 97, 97, 10, 97, 97]), (7, [99, 0, 100, 101, 102, 79, 99, 0, 0, 7, 103, 104, 105]), (9, [106, 0, 0, 107, 108, 87, 106, 109, 110, 0, 111, 112, 113]), (7, [99, 0, 100, 114, 102, 79, 99, 0, 0, 9, 115, 104, 105]), (9, [106, 0, 0, 116, 117, 116, 106, 109, 110, 0, 118, 119, 120]), (1, [121, 0, 0, 122, 123, 124, 125, 126, 11, 127, 0, 128, 129]), (7, [99, 0, 130, 101, 131, 79, 99, 0, 0, 12, 115, 132, 105]), (9, [106, 0, 0, 118, 133, 118, 106, 109, 110, 0, 118, 134, 135]), (9, [136, 0, 0, 137, 138, 139, 14, 109, 110, 0, 140, 141, 142]), (7, [75, 0, 15, 77, 143, 79, 75, 0, 0, 84, 81, 144, 145]), (10, [146, 146, 0, 0, 147, 148, 146, 149, 150, 151, 0, 152, 153]), (0, [0, 0, 154, 155, 156, 157, 158, 0, 159, 159, 160, 161, 162]), (7, [75, 0, 163, 77, 143, 79, 75, 0, 0, 18, 81, 144, 145]), (9, [84, 0, 0, 164, 165, 87, 84, 88, 89, 0, 166, 167, 168]), (9, [169, 0, 0, 137, 170, 171, 172, 88, 89, 0, 140, 173, 174]), (10, [175, 175, 0, 0, 176, 177, 175, 178, 21, 179, 0, 180, 181]), (1, [182, 0, 0, 22, 183, 184, 185, 186, 40, 187, 0, 188, 189]), (7, [75, 0, 190, 191, 192, 79, 75, 0, 0, 23, 37, 193, 194]), (0, [0, 0, 195, 196, 197, 198, 199, 0, 24, 29, 34, 200, 201]), (3, [25, 202, 27, 0, 0, 0, 202, 203, 28, 204, 93, 205, 206]), (9, [207, 0, 0, 208, 26, 209, 207, 210, 211, 0, 212, 213, 214]), (2, [215, 215, 0, 0, 0, 216, 215, 217, 218, 218, 219, 220, 221]), (9, [207, 0, 0, 137, 165, 209, 207, 109, 110, 0, 222, 167, 168]), (9, [207, 0, 0, 164, 165, 209, 207, 88, 89, 0, 223, 224, 225]), (3, [30, 202, 32, 0, 0, 0, 202, 203, 33, 204, 93, 205, 206]), (9, [226, 0, 0, 208, 31, 209, 226, 210, 211, 0, 212, 213, 214]), (2, [215, 215, 0, 0, 0, 216, 215, 217, 218, 218, 219, 220, 221])]
private def br_1 : List (Nat × List Nat) := [(9, [226, 0, 0, 137, 165, 209, 226, 109, 110, 0, 222, 167, 168]), (9, [226, 0, 0, 164, 165, 209, 226, 88, 89, 0, 223, 224, 225]), (2, [227, 228, 0, 0, 0, 229, 227, 230, 231, 231, 232, 35, 36]), (4, [233, 234, 235, 234, 0, 0, 236, 237, 235, 235, 238, 0, 239]), (11, [240, 241, 242, 241, 242, 0, 243, 244, 242, 242, 245, 0, 0]), (2, [246, 247, 0, 0, 0, 248, 246, 249, 231, 231, 232, 38, 39]), (4, [233, 250, 235, 250, 0, 0, 236, 251, 235, 235, 238, 0, 252]), (11, [240, 253, 242, 253, 242, 0, 243, 254, 242, 242, 245, 0, 0]), (7, [75, 0, 190, 191, 192, 79, 75, 0, 0, 41, 255, 193, 194]), (0, [0, 0, 195, 196, 197, 198, 199, 0, 42, 47, 256, 200, 201]), (3, [43, 93, 45, 0, 0, 0, 93, 159, 46, 94, 93, 95, 96]), (9, [207, 0, 0, 208, 44, 209, 207, 109, 110, 0, 222, 213, 214]), (2, [215, 215, 0, 0, 0, 216, 215, 257, 258, 258, 259, 220, 221]), (9, [207, 0, 0, 137, 165, 209, 207, 109, 110, 0, 222, 167, 168]), (9, [207, 0, 0, 164, 165, 209, 207, 88, 89, 0, 223, 224, 225]), (3, [48, 93, 50, 0, 0, 0, 93, 159, 51, 94, 93, 95, 96]), (9, [226, 0, 0, 208, 49, 209, 226, 109, 110, 0, 222, 213, 214]), (2, [215, 215, 0, 0, 0, 216, 215, 257, 258, 258, 259, 220, 221]), (9, [226, 0, 0, 137, 165, 209, 226, 109, 110, 0, 222, 167, 168]), (9, [226, 0, 0, 164, 165, 209, 226, 88, 89, 0, 223, 224, 225]), (1, [260, 0, 0, 261, 183, 262, 125, 263, 53, 264, 0, 188, 189]), (7, [75, 0, 265, 77, 131, 79, 75, 0, 0, 54, 255, 132, 266]), (0, [0, 0, 267, 155, 268, 198, 199, 0, 55, 60, 256, 269, 270]), (3, [56, 93, 58, 0, 0, 0, 93, 159, 59, 94, 93, 95, 96]), (9, [271, 0, 0, 272, 57, 273, 271, 109, 110, 0, 274, 275, 276]), (2, [277, 277, 0, 0, 0, 278, 277, 279, 258, 258, 280, 281, 282]), (9, [271, 0, 0, 283, 165, 273, 271, 109, 110, 0, 140, 167, 168]), (9, [271, 0, 0, 164, 165, 273, 271, 88, 89, 0, 166, 284, 285]), (3, [61, 93, 63, 0, 0, 0, 93, 159, 64, 94, 93, 95, 96]), (9, [286, 0, 0, 272, 62, 273, 286, 109, 110, 0, 274, 275, 276]), (2, [277, 277, 0, 0, 0, 278, 277, 279, 258, 258, 280, 281, 282]), (9, [286, 0, 0, 283, 165, 273, 286, 109, 110, 0, 140, 167, 168])]
private def br_2 : List (Nat × List Nat) := [(9, [286, 0, 0, 164, 165, 273, 286, 88, 89, 0, 166, 284, 285])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(1130, 7061), (1131, 6932), (1131, 7060), (6228, 1963), (104, 7958), (6224, 1967), (96, 7966), (1128, 6934), (6208, 1983), (4160, 4031), (193, 7966), (6356, 1835), (233, 7958), (6352, 1839), (225, 7966), (192, 7999), (1257, 6934), (6336, 1855), (4288, 3903), (705, 7454), (745, 7446), (6864, 1327), (737, 7454), (111, 896), (111, 768), (1769, 6422), (6848, 1343), (4800, 3391), (1098, 7093), (1610, 6581), (7242, 949), (5194, 2997)]
private def lf_1 : List (Nat × Nat) := [(1099, 6964), (1099, 7092), (193, 7998), (6357, 1834), (201, 7990), (6353, 1838), (1225, 6966), (6337, 1854), (4289, 3902), (705, 7486), (713, 7478), (6865, 1326), (79, 896), (79, 768), (1737, 6454), (6849, 1342), (4801, 3390), (201, 7958), (1225, 6934), (6231, 808), (6865, 300), (6231, 1832), (6849, 316), (4801, 2364), (67, 7996), (75, 7988), (6227, 1836), (98, 909), (66, 8125), (195, 7996), (579, 7484), (6211, 1852)]
private def lf_2 : List (Nat × Nat) := [(4163, 3900), (205, 770), (241, 770), (2273, 770), (6865, 1324), (6849, 1340), (4801, 3388), (78, 897), (6230, 937), (78, 7089), (78, 929), (6230, 1961), (78, 7073), (78, 5025), (241, 1806), (2273, 1806), (4289, 1806), (1091, 780), (1139, 780), (1123, 780), (1219, 780), (205, 1794), (1603, 268), (3171, 780), (5187, 780), (117, 1930), (105, 7958), (113, 1934), (97, 8094), (65, 8094), (1226, 6965), (1129, 6934)]
private def lf_3 : List (Nat × Nat) := [(2145, 1934), (4161, 1934), (245, 1802), (119, 776), (753, 268), (119, 1800), (2785, 268), (4801, 268), (110, 897), (6736, 1455), (6238, 929), (576, 7615), (6720, 1471), (4672, 3519), (1091, 6940), (7250, 941), (1123, 6940), (1219, 6940), (1603, 6428), (7234, 957), (5186, 3005), (67, 6940), (6226, 941), (99, 6940), (66, 7101), (195, 6940), (579, 6428), (6210, 957), (4162, 3005), (237, 1794), (233, 1794), (241, 1794)]
private def lf_4 : List (Nat × Nat) := [(2273, 1794), (4289, 1794), (109, 1794), (105, 1794), (113, 1794), (97, 7966), (65, 7966), (2145, 1794), (4161, 1794), (74, 7093), (202, 6965), (586, 6581), (6218, 949), (4170, 2997), (705, 6428), (118, 905), (737, 6428), (75, 896), (75, 768), (75, 1792), (118, 7049), (118, 5001), (71, 6936), (103, 6936), (75, 900), (75, 772), (75, 1796), (6214, 945), (4166, 2993), (79, 1792), (111, 1792), (119, 6920)]
private def lf_5 : List (Nat × Nat) := [(119, 4872), (577, 6428), (1093, 6938), (1129, 774), (1125, 6938), (107, 900), (107, 772), (107, 1796), (106, 1941), (3173, 794), (107, 788), (90, 8101), (107, 916), (107, 1812), (3173, 4890), (106, 3989), (5189, 2842), (107, 2836), (2138, 6053), (107, 2964), (107, 3860), (1221, 6938), (1257, 774), (1253, 6938), (107, 1924), (3301, 794), (107, 1940), (3301, 4890), (5317, 2842), (107, 3988), (1261, 770), (1133, 770)]
private def lf_6 : List (Nat × Nat) := [(199, 6936), (1099, 772), (1095, 6936), (67, 7964), (107, 7956), (99, 7964), (195, 7964), (579, 7452), (237, 770), (4289, 770), (109, 770), (113, 770), (2145, 770), (4161, 770), (705, 7452), (713, 7444), (737, 7452), (118, 1929), (118, 8073), (118, 6025), (71, 7960), (103, 7960), (199, 7960), (753, 1284), (753, 7428), (753, 5380), (745, 7444), (119, 7944), (119, 5896), (577, 7452)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 65 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 65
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

private def g_s1 : Graph := extend g_0 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s1 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 19 (extend g_s1 6 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6228) (b := 1963) sub' (by decide)
  · exact good_sound (a := 104) (b := 7958) sub' (by decide)
  · exact good_sound (a := 6224) (b := 1967) sub' (by decide)
  · exact good_sound (a := 96) (b := 7966) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 2 _ sub' cert_0
  · exact sound deg 6 4 _ sub' cert_1
  · exact sound deg 2 19 _ sub' cert_2
  · exact good_sound (a := 1128) (b := 6934) sub' (by decide)
  · exact good_sound (a := 6208) (b := 1983) sub' (by decide)
  · exact good_sound (a := 4160) (b := 4031) sub' (by decide)

private def g_s2 : Graph := extend g_0 12 3

private def g_s3 : Graph := extend g_s2 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 22 (extend g_s3 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 40 (extend g_s3 1 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 6940) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 22 _ sub' cert_3
  · exact good_sound (a := 6226) (b := 941) sub' (by decide)
  · exact good_sound (a := 99) (b := 6940) sub' (by decide)
  · exact good_sound (a := 66) (b := 7101) sub' (by decide)
  · exact good_sound (a := 195) (b := 6940) sub' (by decide)
  · exact sound deg 6 40 _ sub' cert_4
  · exact good_sound (a := 579) (b := 6428) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6210) (b := 957) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3005) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1091) (b := 6940) sub' (by decide)
  · exact good_sound (a := 1091) (b := 6940) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7250) (b := 941) sub' (by decide)
  · exact good_sound (a := 1123) (b := 6940) sub' (by decide)
  · exact good_sound (a := 1091) (b := 6940) sub' (by decide)
  · exact good_sound (a := 1219) (b := 6940) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1603) (b := 6428) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7234) (b := 957) sub' (by decide)
  · exact good_sound (a := 5186) (b := 3005) sub' (by decide)

private def g_s4 : Graph := extend g_0 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 53 (extend g_s4 1 8) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 7964) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 107) (b := 7956) sub' (by decide)
  · exact good_sound (a := 6226) (b := 941) sub' (by decide)
  · exact good_sound (a := 99) (b := 7964) sub' (by decide)
  · exact good_sound (a := 66) (b := 8125) sub' (by decide)
  · exact good_sound (a := 195) (b := 7964) sub' (by decide)
  · exact sound deg 6 53 _ sub' cert_5
  · exact good_sound (a := 579) (b := 7452) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6210) (b := 957) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3005) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1130) (b := 7061) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1131) (b := 6932) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1131) (b := 6932) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1131) (b := 7060) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6932) sub' (by decide)
  · exact good_sound (a := 1131) (b := 6932) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 1131) (b := 6932) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29850

theorem PEqualNP.Outside.L_lib_29850 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29850.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
