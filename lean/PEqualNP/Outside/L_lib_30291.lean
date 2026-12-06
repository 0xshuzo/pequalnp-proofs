import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30291

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 12 ∧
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
  a.testBit 8 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 54, 7, 55, 8, 9, 56, 57, 58, 55, 55, 55]), (3, [2, 59, 60, 0, 0, 0, 59, 61, 60, 62, 63, 64, 59, 59, 59]), (5, [0, 3, 65, 65, 66, 0, 0, 67, 65, 68, 69, 70, 71, 71, 6]), (4, [72, 4, 73, 73, 0, 0, 74, 75, 73, 76, 77, 78, 0, 79, 80]), (7, [81, 0, 82, 83, 84, 81, 81, 0, 0, 5, 85, 86, 81, 81, 81]), (9, [87, 0, 0, 88, 89, 87, 87, 87, 90, 0, 91, 92, 87, 87, 87]), (14, [0, 0, 93, 93, 94, 95, 95, 96, 93, 97, 98, 99, 95, 95, 0]), (3, [100, 59, 60, 0, 0, 0, 59, 61, 60, 62, 63, 64, 59, 59, 59]), (0, [0, 0, 101, 101, 101, 101, 102, 0, 101, 103, 104, 105, 102, 102, 102]), (7, [106, 0, 107, 108, 109, 106, 106, 0, 0, 10, 110, 111, 106, 106, 106]), (0, [0, 0, 112, 113, 114, 115, 115, 0, 11, 27, 116, 117, 115, 115, 115]), (14, [0, 0, 118, 119, 120, 121, 122, 12, 13, 26, 123, 124, 122, 122, 0]), (9, [125, 0, 0, 126, 127, 128, 129, 129, 90, 0, 130, 131, 129, 129, 129]), (4, [132, 14, 133, 20, 0, 0, 134, 135, 133, 136, 133, 133, 0, 137, 138]), (8, [139, 140, 0, 141, 142, 143, 144, 145, 0, 0, 146, 147, 15, 148, 149]), (11, [150, 16, 151, 0, 0, 152, 153, 154, 151, 155, 151, 0, 19, 156, 157]), (9, [87, 0, 0, 158, 159, 87, 87, 87, 90, 0, 17, 18, 87, 87, 87]), (2, [160, 161, 0, 0, 162, 163, 164, 165, 166, 167, 0, 168, 169, 170, 171]), (10, [172, 173, 174, 0, 175, 176, 177, 178, 174, 179, 0, 0, 180, 181, 182]), (9, [87, 0, 0, 88, 183, 87, 87, 87, 90, 0, 184, 185, 87, 87, 87]), (11, [150, 21, 151, 0, 0, 152, 153, 154, 151, 155, 151, 0, 25, 156, 157]), (8, [139, 140, 0, 186, 186, 143, 144, 145, 0, 0, 187, 188, 22, 148, 149]), (9, [189, 0, 0, 158, 158, 189, 189, 189, 90, 0, 23, 24, 189, 189, 189]), (2, [160, 161, 0, 0, 190, 163, 164, 165, 166, 167, 0, 168, 191, 170, 171]), (10, [172, 173, 174, 0, 192, 176, 177, 178, 174, 179, 0, 0, 193, 181, 182]), (9, [189, 0, 0, 194, 194, 189, 189, 189, 90, 0, 195, 196, 189, 189, 189]), (9, [197, 0, 0, 198, 199, 200, 201, 129, 90, 0, 202, 203, 201, 201, 201]), (6, [0, 28, 204, 205, 206, 207, 0, 40, 41, 52, 208, 209, 210, 210, 0]), (4, [72, 29, 133, 34, 0, 0, 38, 211, 133, 136, 133, 133, 0, 39, 212]), (8, [213, 140, 0, 214, 142, 215, 216, 217, 0, 0, 146, 147, 30, 218, 219]), (9, [87, 0, 0, 88, 31, 87, 87, 87, 90, 0, 32, 33, 87, 87, 87]), (11, [220, 159, 151, 0, 0, 221, 222, 223, 151, 155, 151, 0, 183, 224, 225])]
private def br_1 : List (Nat × List Nat) := [(2, [226, 161, 0, 0, 162, 227, 228, 229, 166, 167, 0, 230, 169, 231, 232]), (10, [233, 173, 174, 0, 175, 234, 235, 236, 174, 179, 0, 0, 180, 237, 238]), (9, [189, 0, 0, 198, 35, 189, 189, 189, 90, 0, 36, 37, 189, 189, 189]), (11, [220, 158, 151, 0, 0, 221, 239, 223, 151, 155, 151, 0, 194, 240, 241]), (2, [226, 161, 0, 0, 190, 227, 228, 229, 166, 167, 0, 242, 191, 231, 232]), (10, [233, 173, 174, 0, 192, 234, 235, 236, 174, 179, 0, 0, 193, 237, 238]), (14, [0, 0, 134, 119, 243, 121, 244, 245, 134, 246, 247, 248, 244, 244, 0]), (14, [0, 0, 137, 119, 243, 121, 244, 249, 137, 250, 247, 248, 244, 244, 0]), (9, [125, 0, 0, 126, 251, 128, 252, 252, 90, 0, 253, 254, 252, 252, 255]), (4, [72, 42, 133, 47, 0, 0, 256, 211, 133, 136, 133, 133, 0, 257, 51]), (8, [213, 140, 0, 214, 142, 215, 258, 217, 0, 0, 146, 147, 43, 259, 219]), (9, [87, 0, 0, 88, 44, 87, 87, 87, 90, 0, 45, 46, 87, 87, 87]), (11, [220, 159, 151, 0, 0, 221, 260, 223, 151, 155, 151, 0, 183, 261, 225]), (2, [226, 161, 0, 0, 162, 227, 262, 229, 166, 167, 0, 230, 169, 263, 232]), (10, [233, 173, 174, 0, 175, 234, 264, 236, 174, 179, 0, 0, 180, 265, 238]), (9, [189, 0, 0, 198, 48, 189, 189, 189, 90, 0, 49, 50, 189, 189, 189]), (11, [220, 158, 151, 0, 0, 221, 260, 223, 151, 155, 151, 0, 194, 261, 241]), (2, [226, 161, 0, 0, 190, 227, 262, 229, 166, 167, 0, 242, 191, 263, 232]), (10, [233, 173, 174, 0, 192, 234, 264, 236, 174, 179, 0, 0, 193, 265, 238]), (14, [0, 0, 138, 119, 243, 121, 244, 266, 138, 267, 247, 248, 244, 244, 0]), (9, [197, 0, 0, 198, 268, 200, 269, 252, 90, 0, 270, 271, 269, 269, 53]), (4, [272, 87, 189, 189, 0, 0, 273, 274, 189, 136, 275, 276, 0, 277, 278])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(429, 28754), (445, 28738), (445, 29250), (429, 31826), (429, 30802), (3509, 28746), (268, 28899), (396, 28771), (780, 28899), (1292, 28899), (2316, 28899), (300, 28867), (271, 12336), (444, 28739), (828, 28867), (271, 15408), (271, 14384), (271, 12320), (3477, 28778), (284, 28899), (3541, 12330), (412, 28771), (796, 28899), (1308, 28899), (2332, 28899), (11733, 4138), (19861, 12330), (286, 28897), (810, 31957), (3350, 28905), (302, 28881), (302, 31953)]
private def lf_1 : List (Nat × Nat) := [(302, 30929), (286, 29409), (3350, 29417), (302, 29393), (768, 31999), (302, 32465), (302, 31441), (16700, 12483), (271, 28784), (271, 28768), (16828, 12355), (17212, 12483), (271, 31856), (271, 30832), (397, 28770), (317, 28866), (898, 28769), (829, 28866), (1341, 28866), (2365, 28866), (770, 28897), (770, 31997), (770, 28921), (770, 28913), (770, 31993), (770, 30969), (770, 31869), (770, 28793), (770, 28785), (770, 28769), (770, 31865), (770, 30841)]
private def lf_2 : List (Nat × Nat) := [(770, 31868), (770, 28792), (301, 28752), (770, 28768), (317, 28736), (301, 31824), (301, 30800), (769, 31998), (809, 31958), (301, 29392), (801, 31966), (317, 29376), (301, 32464), (301, 31440), (3349, 28778), (3348, 29419), (19796, 12971), (3476, 28779), (3860, 28907), (27988, 4779), (19732, 13035), (257, 31870), (258, 32509), (297, 31830), (274, 32493), (289, 31838), (16704, 16063), (384, 31871), (3346, 29421), (2322, 30445), (24896, 7871), (16640, 16127)]
private def lf_3 : List (Nat × Nat) := [(3333, 28794), (3332, 29435), (3365, 28762), (19780, 12987), (3460, 28795), (3844, 28923), (27972, 4795), (19716, 13051), (3334, 29433), (3334, 29425), (261, 28794), (262, 32505), (278, 32489), (293, 28762), (16708, 16059), (388, 28795), (260, 32507), (772, 28923), (2310, 30457), (1849, 28742), (24900, 7867), (16644, 16123), (1285, 28794), (1286, 31481), (1284, 31483), (1302, 31465), (1317, 28762), (17732, 15035), (1412, 28795), (1796, 28923), (2873, 29766), (25924, 6843)]
private def lf_4 : List (Nat × Nat) := [(17668, 15099), (817, 31814), (286, 32481), (286, 31457), (280, 32487), (3330, 29437), (2306, 30461), (284, 29409), (1833, 28758), (1816, 28903), (2857, 29782), (2840, 29927), (792, 31975), (284, 32481), (284, 31457), (769, 31870), (809, 31830), (301, 29264), (801, 31838), (317, 29248), (301, 32336), (301, 31312), (770, 15484), (770, 12408), (303, 12368), (770, 12384), (303, 15440), (303, 14416), (319, 12352), (3476, 29291), (19861, 12394), (385, 31870)]
private def lf_5 : List (Nat × Nat) := [(425, 31830), (417, 31838), (322, 16061), (384, 32383), (8514, 7869), (16642, 16125), (3461, 28794), (3493, 28762), (3398, 12977), (3460, 29307), (11590, 4785), (19718, 13041), (389, 28794), (421, 28762), (326, 16057), (388, 32379), (2326, 30441), (8518, 7865), (16646, 16121), (1413, 28794), (1445, 28762), (1350, 15033), (1412, 31355), (9542, 6841), (17670, 15097), (3398, 12985), (11590, 4793), (19718, 13049), (1833, 30806), (303, 28752), (319, 28736), (19924, 12843)]
private def lf_6 : List (Nat × Nat) := [(20308, 12459), (303, 31824), (303, 30800), (28116, 4651), (28500, 4267), (303, 13008), (319, 12992), (303, 16080), (303, 15056), (17153, 15614), (3412, 12971), (11604, 4779), (320, 16063), (8512, 7871), (3396, 12987), (11588, 4795), (324, 16059), (8516, 7867), (1348, 15035), (9540, 6843), (19860, 12907), (20244, 12523), (303, 12880), (319, 12864), (303, 15952), (303, 14928), (3477, 29290), (3924, 12459), (412, 29281), (1308, 29409), (2332, 29409), (12116, 4267)]
private def lf_7 : List (Nat × Nat) := [(19861, 12906)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 54 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 54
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
private theorem cert_0 : check 6 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 7 (extend g_0 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_0 1 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 8

private def g_s2 : Graph := extend g_s1 7 9

private def g_s3 : Graph := extend g_s2 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 12 (extend g_s3 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 13 (extend g_s3 14 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 26 (extend g_s3 14 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 31868) sub' (by decide)
  · exact good_sound (a := 770) (b := 28792) sub' (by decide)
  · exact good_sound (a := 301) (b := 28752) sub' (by decide)
  · exact good_sound (a := 770) (b := 28768) sub' (by decide)
  · exact good_sound (a := 317) (b := 28736) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_3
  · exact sound deg 6 13 _ sub' cert_4
  · exact sound deg 2 26 _ sub' cert_5
  · exact good_sound (a := 301) (b := 31824) sub' (by decide)
  · exact good_sound (a := 301) (b := 30800) sub' (by decide)
  · exact good_sound (a := 317) (b := 28736) sub' (by decide)
  · exact good_sound (a := 317) (b := 28736) sub' (by decide)
  · exact absurd rfl hne

private def g_s4 : Graph := extend g_s2 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 28 (extend g_s4 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 40 (extend g_s4 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 41 (extend g_s4 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 52 (extend g_s4 6 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 5 28 _ sub' cert_6
  · exact good_sound (a := 770) (b := 15484) sub' (by decide)
  · exact good_sound (a := 770) (b := 12408) sub' (by decide)
  · exact good_sound (a := 303) (b := 12368) sub' (by decide)
  · exact good_sound (a := 770) (b := 12384) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 40 _ sub' cert_7
  · exact sound deg 5 41 _ sub' cert_8
  · exact sound deg 3 52 _ sub' cert_9
  · exact good_sound (a := 303) (b := 15440) sub' (by decide)
  · exact good_sound (a := 303) (b := 14416) sub' (by decide)
  · exact good_sound (a := 319) (b := 12352) sub' (by decide)
  · exact good_sound (a := 319) (b := 12352) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 31869) sub' (by decide)
  · exact good_sound (a := 770) (b := 28793) sub' (by decide)
  · exact good_sound (a := 770) (b := 28785) sub' (by decide)
  · exact good_sound (a := 770) (b := 28769) sub' (by decide)
  · exact good_sound (a := 770) (b := 28769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 770) (b := 31865) sub' (by decide)
  · exact good_sound (a := 770) (b := 30841) sub' (by decide)
  · exact good_sound (a := 770) (b := 28769) sub' (by decide)
  · exact good_sound (a := 770) (b := 28769) sub' (by decide)
  · exact good_sound (a := 770) (b := 28769) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 770) (b := 28897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 31997) sub' (by decide)
  · exact good_sound (a := 770) (b := 28921) sub' (by decide)
  · exact good_sound (a := 770) (b := 28913) sub' (by decide)
  · exact good_sound (a := 770) (b := 28897) sub' (by decide)
  · exact good_sound (a := 770) (b := 28897) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 770) (b := 31993) sub' (by decide)
  · exact good_sound (a := 770) (b := 30969) sub' (by decide)
  · exact good_sound (a := 770) (b := 28897) sub' (by decide)
  · exact good_sound (a := 770) (b := 28897) sub' (by decide)
  · exact good_sound (a := 770) (b := 28897) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 429) (b := 28754) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_1
  · exact good_sound (a := 445) (b := 28738) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 445) (b := 29250) sub' (by decide)
  · exact good_sound (a := 429) (b := 31826) sub' (by decide)
  · exact good_sound (a := 429) (b := 30802) sub' (by decide)
  · exact good_sound (a := 445) (b := 28738) sub' (by decide)
  · exact good_sound (a := 445) (b := 28738) sub' (by decide)
  · exact good_sound (a := 445) (b := 28738) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30291

theorem PEqualNP.Outside.L_lib_30291 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30291.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
