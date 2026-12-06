import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30306

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 10], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 12 ∧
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
  a.testBit 2 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [61, 1, 0, 0, 0, 62, 2, 63, 64, 65, 66, 67, 11, 47]), (9, [68, 0, 0, 69, 70, 68, 68, 68, 68, 0, 71, 72, 68, 68]), (9, [73, 0, 0, 74, 75, 73, 3, 73, 73, 0, 76, 77, 73, 7]), (4, [78, 79, 80, 81, 0, 0, 4, 82, 83, 84, 85, 86, 0, 87]), (5, [0, 88, 89, 89, 89, 0, 0, 5, 6, 90, 91, 92, 93, 94]), (0, [0, 0, 95, 96, 97, 98, 99, 0, 100, 101, 102, 103, 99, 99]), (7, [104, 0, 105, 106, 107, 108, 104, 0, 0, 109, 110, 111, 104, 104]), (4, [78, 79, 80, 81, 0, 0, 8, 82, 83, 84, 85, 86, 0, 10]), (6, [0, 112, 113, 114, 114, 9, 0, 115, 116, 117, 118, 119, 120, 0]), (11, [121, 122, 123, 123, 0, 0, 124, 125, 126, 127, 123, 0, 124, 128]), (6, [0, 129, 113, 130, 131, 132, 0, 133, 134, 135, 136, 137, 120, 0]), (11, [12, 124, 26, 124, 0, 0, 124, 29, 35, 138, 124, 0, 124, 124]), (1, [13, 0, 0, 0, 139, 140, 141, 17, 20, 142, 24, 25, 141, 141]), (5, [0, 14, 143, 143, 143, 0, 0, 144, 145, 146, 147, 148, 149, 16]), (4, [78, 15, 80, 150, 0, 0, 151, 152, 153, 154, 155, 156, 0, 157]), (9, [79, 0, 0, 158, 159, 79, 79, 79, 79, 0, 160, 161, 79, 79]), (13, [0, 0, 162, 162, 162, 162, 163, 164, 165, 166, 167, 168, 163, 0]), (5, [0, 18, 143, 143, 143, 0, 0, 169, 145, 146, 147, 148, 149, 19]), (0, [0, 0, 170, 170, 170, 170, 171, 0, 172, 173, 174, 175, 171, 171]), (13, [0, 0, 162, 162, 162, 162, 163, 176, 165, 166, 167, 168, 163, 0]), (5, [0, 21, 143, 143, 143, 0, 0, 169, 177, 178, 147, 148, 149, 23]), (4, [78, 22, 80, 150, 0, 0, 151, 82, 83, 84, 155, 156, 0, 157]), (9, [79, 0, 0, 158, 159, 79, 79, 79, 79, 0, 160, 161, 79, 79]), (13, [0, 0, 162, 162, 162, 162, 163, 176, 179, 180, 167, 168, 163, 0]), (3, [181, 182, 183, 0, 0, 184, 182, 185, 186, 187, 0, 188, 182, 182]), (10, [189, 190, 191, 191, 0, 192, 190, 193, 194, 195, 0, 0, 190, 190]), (1, [196, 0, 0, 0, 197, 196, 141, 196, 196, 142, 27, 28, 141, 141]), (3, [181, 182, 183, 0, 0, 184, 182, 185, 186, 187, 0, 198, 182, 182]), (10, [189, 190, 191, 191, 0, 192, 190, 193, 194, 195, 0, 0, 190, 190]), (0, [0, 0, 199, 30, 200, 201, 201, 0, 202, 203, 31, 33, 201, 201]), (1, [204, 0, 0, 0, 205, 204, 206, 170, 207, 208, 209, 210, 206, 206]), (1, [204, 0, 0, 0, 205, 204, 211, 212, 213, 214, 32, 215, 211, 211])]
private def br_1 : List (Nat × List Nat) := [(3, [181, 216, 183, 0, 0, 184, 217, 218, 186, 187, 0, 219, 220, 221]), (4, [78, 222, 80, 223, 0, 0, 103, 224, 225, 226, 227, 34, 0, 228]), (10, [229, 230, 231, 231, 0, 229, 232, 233, 234, 235, 0, 0, 229, 236]), (1, [237, 0, 0, 0, 238, 237, 141, 237, 36, 142, 45, 46, 141, 141]), (7, [239, 0, 239, 239, 239, 239, 240, 0, 0, 37, 241, 242, 240, 240]), (0, [0, 0, 207, 207, 207, 207, 243, 0, 38, 42, 213, 244, 243, 243]), (4, [245, 39, 80, 150, 0, 0, 40, 82, 246, 84, 155, 156, 0, 41]), (8, [247, 248, 0, 249, 250, 247, 247, 247, 0, 0, 251, 252, 247, 247]), (8, [253, 248, 0, 254, 250, 253, 248, 253, 0, 0, 255, 256, 248, 248]), (8, [257, 248, 0, 254, 250, 257, 248, 257, 0, 0, 255, 256, 248, 248]), (8, [43, 258, 0, 259, 260, 44, 258, 261, 0, 0, 262, 263, 258, 258]), (4, [264, 247, 80, 150, 0, 0, 253, 265, 246, 266, 155, 156, 0, 257]), (4, [267, 247, 80, 150, 0, 0, 253, 265, 246, 266, 155, 156, 0, 257]), (3, [181, 182, 183, 0, 0, 184, 182, 185, 186, 187, 0, 268, 182, 182]), (10, [189, 190, 191, 191, 0, 192, 190, 193, 194, 195, 0, 0, 190, 190]), (9, [269, 0, 0, 270, 271, 269, 269, 269, 269, 0, 272, 273, 269, 48]), (4, [78, 79, 80, 81, 0, 0, 49, 82, 83, 84, 85, 86, 0, 50]), (6, [0, 112, 114, 114, 114, 274, 0, 115, 116, 117, 118, 119, 120, 0]), (8, [257, 51, 0, 275, 276, 257, 257, 257, 0, 0, 277, 278, 257, 56]), (5, [0, 88, 89, 89, 89, 0, 0, 52, 53, 279, 91, 92, 280, 54]), (0, [0, 0, 281, 282, 97, 283, 99, 0, 100, 101, 284, 228, 99, 99]), (7, [104, 0, 285, 286, 107, 287, 104, 0, 0, 109, 288, 289, 104, 104]), (13, [0, 0, 290, 55, 291, 292, 163, 293, 294, 295, 296, 297, 163, 0]), (1, [298, 0, 0, 0, 299, 298, 298, 298, 298, 298, 300, 301, 298, 141]), (5, [0, 88, 89, 89, 89, 0, 0, 57, 58, 302, 91, 92, 280, 59]), (0, [0, 0, 281, 282, 97, 283, 99, 0, 100, 101, 284, 228, 99, 99]), (7, [104, 0, 285, 286, 107, 287, 104, 0, 0, 109, 288, 289, 104, 104]), (13, [0, 0, 290, 60, 291, 292, 163, 293, 294, 295, 296, 297, 163, 0]), (1, [298, 0, 0, 0, 299, 298, 298, 298, 298, 298, 300, 301, 298, 141])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(389, 15482), (421, 15450), (388, 15483), (260, 15611), (516, 15611), (3493, 12378), (2469, 13402), (6, 13281), (6, 16377), (6, 13297), (6, 16369), (6, 15345), (8262, 5025), (8262, 8121), (8262, 5041), (8262, 8113), (8262, 7089), (405, 15466), (30, 13281), (20, 16363), (28, 13281), (404, 15467), (276, 15595), (532, 15595), (1052, 13281), (2076, 13281), (8222, 5089), (62, 13249), (60, 13249), (469, 7722), (1084, 13249), (2108, 13249)]
private def lf_1 : List (Nat × Nat) := [(95, 4128), (8254, 5057), (85, 8106), (8278, 7209), (3246, 12369), (8286, 4129), (190, 12353), (190, 13121), (190, 12865), (8286, 7201), (8286, 6177), (316, 12481), (213, 7978), (8278, 7337), (3372, 12497), (8286, 4257), (316, 12993), (8286, 7329), (8286, 6305), (94, 13217), (68, 16315), (92, 13217), (468, 7211), (340, 7339), (596, 7339), (1116, 13217), (2140, 13217), (63, 4160), (3087, 4192), (3086, 13281), (3084, 13281), (437, 15434)]
private def lf_2 : List (Nat × Nat) := [(3214, 4192), (3340, 4192), (3596, 4192), (11278, 4192), (8597, 7274), (8214, 7272), (3119, 4176), (8222, 4192), (452, 15419), (324, 15547), (8597, 7786), (8222, 7264), (8222, 6240), (437, 15946), (3469, 12402), (3469, 12386), (445, 12354), (445, 12866), (60, 13251), (444, 12355), (316, 12483), (572, 12483), (1084, 13251), (2108, 13251), (3087, 4128), (28, 13283), (469, 7210), (412, 12387), (284, 12515), (540, 12515), (1052, 13283), (2076, 13283)]
private def lf_3 : List (Nat × Nat) := [(8597, 7210), (22, 16361), (3118, 13265), (30, 16353), (30, 15329), (8252, 5059), (63, 12352), (8636, 4163), (8508, 4291), (8764, 4291), (9276, 5059), (10300, 5059), (436, 15435), (61, 13250), (62, 12353), (317, 12482), (573, 12482), (62, 15425), (62, 14401), (8628, 7243), (308, 15563), (564, 15563), (8500, 7371), (8756, 7371), (397, 15474), (437, 12362), (12, 16371), (429, 15442), (396, 15475), (268, 15603), (524, 15603), (2445, 13426)]
private def lf_4 : List (Nat × Nat) := [(1421, 14450), (437, 13386), (1036, 15347), (1453, 14418), (1420, 14451), (1292, 14579), (1548, 14579), (3084, 13283), (3084, 13299), (2060, 14323), (53, 16330), (3214, 12401), (3214, 12385), (309, 15562), (565, 15562), (3468, 12387), (3117, 12370), (61, 12354), (61, 13122), (61, 12866), (61, 16322), (61, 15298), (1085, 12354), (1085, 13250), (1085, 13122), (1085, 12866), (1085, 15298), (14, 15473), (8270, 7217), (142, 15473), (2477, 13394), (1077, 12362)]
private def lf_5 : List (Nat × Nat) := [(8206, 7281), (30, 14433), (28, 14433), (158, 14433), (284, 14433), (540, 14433), (1052, 14433), (8222, 6241), (2068, 14315), (1038, 14449), (1036, 14449), (9294, 6193), (1166, 14449), (1292, 14449), (1548, 14449), (9230, 6257), (3340, 12515), (3340, 12531), (189, 13122), (3340, 12513), (1213, 13122), (2237, 13122), (3340, 12385), (2109, 13122), (277, 15466), (276, 16107), (30, 12769), (701, 12610), (22, 15849), (3757, 12626), (30, 15841), (30, 14817)]
private def lf_6 : List (Nat × Nat) := [(8286, 4513), (693, 15690), (701, 15682), (701, 14658), (8222, 4577), (573, 12610), (565, 15690), (3629, 12626), (573, 12738), (573, 15682), (573, 14658), (533, 15466), (668, 12643), (540, 12771), (541, 12642), (2316, 13555), (8198, 5089), (8198, 8185), (8198, 5105), (8198, 8177), (8198, 7153), (8198, 4192), (8214, 7657), (8198, 4593), (8222, 7649), (8222, 6625), (8597, 7722), (8222, 4128), (8213, 8106), (8214, 7273), (8222, 4193), (8222, 7265)]
private def lf_7 : List (Nat × Nat) := [(8341, 7978), (8214, 7401), (8222, 4321), (8222, 7393), (8222, 6369), (8196, 8187), (3119, 12368), (8228, 8155), (63, 13248), (63, 13120), (63, 12864), (11300, 5083), (10276, 6107), (8220, 5091), (11308, 5075), (8220, 8163), (8220, 7139), (572, 12737)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 61 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 61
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
private theorem cert_0 : check 2 1 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 2 (extend g_0 2 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 12 (extend g_s1 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 26 (extend g_s1 11 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 29 (extend g_s1 11 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 35 (extend g_s1 11 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 12 _ sub' cert_2
  · exact good_sound (a := 437) (b := 15434) sub' (by decide)
  · exact sound deg 3 26 _ sub' cert_3
  · exact good_sound (a := 437) (b := 15434) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 437) (b := 15434) sub' (by decide)
  · exact sound deg 4 29 _ sub' cert_4
  · exact sound deg 6 35 _ sub' cert_5
  · exact good_sound (a := 437) (b := 15946) sub' (by decide)
  · exact good_sound (a := 437) (b := 15434) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 437) (b := 15434) sub' (by decide)
  · exact good_sound (a := 437) (b := 15434) sub' (by decide)

private def g_s2 : Graph := extend g_0 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 48 (extend g_s2 9 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8198) (b := 5089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 8185) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5089) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5089) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5089) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8198) (b := 8177) sub' (by decide)
  · exact good_sound (a := 8198) (b := 7153) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5089) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_6

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 15482) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 421) (b := 15450) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_1
  · exact good_sound (a := 388) (b := 15483) sub' (by decide)
  · exact good_sound (a := 260) (b := 15611) sub' (by decide)
  · exact good_sound (a := 516) (b := 15611) sub' (by decide)
  · exact good_sound (a := 3493) (b := 12378) sub' (by decide)
  · exact good_sound (a := 2469) (b := 13402) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_2 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30306

theorem PEqualNP.Outside.L_lib_30306 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30306.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
