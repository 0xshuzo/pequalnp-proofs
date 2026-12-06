import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29847

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 12 ∧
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
  a.testBit 5 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [85, 1, 85, 41, 0, 0, 0, 85, 85, 85, 85, 61, 85]), (10, [86, 2, 86, 0, 0, 34, 36, 86, 86, 86, 0, 39, 86]), (2, [87, 3, 0, 0, 15, 27, 29, 87, 87, 87, 0, 32, 87]), (5, [4, 88, 5, 89, 90, 0, 0, 10, 13, 91, 92, 93, 0]), (6, [0, 0, 94, 95, 96, 97, 0, 98, 99, 100, 101, 102, 103]), (9, [104, 0, 0, 105, 106, 6, 104, 104, 104, 0, 107, 108, 104]), (6, [0, 0, 7, 109, 110, 97, 0, 111, 112, 113, 114, 115, 116]), (1, [117, 0, 0, 0, 118, 8, 117, 117, 117, 117, 119, 9, 117]), (11, [120, 120, 121, 120, 0, 0, 120, 120, 120, 120, 121, 0, 120]), (3, [122, 123, 124, 0, 0, 124, 125, 126, 127, 128, 129, 0, 123]), (0, [0, 0, 130, 131, 132, 11, 133, 0, 134, 135, 136, 137, 138]), (6, [0, 0, 139, 140, 141, 97, 0, 12, 142, 143, 144, 145, 146]), (9, [147, 0, 0, 148, 149, 111, 111, 147, 147, 0, 150, 151, 147]), (9, [147, 0, 0, 152, 153, 154, 14, 147, 147, 0, 155, 156, 147]), (6, [0, 0, 157, 140, 141, 97, 0, 111, 112, 113, 144, 145, 158]), (5, [16, 88, 17, 89, 90, 0, 0, 22, 25, 91, 159, 93, 0]), (6, [0, 0, 94, 160, 161, 97, 0, 98, 99, 100, 162, 163, 164]), (9, [165, 0, 0, 166, 167, 18, 165, 165, 165, 0, 168, 169, 165]), (6, [0, 0, 19, 170, 171, 97, 0, 111, 112, 113, 172, 173, 174]), (11, [175, 175, 20, 175, 0, 0, 175, 175, 175, 175, 176, 0, 175]), (1, [177, 0, 0, 0, 118, 121, 177, 177, 177, 177, 178, 21, 177]), (3, [179, 179, 124, 0, 0, 124, 179, 179, 179, 179, 180, 0, 179]), (0, [0, 0, 130, 181, 182, 23, 183, 0, 134, 135, 184, 185, 186]), (6, [0, 0, 139, 140, 141, 97, 0, 24, 142, 143, 187, 145, 188]), (9, [189, 0, 0, 148, 149, 111, 111, 189, 189, 0, 190, 151, 189]), (9, [189, 0, 0, 152, 153, 154, 26, 189, 189, 0, 191, 156, 189]), (6, [0, 0, 157, 140, 141, 97, 0, 111, 112, 113, 187, 145, 192]), (5, [193, 88, 194, 89, 90, 0, 0, 195, 196, 197, 28, 93, 0]), (1, [198, 0, 0, 0, 199, 200, 198, 198, 198, 198, 200, 201, 198]), (6, [0, 0, 202, 140, 141, 97, 0, 203, 204, 205, 30, 145, 31]), (5, [162, 206, 172, 89, 90, 0, 0, 207, 208, 209, 92, 93, 0]), (5, [210, 211, 212, 89, 90, 0, 0, 213, 214, 215, 92, 93, 0])]
private def br_1 : List (Nat × List Nat) := [(5, [216, 88, 217, 89, 90, 0, 0, 218, 219, 91, 33, 93, 0]), (1, [198, 0, 0, 0, 199, 200, 198, 198, 198, 198, 200, 201, 198]), (5, [220, 88, 221, 222, 35, 0, 0, 223, 224, 91, 225, 93, 0]), (11, [226, 226, 226, 226, 0, 0, 226, 226, 226, 226, 226, 0, 226]), (6, [0, 0, 227, 228, 37, 97, 0, 229, 230, 231, 232, 145, 38]), (5, [233, 234, 171, 89, 90, 0, 0, 235, 236, 237, 238, 93, 0]), (5, [239, 240, 212, 89, 90, 0, 0, 241, 214, 242, 243, 93, 0]), (5, [244, 88, 245, 222, 40, 0, 0, 246, 247, 91, 248, 93, 0]), (11, [226, 226, 226, 226, 0, 0, 226, 226, 226, 226, 226, 0, 226]), (10, [86, 42, 86, 0, 0, 52, 54, 86, 86, 86, 0, 59, 86]), (9, [249, 0, 0, 250, 250, 43, 46, 249, 249, 0, 50, 250, 249]), (5, [251, 88, 44, 89, 90, 0, 0, 252, 154, 253, 45, 93, 0]), (1, [117, 0, 0, 0, 118, 254, 117, 117, 117, 117, 119, 255, 117]), (1, [198, 0, 0, 0, 199, 254, 254, 198, 198, 256, 257, 255, 198]), (5, [47, 258, 259, 89, 90, 0, 0, 48, 49, 91, 260, 93, 0]), (6, [0, 0, 94, 160, 160, 97, 0, 261, 262, 263, 162, 160, 210]), (6, [0, 0, 139, 140, 141, 97, 0, 111, 112, 113, 207, 145, 213]), (6, [0, 0, 157, 140, 141, 97, 0, 111, 112, 113, 208, 145, 214]), (2, [87, 264, 0, 0, 51, 264, 264, 87, 87, 87, 0, 265, 87]), (5, [266, 267, 168, 89, 90, 0, 0, 268, 191, 91, 159, 93, 0]), (5, [220, 88, 221, 222, 53, 0, 0, 223, 224, 91, 225, 93, 0]), (11, [226, 226, 226, 226, 0, 0, 226, 226, 226, 226, 226, 0, 226]), (6, [0, 0, 227, 55, 57, 97, 0, 229, 230, 231, 232, 145, 58]), (1, [269, 0, 0, 0, 56, 254, 254, 269, 269, 256, 257, 255, 269]), (5, [270, 271, 118, 89, 90, 0, 0, 272, 273, 274, 199, 93, 0]), (5, [233, 234, 171, 89, 90, 0, 0, 235, 236, 237, 238, 93, 0]), (5, [239, 240, 212, 89, 90, 0, 0, 241, 214, 242, 243, 93, 0]), (5, [244, 88, 245, 222, 60, 0, 0, 246, 247, 91, 248, 93, 0]), (11, [226, 226, 226, 226, 0, 0, 226, 226, 226, 226, 226, 0, 226]), (10, [86, 62, 86, 0, 0, 74, 76, 86, 86, 86, 0, 83, 86]), (9, [249, 0, 0, 250, 275, 63, 67, 249, 249, 0, 71, 275, 249]), (5, [251, 88, 64, 89, 90, 0, 0, 252, 154, 253, 66, 93, 0])]
private def br_2 : List (Nat × List Nat) := [(1, [117, 0, 0, 0, 118, 254, 117, 117, 117, 117, 119, 65, 117]), (3, [122, 123, 124, 0, 0, 124, 123, 126, 127, 128, 129, 0, 123]), (1, [198, 0, 0, 0, 199, 254, 254, 198, 198, 256, 257, 201, 198]), (5, [68, 258, 259, 89, 90, 0, 0, 69, 70, 91, 260, 93, 0]), (6, [0, 0, 94, 160, 163, 97, 0, 261, 262, 263, 162, 163, 210]), (6, [0, 0, 139, 140, 141, 97, 0, 111, 112, 113, 207, 276, 213]), (6, [0, 0, 157, 140, 141, 97, 0, 111, 112, 113, 208, 276, 214]), (2, [87, 264, 0, 0, 72, 264, 264, 87, 87, 87, 0, 73, 87]), (3, [277, 278, 279, 0, 0, 278, 278, 277, 277, 277, 277, 0, 277]), (3, [280, 278, 279, 0, 0, 278, 278, 280, 280, 280, 280, 0, 280]), (5, [220, 88, 221, 222, 75, 0, 0, 223, 224, 91, 225, 93, 0]), (3, [281, 281, 281, 0, 0, 278, 281, 281, 281, 281, 281, 0, 281]), (6, [0, 0, 227, 77, 80, 97, 0, 229, 230, 231, 232, 81, 82]), (1, [269, 0, 0, 0, 78, 254, 254, 269, 269, 256, 257, 79, 269]), (3, [282, 278, 282, 0, 0, 283, 283, 282, 282, 282, 282, 0, 282]), (3, [284, 278, 284, 0, 0, 283, 283, 284, 284, 284, 284, 0, 284]), (3, [285, 285, 285, 0, 0, 278, 278, 285, 285, 285, 285, 0, 285]), (3, [286, 286, 286, 0, 0, 278, 278, 286, 286, 286, 286, 0, 286]), (5, [239, 240, 212, 89, 90, 0, 0, 241, 214, 242, 243, 93, 0]), (5, [244, 88, 245, 222, 84, 0, 0, 246, 247, 91, 248, 93, 0]), (3, [281, 281, 281, 0, 0, 278, 281, 281, 281, 281, 281, 0, 281])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(2154, 6037), (122, 6021), (122, 4997), (2090, 6101), (56, 6087), (48, 6087), (2602, 5589), (1072, 5063), (2080, 6111), (2091, 5204), (39, 6232), (39, 4176), (96, 8095), (2091, 6100), (2091, 5972), (2091, 5716), (39, 7256), (39, 6224), (39, 4160), (38, 5057), (38, 7129), (38, 5073), (38, 8153), (38, 7121), (38, 6232), (38, 4176), (992, 7199), (864, 7327), (608, 7583), (38, 7256), (38, 6224), (38, 4160)]
private def lf_1 : List (Nat × Nat) := [(60, 5059), (2092, 5075), (60, 6083), (1076, 7115), (98, 8077), (429, 6226), (1076, 5067), (44, 7123), (108, 7059), (428, 6227), (300, 6355), (556, 6355), (1068, 7123), (2218, 5205), (166, 6233), (166, 4177), (166, 4161), (2218, 5973), (2218, 5717), (166, 7257), (166, 6225), (102, 4097), (2218, 5204), (120, 6023), (112, 6023), (2218, 5972), (2218, 5716), (1136, 4999), (2144, 6047), (166, 4160), (102, 4993), (1016, 5127)]
private def lf_2 : List (Nat × Nat) := [(1008, 5127), (2032, 4103), (3040, 5151), (824, 5319), (816, 5319), (800, 7391), (1840, 4295), (2848, 5343), (2858, 5204), (294, 4160), (3114, 5077), (1063, 6232), (1063, 4176), (2095, 5200), (1063, 6224), (55, 4160), (52, 5057), (1062, 7129), (2092, 5073), (2092, 6097), (1062, 7121), (1062, 6232), (2092, 4176), (2092, 5200), (1062, 6224), (52, 4160), (52, 7115), (52, 8139), (52, 5059), (52, 6083), (52, 5067), (52, 6091)]
private def lf_3 : List (Nat × Nat) := [(1190, 6233), (1190, 4177), (182, 4161), (2222, 5201), (1190, 6225), (118, 4097), (3176, 5015), (182, 4160), (118, 4993), (4072, 4119), (3880, 4311), (308, 4160), (421, 6234), (36, 7131), (420, 6235), (292, 6363), (548, 6363), (1072, 5059), (3112, 5075), (1058, 7133), (3106, 5085), (100, 7067), (484, 6171), (356, 6299), (612, 6299), (2094, 5200), (2222, 5200), (2348, 5200), (2606, 5200), (1063, 4160), (1062, 4160), (60, 4160)]
private def lf_4 : List (Nat × Nat) := [(1190, 4160), (316, 4160), (1574, 4160), (2469, 4186), (2084, 5083), (2468, 4187), (2340, 4315), (1445, 6234), (1060, 7131), (2088, 6103), (1444, 6235), (1316, 6363), (1056, 7135), (48, 8143), (1124, 7067), (2152, 6039), (1508, 6171), (1380, 6299), (1636, 6299), (1120, 7071), (2095, 4176), (2094, 4176), (2222, 4176), (2348, 4176), (2606, 4176), (3112, 4176), (63, 4160), (62, 4160), (190, 4160), (574, 4160), (1072, 4160), (3493, 4186)]
private def lf_5 : List (Nat × Nat) := [(3108, 5083), (3492, 4187), (3364, 4315), (3104, 5087), (1126, 4993), (1126, 7065), (929, 7262), (928, 7263), (544, 7647), (98, 8093), (2146, 6045), (610, 7581), (1122, 7069), (1062, 5057), (60, 5057), (1072, 5057), (1063, 5056), (1063, 4928), (1063, 4672), (102, 8089), (2150, 6041), (4009, 4182), (2094, 6097), (4008, 4183), (120, 4995), (2477, 4178), (50, 6085), (2476, 4179), (2348, 4307), (562, 5573), (1126, 7057), (2144, 6023)]
private def lf_6 : List (Nat × Nat) := [(118, 6025), (106, 8085), (110, 8081), (2150, 6025), (48, 6095), (114, 6029), (104, 8087), (2146, 6029), (112, 6031), (2144, 6031)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 85 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 85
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

private def g_s1 : Graph := extend g_0 4 1

private def g_s2 : Graph := extend g_s1 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 2 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 16 (extend g_s3 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 17 (extend g_s3 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 22 (extend g_s3 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 25 (extend g_s3 5 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 16 _ sub' cert_1
  · exact good_sound (a := 2090) (b := 6101) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_2
  · exact good_sound (a := 56) (b := 6087) sub' (by decide)
  · exact good_sound (a := 48) (b := 6087) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 22 _ sub' cert_3
  · exact sound deg 3 25 _ sub' cert_4
  · exact good_sound (a := 2602) (b := 5589) sub' (by decide)
  · exact good_sound (a := 3114) (b := 5077) sub' (by decide)
  · exact good_sound (a := 2080) (b := 6111) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 27 (extend g_s2 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 29 (extend g_s2 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 32 (extend g_s2 2 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 122) (b := 4997) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact sound deg 3 27 _ sub' cert_5
  · exact sound deg 3 29 _ sub' cert_6
  · exact good_sound (a := 122) (b := 4997) sub' (by decide)
  · exact good_sound (a := 122) (b := 4997) sub' (by decide)
  · exact good_sound (a := 122) (b := 4997) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 32 _ sub' cert_7
  · exact good_sound (a := 122) (b := 4997) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 34 (extend g_s1 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 36 (extend g_s1 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 39 (extend g_s1 10 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 122) (b := 6021) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 122) (b := 6021) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 34 _ sub' cert_8
  · exact sound deg 3 36 _ sub' cert_9
  · exact good_sound (a := 122) (b := 6021) sub' (by decide)
  · exact good_sound (a := 122) (b := 6021) sub' (by decide)
  · exact good_sound (a := 122) (b := 6021) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 39 _ sub' cert_10
  · exact good_sound (a := 122) (b := 6021) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 41 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 61 (extend g_0 4 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)
  · exact sound deg 5 41 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)
  · exact sound deg 6 61 _ sub' cert_12
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29847

theorem PEqualNP.Outside.L_lib_29847 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29847.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
