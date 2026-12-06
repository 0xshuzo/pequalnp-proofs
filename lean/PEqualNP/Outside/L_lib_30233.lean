import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30233

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[5, 6], [2, 8], [3, 9], [9, 11], [0, 12], [6, 7], [1, 2], [1, 6], [2, 10], [0, 4], [2, 3], [4, 9], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [1, 0, 0, 80, 81, 2, 0, 3, 82, 4, 83, 84, 85]), (12, [0, 86, 87, 88, 89, 90, 0, 91, 92, 89, 93, 94, 0]), (0, [0, 95, 96, 97, 98, 0, 0, 99, 100, 98, 101, 102, 98]), (5, [103, 104, 105, 106, 103, 0, 0, 0, 107, 103, 108, 109, 103]), (10, [110, 110, 0, 0, 5, 110, 17, 110, 110, 110, 0, 20, 74]), (7, [111, 0, 112, 113, 6, 111, 0, 0, 11, 111, 12, 114, 13]), (2, [7, 115, 0, 0, 116, 9, 117, 10, 118, 0, 119, 120, 121]), (12, [0, 122, 8, 123, 124, 125, 0, 126, 127, 124, 128, 129, 0]), (11, [130, 131, 131, 131, 0, 132, 131, 133, 134, 0, 135, 0, 136]), (0, [0, 137, 138, 139, 140, 0, 0, 141, 142, 140, 143, 144, 140]), (5, [145, 146, 147, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (1, [152, 0, 0, 153, 154, 152, 155, 152, 0, 152, 156, 157, 158]), (8, [159, 160, 0, 161, 162, 159, 160, 159, 0, 159, 0, 163, 164]), (2, [14, 115, 0, 0, 116, 15, 117, 16, 118, 0, 119, 120, 165]), (4, [0, 166, 166, 167, 0, 168, 166, 169, 170, 171, 172, 173, 0]), (0, [0, 137, 138, 139, 140, 0, 0, 141, 142, 140, 143, 144, 140]), (5, [145, 146, 147, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (7, [111, 0, 174, 175, 176, 111, 0, 0, 18, 111, 19, 177, 176]), (1, [152, 0, 0, 153, 154, 152, 155, 152, 0, 152, 178, 157, 158]), (8, [159, 160, 0, 161, 162, 159, 160, 159, 0, 159, 0, 163, 164]), (8, [159, 159, 0, 21, 48, 159, 59, 159, 0, 159, 0, 61, 69]), (7, [111, 0, 179, 180, 22, 111, 0, 0, 27, 111, 161, 28, 44]), (2, [23, 115, 0, 0, 116, 25, 117, 26, 118, 0, 119, 120, 121]), (12, [0, 122, 24, 123, 124, 125, 0, 126, 127, 124, 128, 129, 0]), (3, [181, 182, 182, 0, 183, 184, 182, 185, 186, 0, 187, 0, 188]), (0, [0, 137, 189, 139, 140, 0, 0, 141, 142, 140, 143, 144, 140]), (5, [145, 146, 190, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (1, [152, 0, 0, 153, 154, 152, 155, 152, 0, 152, 156, 157, 158]), (1, [152, 0, 0, 29, 191, 152, 192, 152, 0, 152, 34, 39, 193]), (2, [30, 194, 0, 0, 195, 32, 117, 33, 196, 0, 197, 120, 198]), (12, [0, 122, 31, 123, 124, 199, 0, 200, 127, 124, 128, 129, 0]), (3, [201, 202, 203, 0, 204, 205, 202, 206, 207, 0, 208, 0, 209])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 137, 210, 139, 140, 0, 0, 211, 142, 140, 143, 144, 140]), (5, [145, 146, 212, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (2, [35, 194, 0, 0, 195, 37, 117, 38, 196, 0, 197, 120, 198]), (12, [0, 122, 36, 123, 124, 199, 0, 200, 127, 124, 128, 129, 0]), (3, [181, 203, 203, 0, 204, 184, 203, 185, 207, 0, 208, 0, 209]), (0, [0, 137, 189, 139, 140, 0, 0, 211, 142, 140, 143, 144, 140]), (5, [145, 146, 190, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (2, [40, 194, 0, 0, 195, 42, 117, 43, 196, 0, 197, 120, 198]), (12, [0, 122, 41, 123, 124, 199, 0, 200, 127, 124, 128, 129, 0]), (3, [181, 203, 203, 0, 204, 184, 203, 185, 207, 0, 208, 0, 209]), (0, [0, 137, 189, 139, 140, 0, 0, 211, 142, 140, 143, 144, 140]), (5, [145, 146, 190, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (2, [45, 115, 0, 0, 116, 46, 117, 47, 118, 0, 119, 120, 165]), (4, [0, 166, 166, 167, 0, 168, 166, 169, 170, 171, 172, 173, 0]), (0, [0, 137, 189, 139, 140, 0, 0, 141, 142, 140, 143, 144, 140]), (5, [145, 146, 190, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (7, [111, 0, 213, 214, 49, 111, 0, 0, 54, 111, 162, 215, 55]), (2, [50, 115, 0, 0, 116, 52, 117, 53, 118, 0, 119, 120, 121]), (12, [0, 122, 51, 123, 124, 125, 0, 126, 127, 124, 128, 129, 0]), (3, [216, 182, 182, 0, 183, 217, 182, 218, 186, 0, 187, 0, 188]), (0, [0, 137, 219, 139, 140, 0, 0, 141, 142, 140, 143, 144, 140]), (5, [145, 146, 220, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (1, [152, 0, 0, 153, 154, 152, 155, 152, 0, 152, 156, 157, 158]), (2, [56, 115, 0, 0, 116, 57, 117, 58, 118, 0, 119, 120, 165]), (4, [0, 166, 166, 167, 0, 168, 166, 169, 170, 171, 172, 173, 0]), (0, [0, 137, 219, 139, 140, 0, 0, 141, 142, 140, 143, 144, 140]), (5, [145, 146, 220, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (7, [221, 0, 222, 223, 221, 221, 0, 0, 60, 221, 160, 224, 221]), (1, [152, 0, 0, 153, 154, 152, 155, 152, 0, 152, 156, 157, 158]), (2, [62, 64, 0, 0, 116, 65, 117, 66, 67, 0, 225, 120, 165]), (12, [0, 122, 63, 123, 124, 226, 0, 227, 127, 124, 128, 129, 0]), (3, [216, 228, 229, 0, 183, 217, 228, 218, 228, 0, 228, 0, 230])]
private def br_2 : List (Nat × List Nat) := [(7, [115, 0, 112, 231, 115, 115, 0, 0, 232, 115, 233, 194, 115]), (0, [0, 137, 138, 139, 140, 0, 0, 234, 142, 140, 143, 144, 140]), (5, [145, 146, 147, 148, 145, 0, 0, 0, 149, 145, 150, 151, 145]), (1, [235, 0, 0, 236, 235, 235, 68, 235, 0, 235, 237, 238, 235]), (7, [239, 0, 155, 240, 239, 239, 0, 0, 155, 239, 155, 192, 239]), (7, [111, 0, 241, 242, 243, 111, 0, 0, 70, 111, 164, 244, 71]), (1, [152, 0, 0, 153, 154, 152, 155, 152, 0, 152, 156, 157, 158]), (4, [0, 166, 166, 166, 0, 72, 166, 73, 245, 246, 247, 166, 0]), (0, [0, 248, 249, 250, 251, 0, 0, 252, 253, 254, 255, 256, 257]), (5, [258, 259, 260, 261, 262, 0, 0, 0, 263, 258, 264, 265, 266]), (7, [111, 0, 267, 268, 269, 111, 0, 0, 75, 111, 76, 270, 77]), (1, [152, 0, 0, 153, 154, 152, 155, 152, 0, 152, 271, 157, 158]), (8, [159, 160, 0, 161, 162, 159, 160, 159, 0, 159, 0, 163, 164]), (4, [0, 166, 166, 166, 0, 78, 166, 79, 245, 272, 247, 166, 0]), (0, [0, 273, 274, 275, 276, 0, 0, 252, 277, 254, 278, 279, 257]), (5, [258, 280, 281, 282, 283, 0, 0, 0, 284, 258, 285, 286, 266])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(6232, 1959), (4176, 4015), (7512, 679), (7256, 935), (6224, 1967), (4160, 4031), (65, 7966), (65, 6684), (65, 6680), (65, 4624), (65, 8126), (65, 8094), (65, 7964), (65, 7708), (65, 6672), (96, 7967), (96, 6685), (96, 6681), (96, 4625), (96, 8095), (96, 7965), (96, 7709), (96, 6673), (192, 4657), (192, 7999), (192, 6717), (192, 6713), (192, 7997), (192, 7741), (192, 6705), (6236, 1955), (6238, 673)]
private def lf_1 : List (Nat × Nat) := [(7514, 677), (5458, 2729), (5458, 2721), (70, 4785), (4180, 4011), (68, 8123), (326, 4785), (1094, 4785), (6228, 1963), (4166, 689), (69, 7962), (71, 6680), (71, 4624), (71, 4784), (71, 4752), (71, 7960), (71, 7704), (71, 6672), (3403, 4628), (2126, 4785), (3434, 4628), (3530, 4628), (2382, 4785), (3150, 4785), (6222, 689), (100, 7963), (7514, 517), (102, 6681), (102, 4625), (102, 4753), (102, 7961), (102, 7705)]
private def lf_2 : List (Nat × Nat) := [(102, 6673), (198, 4657), (196, 7995), (7514, 549), (198, 6713), (198, 7993), (198, 7737), (198, 6705), (6236, 675), (6234, 1957), (4178, 4013), (66, 8125), (7258, 933), (6226, 1965), (4162, 4029), (6236, 931), (322, 7869), (6490, 1701), (4434, 3757), (6482, 1709), (4418, 3773), (4164, 4027), (2142, 4769), (71, 2584), (69, 4026), (69, 3994), (71, 3864), (71, 528), (71, 3608), (71, 2576), (1346, 6845), (1346, 6841)]
private def lf_3 : List (Nat × Nat) := [(1346, 4785), (1346, 6833), (1090, 7101), (6490, 677), (7506, 681), (331, 4628), (78, 4785), (4188, 4003), (362, 4628), (458, 4628), (334, 4785), (1102, 4785), (4174, 689), (6490, 517), (6490, 549), (4178, 2721), (66, 6833), (4162, 2737), (70, 6833), (4182, 2721), (326, 6833), (1094, 6833), (4166, 2737), (71, 6832), (71, 6800), (75, 4628), (74, 6837), (78, 6833), (4190, 2721), (106, 4628), (202, 4628), (334, 6833)]
private def lf_4 : List (Nat × Nat) := [(1102, 6833), (4174, 2737), (6234, 517), (102, 6801), (6234, 549), (4434, 2733), (4434, 2729), (4434, 2721), (1355, 4628), (1386, 4628), (1482, 4628), (4434, 2573), (4434, 2605), (322, 4785), (322, 6845), (322, 6841), (322, 6833), (1092, 7091), (69, 8122), (69, 8090), (1354, 4628), (76, 8115), (4172, 4019), (70, 6841), (70, 8121), (70, 7865), (100, 8091), (324, 4787), (324, 6843), (324, 7867), (324, 6835), (66, 4785)]
private def lf_5 : List (Nat × Nat) := [(66, 6841), (4418, 2749), (4418, 2745), (4418, 689), (4418, 2737), (2398, 4769), (4418, 528), (3166, 4769), (2172, 4867), (4418, 2589), (4418, 2585), (4418, 529), (2174, 4737), (2174, 4865), (2174, 513), (4418, 3613), (4418, 2577), (2174, 4609), (2270, 545), (2268, 4899), (4418, 2621), (4418, 2617), (4418, 561), (2270, 4897), (4418, 3645), (4418, 2609), (2270, 4641), (5442, 2749), (5442, 2745), (5442, 689), (5442, 2737), (5186, 3005)]
private def lf_6 : List (Nat × Nat) := [(5442, 528), (2172, 5891), (5442, 2589), (5442, 2585), (5442, 529), (2174, 5889), (2174, 5633), (5442, 2577), (2268, 5923), (5442, 2621), (5442, 2617), (5442, 561), (2270, 5921), (2270, 5665), (5442, 2609)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 80 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 80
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
private theorem cert_0 : check 2 1 (extend g_0 6 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 6 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 5 (extend g_s1 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 17 (extend g_s1 10 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 11

private def g_s3 : Graph := extend g_s2 8 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 22 (extend g_s3 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 27 (extend g_s3 7 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 28 (extend g_s3 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 44 (extend g_s3 7 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6238) (b := 673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6490) (b := 677) sub' (by decide)
  · exact good_sound (a := 7506) (b := 681) sub' (by decide)
  · exact sound deg 4 22 _ sub' cert_5
  · exact good_sound (a := 6238) (b := 673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact sound deg 2 27 _ sub' cert_6
  · exact good_sound (a := 6238) (b := 673) sub' (by decide)
  · exact good_sound (a := 6490) (b := 1701) sub' (by decide)
  · exact sound deg 5 28 _ sub' cert_7
  · exact sound deg 3 44 _ sub' cert_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 48 (extend g_s2 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 59 (extend g_s2 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 61 (extend g_s2 8 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 69 (extend g_s2 8 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6236) (b := 931) sub' (by decide)
  · exact good_sound (a := 6236) (b := 931) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact sound deg 5 48 _ sub' cert_9
  · exact good_sound (a := 6236) (b := 931) sub' (by decide)
  · exact sound deg 3 59 _ sub' cert_10
  · exact good_sound (a := 6236) (b := 931) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6236) (b := 931) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 61 _ sub' cert_11
  · exact sound deg 4 69 _ sub' cert_12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 74 (extend g_s1 10 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6236) (b := 1955) sub' (by decide)
  · exact good_sound (a := 6236) (b := 1955) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 5 5 _ sub' cert_3
  · exact good_sound (a := 6236) (b := 1955) sub' (by decide)
  · exact sound deg 3 17 _ sub' cert_4
  · exact good_sound (a := 6236) (b := 1955) sub' (by decide)
  · exact good_sound (a := 6236) (b := 1955) sub' (by decide)
  · exact good_sound (a := 6236) (b := 1955) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact sound deg 4 74 _ sub' cert_13

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6232) (b := 1959) sub' (by decide)
  · exact good_sound (a := 4176) (b := 4015) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 7512) (b := 679) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 7256) (b := 935) sub' (by decide)
  · exact good_sound (a := 6224) (b := 1967) sub' (by decide)
  · exact good_sound (a := 4160) (b := 4031) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30233

theorem PEqualNP.Outside.L_lib_30233 : let N : List (List ℕ) := [[5, 6], [2, 8], [3, 9], [9, 11], [0, 12], [6, 7], [1, 2], [1, 6], [2, 10], [0, 4], [2, 3], [4, 9], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30233.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
