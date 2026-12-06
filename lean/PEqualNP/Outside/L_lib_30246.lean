import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30246

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 2], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 4 ∧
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
  a.testBit 3 && b.testBit 4 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 76, 1, 76, 76, 76, 76, 76, 76, 76, 3, 31, 76, 0]), (3, [77, 0, 78, 0, 0, 2, 79, 80, 81, 82, 83, 84, 85, 86, 87]), (10, [88, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 91, 92, 93, 94]), (1, [95, 0, 0, 96, 4, 97, 98, 99, 100, 101, 102, 0, 103, 12, 25]), (3, [77, 0, 104, 0, 0, 5, 105, 106, 107, 108, 109, 110, 85, 111, 112]), (10, [88, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 91, 92, 6, 9]), (2, [0, 113, 0, 7, 114, 114, 114, 114, 114, 114, 114, 115, 116, 0, 117]), (0, [0, 0, 8, 0, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118]), (12, [0, 119, 0, 119, 120, 120, 120, 120, 120, 120, 120, 120, 0, 120, 120]), (12, [0, 10, 0, 121, 122, 122, 122, 122, 122, 122, 122, 122, 0, 123, 122]), (13, [0, 124, 125, 11, 125, 125, 125, 125, 125, 125, 125, 124, 124, 0, 0]), (0, [0, 0, 119, 0, 126, 126, 126, 126, 126, 126, 126, 126, 126, 119, 126]), (0, [0, 0, 127, 0, 127, 127, 127, 127, 127, 127, 127, 128, 129, 13, 19]), (2, [0, 14, 0, 16, 114, 114, 114, 114, 114, 114, 114, 130, 131, 0, 132]), (3, [77, 0, 133, 0, 0, 15, 134, 135, 136, 137, 138, 139, 85, 140, 141]), (10, [118, 0, 0, 89, 142, 142, 142, 142, 142, 142, 0, 118, 118, 118, 118]), (10, [118, 0, 0, 17, 142, 142, 142, 142, 142, 142, 0, 118, 118, 118, 118]), (3, [77, 0, 143, 0, 0, 89, 144, 145, 146, 147, 148, 149, 85, 18, 150]), (12, [0, 119, 0, 119, 151, 152, 153, 154, 155, 156, 157, 119, 0, 158, 159]), (2, [0, 20, 0, 22, 114, 114, 114, 114, 114, 114, 114, 130, 131, 0, 132]), (3, [77, 0, 133, 0, 0, 21, 134, 135, 136, 137, 138, 139, 85, 140, 141]), (10, [160, 0, 0, 89, 142, 142, 142, 142, 142, 142, 0, 160, 160, 118, 160]), (10, [160, 0, 0, 23, 142, 142, 142, 142, 142, 142, 0, 160, 160, 118, 160]), (3, [77, 0, 143, 0, 0, 89, 144, 145, 146, 147, 148, 149, 85, 24, 150]), (12, [0, 119, 0, 119, 151, 152, 153, 154, 155, 156, 157, 119, 0, 158, 161]), (0, [0, 0, 162, 0, 162, 162, 162, 162, 162, 162, 162, 163, 164, 162, 26]), (3, [77, 0, 165, 0, 0, 27, 166, 167, 168, 169, 170, 171, 85, 172, 30]), (10, [88, 0, 0, 89, 173, 173, 173, 173, 173, 173, 0, 91, 92, 28, 29]), (2, [0, 118, 0, 118, 174, 174, 174, 174, 174, 174, 174, 175, 176, 0, 117]), (12, [0, 119, 0, 119, 122, 122, 122, 122, 122, 122, 122, 122, 0, 123, 122]), (12, [0, 119, 0, 119, 177, 152, 153, 154, 155, 156, 157, 119, 0, 158, 178]), (11, [179, 180, 0, 180, 32, 181, 182, 183, 184, 185, 186, 0, 0, 40, 68])]
private def br_1 : List (Nat × List Nat) := [(3, [77, 0, 187, 0, 0, 33, 188, 189, 190, 191, 192, 84, 85, 193, 194]), (10, [88, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 195, 92, 34, 37]), (2, [0, 113, 0, 35, 114, 114, 114, 114, 114, 114, 114, 115, 116, 0, 117]), (0, [0, 0, 36, 0, 196, 196, 196, 196, 196, 196, 196, 118, 196, 196, 196]), (12, [0, 119, 0, 119, 197, 197, 197, 197, 197, 197, 197, 120, 0, 197, 197]), (12, [0, 38, 0, 198, 199, 199, 199, 199, 199, 199, 199, 122, 0, 200, 199]), (13, [0, 124, 125, 39, 125, 125, 125, 125, 125, 125, 125, 124, 124, 0, 0]), (0, [0, 0, 119, 0, 201, 201, 201, 201, 201, 201, 201, 126, 201, 119, 201]), (0, [0, 0, 202, 0, 202, 202, 202, 202, 202, 202, 202, 41, 203, 58, 63]), (1, [204, 0, 0, 205, 42, 206, 207, 208, 209, 210, 211, 0, 52, 128, 163]), (3, [77, 0, 212, 0, 0, 43, 213, 214, 215, 216, 217, 110, 85, 111, 112]), (4, [218, 219, 0, 44, 0, 0, 47, 220, 221, 222, 223, 218, 218, 219, 219]), (10, [224, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 224, 224, 45, 46]), (2, [0, 118, 0, 118, 114, 114, 114, 114, 114, 114, 114, 115, 225, 0, 226]), (2, [0, 118, 0, 118, 114, 114, 114, 114, 114, 114, 114, 227, 225, 0, 228]), (5, [229, 0, 230, 231, 232, 0, 0, 48, 233, 234, 235, 229, 229, 236, 237]), (6, [238, 239, 0, 240, 241, 241, 0, 0, 49, 242, 243, 238, 238, 239, 239]), (7, [244, 0, 245, 246, 247, 247, 247, 0, 0, 50, 248, 244, 244, 249, 250]), (8, [251, 252, 0, 253, 254, 254, 254, 254, 0, 0, 51, 251, 251, 252, 252]), (9, [255, 0, 256, 257, 258, 258, 258, 258, 258, 0, 0, 255, 255, 259, 260]), (2, [0, 53, 0, 55, 114, 114, 114, 114, 114, 114, 114, 261, 262, 0, 228]), (3, [77, 0, 212, 0, 0, 54, 213, 214, 215, 216, 217, 84, 85, 140, 141]), (10, [118, 0, 0, 89, 142, 142, 142, 142, 142, 142, 0, 118, 118, 118, 118]), (10, [118, 0, 0, 56, 142, 142, 142, 142, 142, 142, 0, 118, 118, 118, 118]), (3, [77, 0, 143, 0, 0, 89, 144, 145, 146, 147, 148, 263, 85, 57, 264]), (12, [0, 265, 0, 265, 151, 266, 267, 268, 269, 270, 271, 151, 0, 272, 273]), (12, [0, 119, 0, 119, 59, 152, 153, 154, 155, 156, 157, 119, 0, 61, 159]), (3, [77, 0, 274, 0, 0, 60, 275, 276, 277, 278, 279, 84, 85, 151, 177]), (10, [88, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 123, 280, 200, 199]), (3, [77, 0, 274, 0, 0, 62, 275, 276, 277, 278, 279, 84, 85, 281, 281]), (10, [88, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 123, 200, 200, 200]), (13, [0, 282, 283, 282, 283, 283, 283, 283, 283, 283, 283, 282, 64, 0, 0])]
private def br_2 : List (Nat × List Nat) := [(3, [77, 0, 212, 0, 0, 65, 213, 214, 215, 216, 217, 84, 85, 67, 284]), (10, [285, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 91, 92, 66, 285]), (2, [0, 196, 0, 196, 114, 114, 114, 114, 114, 114, 114, 286, 287, 0, 228]), (12, [0, 119, 0, 119, 151, 152, 153, 154, 155, 156, 157, 119, 0, 288, 161]), (3, [77, 0, 289, 0, 0, 69, 290, 291, 292, 293, 294, 84, 85, 295, 75]), (10, [88, 0, 0, 89, 90, 90, 90, 90, 90, 90, 0, 91, 92, 70, 72]), (2, [0, 117, 0, 71, 296, 296, 296, 296, 296, 296, 296, 117, 297, 0, 117]), (0, [0, 0, 298, 0, 196, 196, 196, 196, 196, 196, 196, 118, 196, 196, 196]), (12, [0, 73, 0, 198, 199, 199, 199, 199, 199, 199, 199, 122, 0, 200, 199]), (0, [0, 0, 119, 0, 119, 119, 119, 119, 119, 119, 119, 74, 299, 119, 119]), (13, [0, 126, 126, 126, 125, 125, 125, 125, 125, 125, 125, 124, 300, 0, 0]), (12, [0, 177, 0, 301, 177, 177, 177, 177, 177, 177, 177, 177, 0, 281, 301])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(6155, 26612), (9, 32758), (24588, 8179), (24652, 6195), (24972, 6195), (24844, 6387), (26124, 6387), (25612, 7155), (6153, 26614), (4105, 28662), (24584, 8183), (16392, 16375), (2025, 30742), (2024, 30743), (15, 2032), (8169, 24598), (6121, 26646), (26600, 6167), (18408, 14359), (11, 32756), (10, 32756), (42, 30740), (202, 30740), (138, 30836), (778, 30836), (522, 31220), (1034, 31220), (4107, 28660), (13, 2034), (77, 50), (397, 50), (269, 242)]
private def lf_1 : List (Nat × Nat) := [(1549, 242), (1037, 1010), (2061, 2034), (8201, 2034), (16393, 2034), (10217, 6166), (6155, 2036), (10217, 6164), (10217, 4116), (10217, 22550), (14, 32753), (6154, 26613), (14, 32752), (24552, 8215), (15, 24560), (15, 32752), (18409, 14358), (6154, 10228), (8206, 24561), (24586, 2037), (24586, 8181), (24586, 6133), (8203, 8180), (8203, 6132), (8203, 24564), (13, 26610), (77, 24626), (397, 24626), (269, 24818), (1549, 24818), (1037, 25586), (2061, 26610)]
private def lf_2 : List (Nat × Nat) := [(8201, 8182), (16393, 8182), (14, 2032), (12, 32755), (76, 30771), (396, 30771), (268, 30963), (1544, 31223), (1032, 31735), (2060, 26611), (18444, 10227), (8201, 8178), (6186, 24597), (6346, 24597), (6282, 24693), (6922, 24693), (6666, 25077), (7178, 25077), (30728, 2039), (22538, 10229), (14, 24561), (8201, 24562), (16394, 10229), (16394, 16373), (16394, 14325), (13, 18418), (77, 16434), (397, 16434), (269, 16626), (1549, 16626), (1037, 17394), (2061, 18418)]
private def lf_3 : List (Nat × Nat) := [(8201, 18418), (16394, 2032), (16394, 2036), (16394, 8180), (16394, 6132), (16393, 8178), (22536, 10231), (2059, 30708), (2058, 30708), (2090, 28692), (2250, 28692), (2186, 28788), (2826, 28788), (2570, 29172), (3082, 29172), (13, 4082), (77, 2098), (397, 2098), (269, 2290), (1549, 2290), (1037, 3058), (8201, 4082), (16393, 4082), (15, 4080), (14, 30705), (14, 30704), (22504, 10263), (15, 22512), (15, 30704), (8206, 22513), (26634, 2037), (26634, 6133)]
private def lf_4 : List (Nat × Nat) := [(11, 30708), (10, 32757), (42, 30741), (202, 30741), (138, 30837), (778, 30837), (522, 31221), (1034, 31221), (13, 28658), (77, 26674), (397, 26674), (269, 26866), (1549, 26866), (1037, 27634), (24590, 6161), (109, 26642), (109, 28562), (109, 28434), (109, 28178), (109, 27666), (24590, 8177), (4110, 28657), (16398, 16369), (18409, 6164), (10251, 22516), (24590, 6193), (45, 28626), (40, 32727), (15, 48), (301, 26834), (1581, 26834), (1069, 27602)]
private def lf_5 : List (Nat × Nat) := [(8233, 2002), (16425, 2002), (24590, 6257), (429, 26706), (104, 30743), (15, 112), (429, 28242), (429, 27730), (24590, 6385), (173, 28498), (168, 32599), (15, 240), (1197, 27474), (8361, 1874), (16553, 1874), (24590, 6641), (1709, 26962), (360, 30743), (15, 496), (24590, 7153), (685, 27986), (744, 30743), (15, 1008), (8873, 1362), (17065, 1362), (4107, 4084), (10251, 6132), (2060, 6131), (20492, 12275), (4106, 28661), (4138, 26645), (4298, 26645)]
private def lf_6 : List (Nat × Nat) := [(4234, 26741), (4874, 26741), (4618, 27125), (5130, 27125), (28682, 4085), (20490, 12277), (13, 32754), (77, 30770), (397, 30770), (269, 30962), (1549, 30962), (1037, 31730), (15, 6128), (28680, 4087), (10250, 22517), (6155, 10228), (16393, 16374), (12302, 18417), (2062, 30705), (4110, 26609), (14346, 18421), (13, 20466), (77, 18482), (397, 18482), (269, 18674), (1549, 18674), (1037, 19442), (8201, 20466), (18442, 2036), (18442, 6132), (18442, 10229), (18442, 14325)]
private def lf_7 : List (Nat × Nat) := [(12302, 20465), (20488, 12279)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 76 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 76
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
private theorem cert_0 : check 3 1 (extend g_0 14 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s1 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 12 (extend g_s1 1 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 25 (extend g_s1 1 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 32756) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10) (b := 32756) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 42) (b := 30740) sub' (by decide)
  · exact good_sound (a := 202) (b := 30740) sub' (by decide)
  · exact good_sound (a := 138) (b := 30836) sub' (by decide)
  · exact good_sound (a := 778) (b := 30836) sub' (by decide)
  · exact good_sound (a := 522) (b := 31220) sub' (by decide)
  · exact good_sound (a := 1034) (b := 31220) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4107) (b := 28660) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_2
  · exact sound deg 5 25 _ sub' cert_3

private def g_s2 : Graph := extend g_0 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 32 (extend g_s2 11 4) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 11 13

private def g_s4 : Graph := extend g_s3 0 11

private def g_s5 : Graph := extend g_s4 1 4

private def g_s6 : Graph := extend g_s5 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 44 (extend g_s6 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 47 (extend g_s6 4 6) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24590) (b := 6161) sub' (by decide)
  · exact good_sound (a := 109) (b := 26642) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 44 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 47 _ sub' cert_6
  · exact good_sound (a := 109) (b := 28562) sub' (by decide)
  · exact good_sound (a := 109) (b := 28434) sub' (by decide)
  · exact good_sound (a := 109) (b := 28178) sub' (by decide)
  · exact good_sound (a := 109) (b := 27666) sub' (by decide)
  · exact good_sound (a := 24590) (b := 6161) sub' (by decide)
  · exact good_sound (a := 24590) (b := 6161) sub' (by decide)
  · exact good_sound (a := 109) (b := 26642) sub' (by decide)
  · exact good_sound (a := 109) (b := 26642) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 32758) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13) (b := 28658) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 77) (b := 26674) sub' (by decide)
  · exact good_sound (a := 397) (b := 26674) sub' (by decide)
  · exact good_sound (a := 269) (b := 26866) sub' (by decide)
  · exact good_sound (a := 1549) (b := 26866) sub' (by decide)
  · exact good_sound (a := 1037) (b := 27634) sub' (by decide)
  · exact good_sound (a := 2061) (b := 2034) sub' (by decide)
  · exact good_sound (a := 4105) (b := 28662) sub' (by decide)
  · exact good_sound (a := 8201) (b := 2034) sub' (by decide)
  · exact good_sound (a := 16393) (b := 2034) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 52 (extend g_s4 1 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 30708) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 42) (b := 30741) sub' (by decide)
  · exact good_sound (a := 202) (b := 30741) sub' (by decide)
  · exact good_sound (a := 138) (b := 30837) sub' (by decide)
  · exact good_sound (a := 778) (b := 30837) sub' (by decide)
  · exact good_sound (a := 522) (b := 31221) sub' (by decide)
  · exact good_sound (a := 1034) (b := 31221) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 52 _ sub' cert_7
  · exact good_sound (a := 24586) (b := 8181) sub' (by decide)
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 58 (extend g_s3 0 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 63 (extend g_s3 0 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact good_sound (a := 26634) (b := 2037) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 26634) (b := 6133) sub' (by decide)
  · exact sound deg 4 58 _ sub' cert_8
  · exact sound deg 5 63 _ sub' cert_9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 68 (extend g_s2 11 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2059) (b := 30708) sub' (by decide)
  · exact good_sound (a := 2058) (b := 30708) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2058) (b := 30708) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_4
  · exact good_sound (a := 2090) (b := 28692) sub' (by decide)
  · exact good_sound (a := 2250) (b := 28692) sub' (by decide)
  · exact good_sound (a := 2186) (b := 28788) sub' (by decide)
  · exact good_sound (a := 2826) (b := 28788) sub' (by decide)
  · exact good_sound (a := 2570) (b := 29172) sub' (by decide)
  · exact good_sound (a := 3082) (b := 29172) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact sound deg 6 68 _ sub' cert_10

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_2 deg sub'
  · exact good_sound (a := 6155) (b := 26612) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30246

theorem PEqualNP.Outside.L_lib_30246 : let N : List (List ℕ) := [[1, 3], [2, 11], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 2], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30246.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
