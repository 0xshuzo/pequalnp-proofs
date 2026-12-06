import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29795

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 9 ∧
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
  a.testBit 3 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [1, 61, 0, 0, 62, 18, 63, 64, 65, 0, 66, 67, 38, 68]), (13, [0, 0, 69, 70, 70, 70, 70, 71, 72, 2, 73, 74, 75, 0]), (6, [0, 3, 76, 77, 77, 78, 0, 79, 80, 12, 81, 82, 83, 0]), (8, [84, 0, 0, 85, 4, 86, 9, 84, 0, 84, 87, 88, 89, 90]), (4, [91, 5, 92, 93, 0, 0, 0, 94, 95, 91, 96, 97, 98, 99]), (5, [0, 100, 101, 102, 102, 0, 0, 103, 104, 6, 105, 106, 107, 108]), (11, [7, 109, 110, 0, 0, 111, 112, 113, 8, 110, 110, 0, 114, 115]), (1, [116, 0, 0, 117, 117, 118, 119, 120, 121, 0, 122, 123, 124, 125]), (1, [126, 0, 0, 117, 117, 118, 119, 120, 127, 0, 122, 123, 124, 125]), (4, [10, 128, 129, 130, 0, 0, 0, 131, 132, 133, 134, 135, 136, 137]), (1, [116, 0, 0, 116, 11, 116, 138, 116, 127, 0, 139, 123, 116, 140]), (11, [118, 141, 142, 0, 0, 143, 144, 145, 146, 142, 142, 0, 147, 148]), (1, [116, 0, 0, 116, 13, 116, 15, 116, 127, 0, 139, 123, 116, 149]), (11, [150, 14, 151, 0, 0, 152, 153, 154, 155, 151, 151, 0, 156, 157]), (8, [109, 0, 0, 109, 109, 109, 158, 159, 0, 160, 161, 88, 162, 163]), (4, [140, 16, 129, 130, 0, 0, 0, 164, 165, 166, 134, 135, 136, 167]), (8, [168, 0, 0, 85, 17, 169, 128, 168, 0, 168, 87, 88, 170, 171]), (11, [172, 112, 172, 0, 0, 152, 112, 172, 172, 172, 172, 0, 156, 173]), (5, [0, 174, 19, 175, 27, 0, 0, 176, 177, 178, 179, 180, 181, 182]), (13, [0, 0, 183, 184, 184, 20, 184, 185, 186, 22, 187, 188, 189, 0]), (4, [190, 191, 192, 193, 0, 0, 0, 194, 195, 196, 197, 198, 199, 21]), (6, [0, 200, 201, 202, 202, 203, 0, 204, 205, 203, 206, 207, 208, 0]), (4, [190, 191, 192, 193, 0, 0, 0, 194, 195, 23, 197, 198, 199, 26]), (1, [116, 0, 0, 116, 24, 116, 166, 116, 127, 0, 139, 123, 116, 209]), (8, [210, 0, 0, 85, 25, 210, 133, 210, 0, 210, 87, 88, 211, 212]), (11, [150, 109, 110, 0, 0, 111, 112, 113, 155, 110, 110, 0, 114, 115]), (6, [0, 200, 201, 202, 202, 203, 0, 204, 205, 203, 206, 207, 208, 0]), (12, [213, 214, 215, 216, 0, 0, 217, 218, 219, 28, 220, 221, 0, 222]), (11, [223, 224, 225, 0, 0, 29, 226, 227, 228, 225, 225, 0, 229, 230]), (3, [231, 232, 233, 0, 0, 30, 234, 235, 236, 34, 237, 238, 0, 239]), (13, [0, 0, 183, 240, 240, 31, 240, 185, 186, 33, 241, 188, 242, 0]), (4, [190, 191, 192, 243, 0, 0, 0, 194, 195, 244, 245, 198, 246, 32])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 200, 201, 247, 247, 203, 0, 204, 205, 203, 248, 207, 249, 0]), (1, [250, 0, 0, 152, 152, 250, 152, 251, 252, 0, 253, 254, 255, 152]), (13, [0, 0, 183, 240, 240, 35, 240, 185, 186, 37, 241, 188, 242, 0]), (4, [190, 191, 192, 243, 0, 0, 0, 194, 195, 196, 245, 198, 246, 36]), (6, [0, 200, 201, 247, 247, 203, 0, 204, 205, 203, 248, 207, 249, 0]), (1, [116, 0, 0, 152, 152, 116, 152, 251, 252, 0, 253, 123, 255, 152]), (5, [0, 256, 39, 175, 54, 0, 0, 257, 258, 181, 179, 180, 181, 259]), (12, [260, 261, 40, 216, 0, 0, 262, 263, 264, 265, 220, 221, 0, 266]), (8, [267, 0, 0, 85, 41, 267, 47, 267, 0, 267, 87, 88, 267, 50]), (3, [268, 269, 270, 0, 0, 271, 272, 273, 274, 42, 275, 276, 0, 277]), (11, [43, 278, 279, 0, 0, 114, 280, 281, 45, 279, 279, 0, 279, 282]), (13, [0, 0, 283, 284, 284, 284, 284, 285, 286, 44, 287, 288, 289, 0]), (1, [116, 0, 0, 290, 290, 290, 290, 291, 292, 0, 293, 123, 294, 290]), (13, [0, 0, 283, 295, 295, 295, 295, 285, 296, 46, 297, 288, 298, 0]), (1, [299, 0, 0, 299, 299, 299, 300, 299, 127, 0, 301, 123, 302, 303]), (3, [268, 269, 270, 0, 0, 271, 304, 273, 274, 48, 275, 276, 0, 305]), (4, [306, 170, 307, 308, 0, 0, 0, 309, 310, 133, 311, 312, 49, 313]), (11, [314, 315, 316, 0, 0, 246, 314, 314, 314, 316, 316, 0, 317, 314]), (3, [268, 269, 270, 0, 0, 271, 305, 273, 274, 51, 275, 276, 0, 318]), (4, [306, 170, 307, 308, 0, 0, 0, 309, 310, 212, 311, 312, 52, 53]), (11, [319, 315, 316, 0, 0, 246, 314, 319, 319, 316, 316, 0, 320, 319]), (6, [0, 321, 322, 323, 323, 324, 0, 325, 326, 324, 327, 328, 324, 0]), (3, [329, 330, 270, 0, 0, 271, 331, 332, 333, 55, 275, 276, 0, 334]), (12, [335, 336, 56, 216, 0, 0, 337, 338, 339, 340, 220, 221, 0, 341]), (11, [342, 343, 229, 0, 0, 57, 344, 345, 346, 229, 229, 0, 229, 347]), (13, [0, 0, 283, 348, 348, 58, 348, 285, 349, 60, 350, 288, 242, 0]), (4, [351, 352, 307, 353, 0, 0, 0, 354, 355, 196, 356, 312, 246, 59]), (6, [0, 357, 358, 359, 359, 360, 0, 361, 326, 360, 362, 363, 249, 0]), (1, [116, 0, 0, 156, 156, 116, 156, 364, 365, 0, 366, 123, 255, 156])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1213, 514), (5293, 8786), (1213, 8770), (1341, 642), (1213, 770), (6317, 9810), (5293, 10834), (1213, 8706), (9340, 899), (8312, 899), (9468, 771), (9596, 643), (9336, 899), (10360, 899), (12408, 899), (1148, 899), (88, 899), (120, 899), (1276, 771), (1404, 643), (1144, 899), (2168, 899), (4216, 899), (1150, 897), (4393, 11862), (1118, 929), (5545, 10838), (6569, 9814), (1118, 5025), (1150, 9089), (5230, 913), (1052, 899)]
private def lf_1 : List (Nat × Nat) := [(24, 899), (1180, 771), (280, 643), (1048, 899), (2072, 899), (4120, 899), (5230, 9105), (5166, 9169), (1084, 899), (56, 899), (1212, 771), (312, 643), (1080, 899), (2104, 899), (4152, 899), (13358, 977), (313, 3590), (313, 3588), (345, 3620), (313, 11846), (313, 3718), (345, 7716), (313, 11782), (4267, 11860), (26, 3973), (122, 3973), (90, 3973), (154, 3845), (282, 3717), (1050, 2949), (6315, 9812), (4122, 3973)]
private def lf_2 : List (Nat × Nat) := [(8218, 3973), (155, 3844), (4523, 11860), (1054, 9153), (1052, 9155), (24, 9155), (1182, 9025), (1308, 643), (4585, 3604), (1048, 9155), (2072, 9155), (4120, 9155), (9246, 961), (4202, 3989), (5291, 10836), (12394, 3989), (473, 3590), (155, 3588), (155, 11876), (155, 11844), (283, 3716), (155, 12100), (155, 15972), (155, 11780), (12459, 3668), (8314, 3973), (187, 3588), (8282, 4005), (187, 11844), (315, 3716), (187, 3844), (8282, 8101)]
private def lf_3 : List (Nat × Nat) := [(187, 11780), (505, 3590), (441, 3590), (8314, 897), (1465, 2566), (4537, 3590), (8633, 3590), (1180, 9027), (1308, 8899), (4331, 3604), (4331, 11796), (1054, 897), (1054, 9185), (1054, 13281), (1054, 9089), (8282, 3973), (219, 11780), (1245, 546), (4136, 12247), (1373, 674), (1245, 802), (1247, 544), (5160, 11223), (6184, 10199), (1247, 4640), (1245, 8738), (9308, 931), (8280, 931), (9436, 803), (9564, 675), (9304, 931), (10328, 931)]
private def lf_4 : List (Nat × Nat) := [(12376, 931), (1183, 8800), (1054, 8800), (1052, 9187), (24, 9187), (1182, 8800), (1310, 8800), (12392, 3604), (1048, 9187), (2072, 9187), (4120, 9187), (9373, 610), (1116, 931), (88, 931), (9375, 608), (1244, 803), (1372, 675), (1112, 931), (2136, 931), (4184, 931), (12459, 3604), (8282, 929), (8282, 5025), (12713, 3604), (5263, 560), (5134, 560), (5132, 9203), (4104, 12279), (5327, 560), (5262, 560), (5390, 560), (5128, 11255)]
private def lf_5 : List (Nat × Nat) := [(6152, 10231), (13455, 560), (56, 3975), (56, 3590), (56, 3588), (56, 12231), (56, 3974), (56, 3846), (56, 7684), (56, 12167), (1167, 560), (1038, 560), (1036, 9203), (1231, 560), (1166, 560), (1294, 560), (1032, 11255), (2056, 10231), (9359, 560), (8280, 4007), (9304, 2983), (12376, 4007), (24, 12263), (8296, 3604), (1048, 11239), (4120, 12263), (88, 4007), (1112, 2983), (4184, 4007), (171, 11860), (8410, 3877), (8538, 3749)]
private def lf_6 : List (Nat × Nat) := [(9306, 2981), (2219, 9812), (12378, 4005), (1245, 4642), (1373, 4770), (1245, 4898), (1245, 12834), (1084, 4995), (1213, 4610), (1213, 12866), (1341, 4738), (1213, 4866), (1215, 4608), (1213, 12802), (9310, 5025), (1165, 12914), (1038, 13297), (1036, 13299), (1197, 12882), (9294, 5041), (1166, 13169), (1292, 13043), (1032, 15351), (2056, 14327), (9230, 5105), (313, 7686), (313, 7684), (313, 15942), (313, 7814), (313, 15878), (9308, 5027), (8312, 8071)]
private def lf_7 : List (Nat × Nat) := [(9436, 4899), (8568, 7815), (9336, 7047), (10328, 5027), (12408, 3975), (8314, 8069), (8442, 7941), (8570, 7813), (9338, 7045), (12410, 3973), (8312, 7942), (8536, 4771), (9336, 6918), (12408, 3846), (187, 7940), (251, 7940), (1211, 6916), (4283, 3844), (8379, 7940), (329, 7732), (8649, 7732), (1181, 12898), (1052, 13283), (24, 13283), (1182, 13153), (1308, 13027), (1048, 13283), (2072, 13283), (9246, 5089), (4120, 12231), (4120, 3590), (4120, 3588)]
private def lf_8 : List (Nat × Nat) := [(505, 7684), (8457, 7732), (4120, 12167), (8633, 7684), (1118, 13217), (1116, 13219), (88, 13219), (8473, 4704), (1246, 13089), (1372, 4771), (1112, 13219), (2136, 13219), (1167, 4656), (1038, 4656), (1231, 4656), (1166, 4656), (1294, 4656), (9359, 4656), (56, 4995), (56, 4610), (56, 13251), (56, 4994), (56, 4866), (56, 4608), (56, 13187), (56, 8071), (56, 7686), (56, 16327), (56, 8070), (56, 7942), (56, 16263), (8280, 8103)]
private def lf_9 : List (Nat × Nat) := [(9564, 4771), (9304, 7079), (1183, 12896), (1054, 12896), (24, 16359), (1182, 12896), (1310, 12896), (1048, 15335), (9373, 4706), (1116, 5027), (88, 8103), (9375, 4704), (1244, 4899), (1112, 7079), (2136, 5027), (8410, 7973), (8538, 7845), (9306, 7077)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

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

private def g_s1 : Graph := extend g_0 9 0

private def g_s2 : Graph := extend g_s1 13 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 12 (extend g_s2 6 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 1148) (b := 899) sub' (by decide)
  · exact good_sound (a := 88) (b := 899) sub' (by decide)
  · exact good_sound (a := 88) (b := 899) sub' (by decide)
  · exact good_sound (a := 120) (b := 899) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1276) (b := 771) sub' (by decide)
  · exact good_sound (a := 1404) (b := 643) sub' (by decide)
  · exact sound deg 5 12 _ sub' cert_1
  · exact good_sound (a := 1144) (b := 899) sub' (by decide)
  · exact good_sound (a := 2168) (b := 899) sub' (by decide)
  · exact good_sound (a := 4216) (b := 899) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9340) (b := 899) sub' (by decide)
  · exact good_sound (a := 8312) (b := 899) sub' (by decide)
  · exact good_sound (a := 8312) (b := 899) sub' (by decide)
  · exact good_sound (a := 8312) (b := 899) sub' (by decide)
  · exact good_sound (a := 8312) (b := 899) sub' (by decide)
  · exact good_sound (a := 9468) (b := 771) sub' (by decide)
  · exact good_sound (a := 9596) (b := 643) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 9336) (b := 899) sub' (by decide)
  · exact good_sound (a := 10360) (b := 899) sub' (by decide)
  · exact good_sound (a := 12408) (b := 899) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 19 (extend g_s3 5 2) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 28 (extend g_s4 12 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5263) (b := 560) sub' (by decide)
  · exact good_sound (a := 5134) (b := 560) sub' (by decide)
  · exact good_sound (a := 5132) (b := 9203) sub' (by decide)
  · exact good_sound (a := 4104) (b := 12279) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5327) (b := 560) sub' (by decide)
  · exact good_sound (a := 5262) (b := 560) sub' (by decide)
  · exact good_sound (a := 5390) (b := 560) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_3
  · exact good_sound (a := 5128) (b := 11255) sub' (by decide)
  · exact good_sound (a := 6152) (b := 10231) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13455) (b := 560) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1245) (b := 546) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_2
  · exact good_sound (a := 4136) (b := 12247) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1373) (b := 674) sub' (by decide)
  · exact good_sound (a := 1245) (b := 802) sub' (by decide)
  · exact good_sound (a := 1247) (b := 544) sub' (by decide)
  · exact good_sound (a := 5160) (b := 11223) sub' (by decide)
  · exact good_sound (a := 6184) (b := 10199) sub' (by decide)
  · exact good_sound (a := 1247) (b := 4640) sub' (by decide)
  · exact good_sound (a := 1245) (b := 8738) sub' (by decide)

private def g_s5 : Graph := extend g_0 9 12

private def g_s6 : Graph := extend g_s5 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 40 (extend g_s6 12 2) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1084) (b := 4995) sub' (by decide)
  · exact good_sound (a := 1213) (b := 4610) sub' (by decide)
  · exact sound deg 6 40 _ sub' cert_4
  · exact good_sound (a := 4104) (b := 12279) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1213) (b := 12866) sub' (by decide)
  · exact good_sound (a := 1341) (b := 4738) sub' (by decide)
  · exact good_sound (a := 1213) (b := 4866) sub' (by decide)
  · exact good_sound (a := 1215) (b := 4608) sub' (by decide)
  · exact good_sound (a := 5128) (b := 11255) sub' (by decide)
  · exact good_sound (a := 6152) (b := 10231) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1213) (b := 12802) sub' (by decide)

private def g_s7 : Graph := extend g_s5 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 55 (extend g_s7 3 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1167) (b := 4656) sub' (by decide)
  · exact good_sound (a := 1038) (b := 4656) sub' (by decide)
  · exact good_sound (a := 1036) (b := 13299) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1197) (b := 12882) sub' (by decide)
  · exact good_sound (a := 1231) (b := 4656) sub' (by decide)
  · exact good_sound (a := 1166) (b := 4656) sub' (by decide)
  · exact good_sound (a := 1294) (b := 4656) sub' (by decide)
  · exact sound deg 6 55 _ sub' cert_5
  · exact good_sound (a := 1032) (b := 15351) sub' (by decide)
  · exact good_sound (a := 2056) (b := 14327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9359) (b := 4656) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1245) (b := 4642) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4136) (b := 12247) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1373) (b := 4770) sub' (by decide)
  · exact good_sound (a := 1245) (b := 4898) sub' (by decide)
  · exact good_sound (a := 1247) (b := 4640) sub' (by decide)
  · exact good_sound (a := 5160) (b := 11223) sub' (by decide)
  · exact good_sound (a := 6184) (b := 10199) sub' (by decide)
  · exact good_sound (a := 1247) (b := 4640) sub' (by decide)
  · exact good_sound (a := 1245) (b := 12834) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 1213) (b := 514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5293) (b := 8786) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1213) (b := 8770) sub' (by decide)
  · exact good_sound (a := 1341) (b := 642) sub' (by decide)
  · exact good_sound (a := 1213) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6317) (b := 9810) sub' (by decide)
  · exact good_sound (a := 5293) (b := 10834) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1213) (b := 8706) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29795

theorem PEqualNP.Outside.L_lib_29795 : let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29795.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
