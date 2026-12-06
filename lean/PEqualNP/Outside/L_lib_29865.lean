import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29865

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 4], [2, 10], [0, 12], [0, 8], [1, 5], [2, 6], [1, 7], [2, 9], [2, 11], [1, 2], [2, 3], [0, 2], [0, 13], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 8 ∧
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
  a.testBit 3 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 0, 71, 1, 72, 73, 74, 75, 71, 76, 12, 71, 71, 0]), (9, [77, 0, 0, 77, 77, 77, 77, 77, 2, 0, 78, 79, 6, 9]), (3, [0, 80, 81, 0, 3, 4, 82, 83, 0, 84, 85, 5, 86, 87]), (0, [0, 0, 88, 89, 0, 90, 91, 92, 88, 93, 94, 95, 88, 88]), (4, [96, 0, 97, 96, 0, 0, 98, 99, 100, 101, 102, 103, 97, 97]), (11, [0, 104, 0, 105, 106, 107, 108, 109, 110, 111, 112, 0, 113, 114]), (2, [0, 115, 0, 7, 116, 117, 118, 119, 120, 121, 122, 120, 0, 123]), (3, [0, 124, 125, 0, 126, 127, 82, 83, 0, 84, 85, 8, 86, 87]), (11, [0, 104, 0, 105, 128, 129, 130, 131, 110, 132, 112, 0, 113, 114]), (12, [0, 133, 134, 10, 135, 136, 137, 138, 134, 139, 140, 134, 0, 0]), (3, [0, 80, 141, 0, 142, 143, 82, 144, 0, 145, 85, 11, 146, 87]), (11, [0, 104, 0, 105, 147, 148, 130, 149, 110, 150, 112, 0, 151, 114]), (1, [152, 0, 0, 152, 153, 154, 155, 156, 13, 157, 0, 158, 21, 49]), (3, [0, 80, 159, 0, 160, 161, 82, 162, 0, 84, 85, 14, 163, 164]), (8, [165, 166, 0, 15, 167, 168, 169, 170, 0, 171, 18, 0, 172, 173]), (11, [0, 174, 0, 105, 16, 17, 175, 176, 110, 177, 112, 0, 178, 179]), (0, [0, 0, 180, 181, 0, 182, 183, 184, 185, 186, 187, 95, 188, 189]), (9, [77, 0, 0, 77, 106, 107, 107, 107, 107, 0, 78, 107, 190, 191]), (11, [0, 174, 0, 105, 19, 20, 175, 176, 110, 177, 112, 0, 178, 179]), (0, [0, 0, 180, 181, 0, 182, 183, 184, 185, 186, 187, 95, 188, 189]), (9, [77, 0, 0, 77, 106, 107, 107, 107, 107, 0, 78, 107, 190, 191]), (2, [0, 22, 0, 40, 116, 117, 118, 119, 120, 121, 192, 120, 0, 193]), (9, [77, 0, 0, 77, 77, 77, 77, 77, 23, 0, 78, 79, 115, 194]), (7, [195, 24, 0, 195, 195, 195, 195, 0, 32, 0, 196, 197, 198, 199]), (11, [0, 178, 0, 25, 106, 107, 108, 109, 110, 111, 28, 0, 178, 178]), (3, [0, 200, 200, 0, 26, 27, 82, 201, 0, 84, 85, 105, 202, 164]), (0, [0, 0, 88, 89, 0, 203, 204, 205, 206, 207, 94, 95, 208, 209]), (4, [96, 0, 97, 96, 0, 0, 210, 211, 212, 213, 102, 103, 214, 215]), (10, [29, 216, 0, 0, 217, 218, 219, 220, 221, 222, 0, 221, 223, 224]), (3, [0, 225, 225, 0, 30, 31, 82, 201, 0, 84, 85, 112, 226, 164]), (0, [0, 0, 88, 89, 0, 227, 228, 229, 230, 231, 94, 95, 208, 209]), (4, [96, 0, 97, 96, 0, 0, 232, 233, 234, 235, 102, 103, 214, 215])]
private def br_1 : List (Nat × List Nat) := [(11, [0, 178, 0, 33, 106, 107, 108, 109, 110, 111, 36, 0, 178, 178]), (3, [0, 200, 200, 0, 34, 35, 82, 83, 0, 236, 85, 105, 202, 164]), (0, [0, 0, 88, 89, 0, 203, 204, 205, 206, 207, 94, 95, 208, 209]), (4, [96, 0, 97, 96, 0, 0, 210, 211, 212, 213, 102, 103, 214, 215]), (10, [37, 216, 0, 0, 217, 218, 219, 220, 221, 222, 0, 221, 223, 224]), (3, [0, 225, 225, 0, 38, 39, 82, 83, 0, 237, 85, 112, 226, 164]), (0, [0, 0, 88, 89, 0, 227, 228, 229, 230, 231, 94, 95, 208, 209]), (4, [96, 0, 97, 96, 0, 0, 232, 233, 234, 235, 102, 103, 214, 215]), (3, [0, 80, 238, 0, 239, 240, 82, 241, 0, 242, 85, 41, 202, 164]), (8, [243, 172, 0, 42, 243, 243, 244, 245, 0, 246, 45, 0, 172, 172]), (11, [0, 178, 0, 105, 43, 44, 247, 248, 110, 249, 112, 0, 178, 178]), (0, [0, 0, 250, 181, 0, 251, 252, 253, 185, 254, 187, 95, 185, 185]), (9, [77, 0, 0, 77, 106, 107, 107, 107, 107, 0, 78, 107, 190, 191]), (10, [255, 256, 0, 0, 255, 255, 257, 258, 259, 260, 0, 46, 261, 262]), (11, [0, 216, 0, 105, 47, 48, 263, 264, 221, 265, 221, 0, 223, 224]), (0, [0, 0, 266, 181, 0, 267, 268, 269, 185, 270, 187, 95, 271, 272]), (9, [77, 0, 0, 77, 217, 218, 218, 218, 218, 0, 218, 218, 273, 274]), (12, [0, 50, 134, 62, 135, 136, 137, 138, 134, 139, 275, 134, 0, 0]), (9, [77, 0, 0, 77, 77, 77, 77, 77, 51, 0, 78, 79, 59, 133]), (11, [0, 179, 0, 52, 106, 107, 108, 109, 110, 111, 55, 0, 178, 179]), (3, [0, 80, 276, 0, 53, 54, 82, 83, 0, 84, 85, 105, 276, 277]), (0, [0, 0, 88, 89, 0, 90, 91, 92, 88, 93, 94, 95, 88, 278]), (4, [96, 0, 97, 96, 0, 0, 279, 280, 281, 282, 102, 103, 97, 283]), (10, [56, 284, 0, 0, 217, 218, 219, 220, 221, 222, 0, 221, 223, 224]), (3, [0, 80, 285, 0, 57, 58, 82, 83, 0, 84, 85, 112, 285, 286]), (0, [0, 0, 88, 89, 0, 90, 91, 92, 88, 93, 94, 95, 88, 278]), (4, [96, 0, 97, 96, 0, 0, 287, 288, 289, 290, 102, 103, 97, 283]), (2, [0, 123, 0, 60, 116, 117, 118, 119, 120, 121, 291, 120, 0, 123]), (3, [0, 124, 238, 0, 292, 293, 82, 294, 0, 295, 85, 61, 296, 277]), (11, [0, 179, 0, 105, 297, 190, 247, 248, 110, 249, 112, 0, 178, 179]), (3, [0, 80, 298, 0, 299, 300, 82, 301, 0, 84, 85, 63, 146, 277]), (8, [302, 173, 0, 64, 302, 302, 303, 304, 0, 305, 67, 0, 172, 173])]
private def br_2 : List (Nat × List Nat) := [(11, [0, 179, 0, 105, 65, 66, 306, 307, 110, 308, 112, 0, 178, 179]), (0, [0, 0, 309, 181, 0, 310, 311, 312, 185, 313, 187, 95, 314, 185]), (9, [77, 0, 0, 77, 106, 107, 107, 107, 107, 0, 78, 107, 315, 191]), (10, [316, 317, 0, 0, 316, 316, 318, 319, 259, 320, 0, 68, 261, 262]), (11, [0, 284, 0, 105, 69, 70, 321, 322, 221, 323, 221, 0, 223, 224]), (0, [0, 0, 324, 181, 0, 325, 326, 327, 185, 328, 187, 95, 329, 272]), (9, [77, 0, 0, 77, 217, 218, 218, 218, 218, 0, 218, 218, 273, 274])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(1035, 14596), (1035, 15348), (1035, 15332), (1035, 15300), (1035, 15236), (1035, 15108), (761, 15622), (1785, 14598), (2809, 13574), (1034, 15349), (12300, 3057), (1098, 14645), (1674, 14645), (1546, 14837), (1032, 15351), (12296, 4087), (8200, 8183), (1050, 14597), (9, 15622), (1050, 15333), (1050, 15301), (1050, 15237), (1050, 15109), (1033, 14598), (2057, 13574), (25, 15622), (1130, 14613), (12332, 3025), (12332, 2961), (12332, 2321), (12332, 2833), (1049, 14598)]
private def lf_1 : List (Nat × Nat) := [(2073, 13574), (3082, 13301), (2056, 14327), (15, 3056), (15, 3040), (15, 3008), (15, 2944), (15, 2304), (15, 2816), (3080, 13303), (14344, 2039), (10248, 6135), (4857, 3334), (1035, 3060), (1035, 3044), (1035, 3012), (1035, 2948), (1035, 2308), (1035, 2820), (4857, 3332), (4857, 11526), (14, 15345), (12, 15345), (13048, 3335), (13032, 3351), (15096, 1287), (15080, 1303), (3146, 12597), (3722, 12597), (3594, 12789), (8953, 7430), (1035, 6404)]
private def lf_2 : List (Nat × Nat) := [(1035, 7156), (1035, 7140), (1035, 7108), (1035, 7044), (1035, 6916), (8953, 7428), (4108, 11249), (8952, 7431), (8936, 7447), (8840, 7543), (8712, 7671), (4104, 12279), (11000, 5383), (10984, 5399), (10888, 5495), (10760, 5623), (6152, 10231), (11, 15620), (27, 15620), (107, 15620), (75, 15620), (651, 15620), (523, 15620), (2059, 13572), (13324, 3059), (13372, 2307), (13356, 2323), (13452, 2419), (13320, 3063), (9224, 7159), (15372, 1011), (61, 258)]
private def lf_3 : List (Nat × Nat) := [(15372, 1010), (15372, 994), (61, 962), (61, 898), (61, 770), (61, 12546), (61, 8450), (61, 2306), (61, 3010), (61, 2946), (61, 2818), (61, 14594), (61, 10498), (13, 3058), (9, 16374), (45, 2322), (205, 2322), (141, 2418), (3098, 12549), (525, 2418), (1033, 15350), (4105, 3058), (8201, 3058), (16104, 279), (12008, 4375), (4107, 3332), (4107, 11524), (8953, 3334), (249, 15622), (1273, 14598), (2297, 13574), (4345, 3334)]
private def lf_4 : List (Nat × Nat) := [(8441, 3334), (14, 3057), (1162, 14645), (12298, 3061), (30, 3041), (30, 3009), (30, 2945), (30, 2305), (30, 2817), (4105, 3334), (8201, 3334), (46, 3025), (46, 2961), (46, 2321), (46, 2833), (4121, 3334), (8217, 3334), (61, 15618), (15, 4080), (15, 4064), (15, 4032), (15, 3968), (15, 3328), (15, 3840), (15, 15616), (15, 11520), (14, 4081), (12298, 4085), (30, 4065), (30, 4033), (30, 3969), (30, 3329)]
private def lf_5 : List (Nat × Nat) := [(30, 3841), (46, 4049), (46, 3985), (46, 3345), (46, 3857), (526, 2545), (526, 3569), (12, 15347), (60, 14595), (44, 14611), (140, 14707), (524, 14707), (2060, 13299), (61, 13250), (61, 13186), (61, 13058), (61, 15298), (61, 15234), (61, 15106), (13, 15346), (45, 14610), (205, 14610), (141, 14706), (525, 14706), (2060, 14323), (61, 13570), (61, 14274), (61, 14210), (15, 1280), (61, 14082), (15, 13568), (15, 9472)]
private def lf_6 : List (Nat × Nat) := [(61, 16322), (61, 16258), (61, 16130), (13, 16370), (45, 15634), (205, 15634), (141, 15730), (525, 15730), (4105, 4082), (8201, 4082), (15, 16352), (15, 12256), (8203, 7428), (4110, 3057), (8202, 7157), (8201, 7430), (4142, 3025), (4142, 2961), (4142, 2321), (4142, 2833), (8217, 7430), (61, 11522), (4110, 4081), (8202, 8181), (4142, 4049), (4142, 3985), (4142, 3345), (4142, 3857), (8203, 3332), (60, 10499), (44, 10515), (140, 10611)]
private def lf_7 : List (Nat × Nat) := [(524, 10611), (5130, 3061), (16120, 263), (4108, 11251), (4156, 10499), (4140, 10515), (4236, 10611), (6156, 9203), (61, 9154), (61, 9090), (61, 8962), (61, 11202), (61, 11138), (61, 11010), (13, 11250), (45, 10514), (205, 10514), (141, 10610), (525, 10610), (4105, 11250), (6888, 9495), (6156, 10227), (61, 9474), (61, 10178), (61, 10114), (61, 9986), (61, 12226), (61, 12162), (61, 12034), (13, 12274), (45, 11538), (205, 11538)]
private def lf_8 : List (Nat × Nat) := [(141, 11634), (525, 11634), (4105, 12274)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 71 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 71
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
private theorem cert_0 : check 5 1 (extend g_0 13 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 13 (extend g_s1 1 8) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 1 12

private def g_s3 : Graph := extend g_s2 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 23 (extend g_s3 9 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 761) (b := 15622) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 761) (b := 15622) sub' (by decide)
  · exact good_sound (a := 761) (b := 15622) sub' (by decide)
  · exact good_sound (a := 761) (b := 15622) sub' (by decide)
  · exact good_sound (a := 761) (b := 15622) sub' (by decide)
  · exact good_sound (a := 761) (b := 15622) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 1785) (b := 14598) sub' (by decide)
  · exact good_sound (a := 2809) (b := 13574) sub' (by decide)
  · exact good_sound (a := 4857) (b := 3334) sub' (by decide)
  · exact good_sound (a := 8953) (b := 3334) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 40 (extend g_s2 2 3) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact sound deg 6 40 _ sub' cert_3
  · exact good_sound (a := 1035) (b := 3060) sub' (by decide)
  · exact good_sound (a := 1035) (b := 3044) sub' (by decide)
  · exact good_sound (a := 1035) (b := 3012) sub' (by decide)
  · exact good_sound (a := 1035) (b := 2948) sub' (by decide)
  · exact good_sound (a := 1035) (b := 2308) sub' (by decide)
  · exact good_sound (a := 1035) (b := 2820) sub' (by decide)
  · exact good_sound (a := 4107) (b := 3332) sub' (by decide)
  · exact good_sound (a := 1035) (b := 2308) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4107) (b := 11524) sub' (by decide)

private def g_s4 : Graph := extend g_s1 1 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 50 (extend g_s4 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 62 (extend g_s4 12 3) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 50 _ sub' cert_4
  · exact good_sound (a := 1035) (b := 6404) sub' (by decide)
  · exact sound deg 6 62 _ sub' cert_5
  · exact good_sound (a := 1035) (b := 7156) sub' (by decide)
  · exact good_sound (a := 1035) (b := 7140) sub' (by decide)
  · exact good_sound (a := 1035) (b := 7108) sub' (by decide)
  · exact good_sound (a := 1035) (b := 7044) sub' (by decide)
  · exact good_sound (a := 1035) (b := 6404) sub' (by decide)
  · exact good_sound (a := 1035) (b := 6916) sub' (by decide)
  · exact good_sound (a := 8203) (b := 7428) sub' (by decide)
  · exact good_sound (a := 1035) (b := 6404) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 15620) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 11) (b := 15620) sub' (by decide)
  · exact good_sound (a := 27) (b := 15620) sub' (by decide)
  · exact good_sound (a := 107) (b := 15620) sub' (by decide)
  · exact good_sound (a := 75) (b := 15620) sub' (by decide)
  · exact good_sound (a := 651) (b := 15620) sub' (by decide)
  · exact sound deg 5 13 _ sub' cert_1
  · exact good_sound (a := 523) (b := 15620) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2059) (b := 13572) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_4 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1035) (b := 14596) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 1035) (b := 15348) sub' (by decide)
  · exact good_sound (a := 1035) (b := 15332) sub' (by decide)
  · exact good_sound (a := 1035) (b := 15300) sub' (by decide)
  · exact good_sound (a := 1035) (b := 15236) sub' (by decide)
  · exact good_sound (a := 1035) (b := 14596) sub' (by decide)
  · exact good_sound (a := 1035) (b := 15108) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1035) (b := 14596) sub' (by decide)
  · exact good_sound (a := 1035) (b := 14596) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29865

theorem PEqualNP.Outside.L_lib_29865 : let N : List (List ℕ) := [[1, 4], [2, 10], [0, 12], [0, 8], [1, 5], [2, 6], [1, 7], [2, 9], [2, 11], [1, 2], [2, 3], [0, 2], [0, 13], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29865.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
