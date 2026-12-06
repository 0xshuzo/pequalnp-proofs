import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29748

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [12, 13], [5, 6], [0, 6], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 46, 1, 46, 15, 0, 0, 47, 48, 49, 46, 37, 46, 50, 51, 52]), (9, [53, 0, 0, 2, 54, 10, 53, 53, 53, 0, 13, 55, 56, 57, 58, 53]), (14, [59, 60, 3, 59, 0, 0, 59, 59, 59, 59, 61, 9, 59, 59, 0, 59]), (15, [0, 0, 62, 4, 63, 64, 65, 66, 67, 68, 6, 69, 70, 71, 72, 0]), (4, [73, 74, 74, 5, 0, 0, 0, 75, 76, 77, 78, 74, 79, 80, 81, 82]), (11, [83, 84, 84, 0, 0, 85, 86, 87, 88, 89, 90, 0, 91, 92, 93, 94]), (1, [95, 0, 0, 96, 97, 98, 7, 99, 100, 101, 0, 102, 103, 104, 105, 106]), (4, [107, 108, 108, 8, 0, 0, 0, 109, 110, 111, 78, 108, 112, 113, 114, 82]), (11, [115, 116, 116, 0, 0, 117, 86, 118, 119, 120, 90, 0, 121, 122, 123, 94]), (2, [124, 125, 0, 0, 126, 127, 124, 128, 129, 124, 130, 0, 131, 132, 133, 134]), (4, [11, 135, 135, 135, 0, 0, 0, 136, 137, 12, 138, 139, 135, 140, 141, 142]), (15, [0, 0, 62, 73, 63, 143, 65, 144, 145, 146, 107, 69, 70, 71, 72, 0]), (15, [0, 0, 68, 77, 63, 147, 65, 66, 67, 68, 111, 69, 70, 71, 72, 0]), (10, [148, 149, 0, 0, 150, 14, 148, 148, 148, 148, 0, 151, 152, 153, 154, 148]), (14, [61, 155, 155, 155, 0, 0, 61, 156, 157, 61, 61, 158, 155, 159, 0, 160]), (15, [0, 0, 62, 16, 161, 17, 162, 66, 67, 68, 19, 163, 164, 165, 166, 0]), (11, [83, 167, 167, 0, 0, 168, 169, 170, 171, 89, 172, 0, 173, 174, 175, 169]), (4, [143, 176, 176, 176, 0, 0, 0, 177, 178, 147, 179, 180, 176, 181, 182, 18]), (11, [183, 184, 184, 0, 0, 185, 169, 186, 187, 188, 189, 0, 190, 191, 192, 169]), (11, [115, 193, 193, 0, 0, 194, 169, 195, 196, 120, 20, 0, 197, 198, 199, 169]), (1, [95, 0, 0, 200, 201, 201, 21, 99, 100, 101, 0, 36, 202, 203, 204, 205]), (2, [206, 207, 0, 0, 22, 208, 209, 210, 211, 212, 33, 0, 213, 214, 215, 209]), (6, [0, 23, 216, 217, 218, 219, 0, 220, 221, 222, 27, 223, 224, 225, 226, 0]), (9, [227, 0, 0, 90, 228, 228, 227, 227, 227, 0, 24, 26, 229, 230, 231, 227]), (10, [232, 149, 0, 0, 233, 25, 232, 232, 232, 232, 0, 234, 235, 236, 237, 232]), (14, [238, 239, 239, 239, 0, 0, 240, 241, 242, 243, 240, 244, 239, 245, 0, 246]), (14, [247, 248, 248, 248, 0, 0, 247, 249, 250, 247, 251, 247, 248, 252, 0, 253]), (4, [254, 255, 255, 28, 0, 0, 0, 256, 257, 258, 30, 259, 260, 261, 262, 263]), (10, [29, 149, 0, 0, 233, 264, 265, 266, 267, 268, 0, 269, 270, 271, 272, 265]), (9, [273, 0, 0, 90, 90, 274, 273, 273, 273, 0, 273, 275, 276, 277, 278, 273]), (9, [227, 0, 0, 279, 228, 138, 227, 227, 227, 0, 31, 280, 281, 282, 283, 227]), (10, [232, 149, 0, 0, 233, 32, 232, 232, 232, 232, 0, 234, 235, 236, 237, 232])]
private def br_1 : List (Nat × List Nat) := [(14, [238, 239, 239, 239, 0, 0, 240, 241, 242, 243, 240, 244, 239, 245, 0, 246]), (9, [284, 0, 0, 285, 286, 286, 284, 284, 284, 0, 34, 130, 287, 288, 289, 284]), (10, [232, 149, 0, 0, 233, 35, 232, 232, 232, 232, 0, 234, 235, 236, 237, 232]), (14, [238, 239, 239, 239, 0, 0, 61, 241, 242, 243, 61, 244, 239, 245, 0, 246]), (2, [206, 207, 0, 0, 290, 208, 209, 210, 211, 212, 291, 0, 213, 214, 215, 209]), (2, [292, 38, 0, 0, 293, 39, 292, 292, 292, 292, 41, 0, 294, 295, 296, 292]), (9, [297, 0, 0, 125, 125, 125, 297, 297, 297, 0, 298, 125, 125, 125, 125, 297]), (15, [0, 0, 62, 299, 300, 40, 301, 66, 67, 68, 208, 163, 302, 303, 304, 0]), (4, [143, 176, 176, 176, 0, 0, 0, 177, 178, 147, 179, 180, 176, 181, 182, 305]), (9, [284, 0, 0, 130, 130, 130, 284, 284, 284, 0, 42, 130, 130, 130, 130, 284]), (15, [0, 0, 62, 306, 306, 306, 307, 66, 67, 68, 43, 306, 306, 306, 306, 0]), (1, [95, 0, 0, 291, 308, 98, 44, 99, 100, 101, 0, 309, 310, 311, 312, 205]), (10, [313, 149, 0, 0, 314, 45, 313, 313, 313, 313, 0, 315, 316, 317, 318, 313]), (14, [319, 320, 320, 320, 0, 0, 61, 321, 322, 323, 61, 158, 320, 324, 0, 325])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(5162, 35797), (5290, 35669), (5418, 35541), (5674, 35285), (13354, 35797), (21546, 35797), (37930, 3029), (4142, 33729), (4142, 33745), (4142, 35793), (8238, 54225), (4142, 58321), (4142, 50129), (2102, 62409), (21514, 35829), (2102, 63433), (5291, 34900), (4142, 32848), (20494, 32864), (4142, 32832), (5419, 35540), (5291, 35668), (5291, 35412), (4142, 34896), (8238, 53328), (4142, 57424), (4142, 49232), (2199, 61544), (2070, 62441), (2198, 62313), (2326, 62185), (2582, 61544)]
private def lf_1 : List (Nat × Nat) := [(3094, 62441), (6166, 58345), (10262, 54249), (18454, 46057), (34838, 29673), (2183, 61560), (2054, 62457), (2086, 62425), (5146, 35781), (2182, 62329), (2310, 62201), (2566, 61560), (3078, 62457), (6182, 58329), (10278, 54233), (18438, 46073), (34822, 29689), (131, 64636), (4267, 35924), (179, 64588), (163, 64604), (130, 65405), (258, 65277), (514, 65021), (2227, 62540), (4275, 60492), (8371, 56396), (16547, 48220), (32770, 31741), (2199, 62568), (2070, 63465), (2198, 63337)]
private def lf_2 : List (Nat × Nat) := [(2326, 63209), (2582, 62568), (6166, 59369), (10262, 55273), (18454, 47081), (2183, 62584), (2054, 63481), (2086, 63449), (2182, 63353), (2310, 63225), (2566, 62584), (6182, 59353), (10278, 55257), (18438, 47097), (31754, 33733), (6, 64505), (54, 64457), (38, 64473), (134, 64377), (262, 64249), (1030, 64505), (4134, 60377), (8230, 56281), (16422, 46041), (32774, 31737), (4126, 33761), (4254, 33633), (4382, 33505), (5150, 33761), (6174, 33761), (12318, 33761), (20510, 33761)]
private def lf_3 : List (Nat × Nat) := [(36894, 993), (4255, 32864), (4383, 33504), (4255, 33632), (4255, 33376), (4638, 32864), (4142, 34753), (1026, 64509), (4142, 34769), (4142, 36817), (8238, 55249), (4142, 59345), (4142, 51153), (20494, 34785), (28814, 34657), (28942, 34529), (30734, 34785), (28686, 34785), (61454, 2017), (4271, 32848), (4158, 32832), (4271, 34896), (8367, 53328), (4271, 57424), (4271, 49232), (2054, 61560), (2215, 61528), (5178, 35781), (2182, 61560), (2310, 61560), (3078, 61560), (6311, 57432)]
private def lf_4 : List (Nat × Nat) := [(10407, 53336), (18599, 45144), (4126, 32864), (4254, 32864), (4382, 32864), (5150, 32864), (6174, 32864), (12318, 32864), (20510, 32864), (2183, 32880), (2054, 32880), (37914, 3045), (2182, 32880), (2310, 32880), (2566, 32880), (3078, 32880), (42010, 23525), (37914, 27621), (37914, 19429), (2054, 62584), (2215, 62552), (2182, 62584), (2310, 62584), (6311, 58456), (10407, 54360), (18599, 46168), (4154, 36805), (50, 36805), (4146, 36805), (8242, 36805), (16434, 36805), (32770, 32765)]
private def lf_5 : List (Nat × Nat) := [(135, 62584), (6, 62584), (167, 62552), (5178, 33733), (134, 62584), (262, 62584), (518, 62584), (4263, 58456), (8359, 54360), (16551, 46168), (5291, 2132), (3078, 28792), (4271, 80), (3078, 112), (5419, 2772), (5291, 2900), (5291, 2644), (4271, 2128), (8367, 20560), (4271, 24656), (4271, 16464), (4158, 33729), (3078, 33777), (3078, 62449), (3078, 58353), (3078, 50161), (4158, 34753), (4271, 33872), (4158, 36801), (8367, 54352), (4271, 58448), (4271, 50256)]
private def lf_6 : List (Nat × Nat) := [(28815, 33904), (20494, 34801), (54, 63433), (28814, 34673), (28942, 34545), (29198, 33904), (30734, 34801), (28686, 34801), (61454, 2033), (54, 65481), (20494, 35825), (28814, 35697), (28942, 35569), (29710, 35825), (28686, 35825), (61454, 3057), (151, 62568), (22, 62568), (150, 62568), (278, 62568), (534, 62568), (2070, 62568), (4118, 58472), (8214, 54376), (16406, 46184), (32790, 29800), (4126, 33888), (4126, 33856), (1154, 64381), (1282, 64253), (1538, 63997), (4126, 35904)]
private def lf_7 : List (Nat × Nat) := [(8222, 54368), (4126, 58464), (4126, 50272), (4126, 34753), (4126, 34785), (4126, 36801), (8222, 55265), (4126, 59361), (4126, 51169), (1046, 62441), (1046, 64489), (9246, 54241), (5150, 58337), (5150, 50145), (1030, 33729), (1030, 62457), (1030, 33777), (1030, 62449), (1030, 58353), (1030, 50161), (6315, 33876), (6202, 34757), (7226, 33733), (7210, 33749), (11306, 54229), (7210, 58325), (7210, 50133), (6, 33729), (6, 65529), (167, 61528), (6190, 32848), (6206, 32832)]
private def lf_8 : List (Nat × Nat) := [(10286, 53328), (6190, 57424), (6190, 49232), (37914, 997), (1030, 63608), (1030, 32832), (2098, 34757), (6186, 34757), (6194, 34757), (10290, 34757), (18482, 34757), (6206, 34753), (6190, 34769), (4271, 35920), (10286, 55249), (6190, 59345), (6190, 51153), (28815, 35952), (20494, 36849), (28814, 36721), (28942, 36593), (29198, 35952), (28686, 36849), (61454, 4081)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 46 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 46
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 10 (extend g_s1 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 13 (extend g_s1 9 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4142) (b := 33729) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 4142) (b := 33745) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_1
  · exact good_sound (a := 4142) (b := 33729) sub' (by decide)
  · exact good_sound (a := 4142) (b := 33729) sub' (by decide)
  · exact good_sound (a := 4142) (b := 33729) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 13 _ sub' cert_2
  · exact good_sound (a := 4142) (b := 35793) sub' (by decide)
  · exact good_sound (a := 8238) (b := 54225) sub' (by decide)
  · exact good_sound (a := 4142) (b := 58321) sub' (by decide)
  · exact good_sound (a := 4142) (b := 50129) sub' (by decide)
  · exact good_sound (a := 4142) (b := 33729) sub' (by decide)

private def g_s2 : Graph := extend g_0 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_s2 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 17 (extend g_s2 15 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 15 10

private def g_s4 : Graph := extend g_s3 11 10

private def g_s5 : Graph := extend g_s4 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 22 (extend g_s5 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 33 (extend g_s5 2 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 62584) sub' (by decide)
  · exact good_sound (a := 6) (b := 62584) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 22 _ sub' cert_5
  · exact good_sound (a := 167) (b := 62552) sub' (by decide)
  · exact good_sound (a := 5178) (b := 33733) sub' (by decide)
  · exact good_sound (a := 134) (b := 62584) sub' (by decide)
  · exact good_sound (a := 262) (b := 62584) sub' (by decide)
  · exact good_sound (a := 518) (b := 62584) sub' (by decide)
  · exact sound deg 4 33 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 4263) (b := 58456) sub' (by decide)
  · exact good_sound (a := 8359) (b := 54360) sub' (by decide)
  · exact good_sound (a := 16551) (b := 46168) sub' (by decide)
  · exact good_sound (a := 5178) (b := 33733) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 36 (extend g_s4 1 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 64636) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4154) (b := 36805) sub' (by decide)
  · exact good_sound (a := 50) (b := 36805) sub' (by decide)
  · exact good_sound (a := 50) (b := 36805) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 130) (b := 65405) sub' (by decide)
  · exact good_sound (a := 258) (b := 65277) sub' (by decide)
  · exact good_sound (a := 514) (b := 65021) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 36 _ sub' cert_7
  · exact good_sound (a := 4146) (b := 36805) sub' (by decide)
  · exact good_sound (a := 8242) (b := 36805) sub' (by decide)
  · exact good_sound (a := 16434) (b := 36805) sub' (by decide)
  · exact good_sound (a := 32770) (b := 32765) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2183) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2054) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2054) (b := 62584) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2215) (b := 62552) sub' (by decide)
  · exact good_sound (a := 5178) (b := 35781) sub' (by decide)
  · exact good_sound (a := 2182) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2310) (b := 62584) sub' (by decide)
  · exact good_sound (a := 2566) (b := 62584) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 6311) (b := 58456) sub' (by decide)
  · exact good_sound (a := 10407) (b := 54360) sub' (by decide)
  · exact good_sound (a := 18599) (b := 46168) sub' (by decide)
  · exact good_sound (a := 5178) (b := 35781) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5291) (b := 34900) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_3
  · exact good_sound (a := 4271) (b := 32848) sub' (by decide)
  · exact sound deg 3 17 _ sub' cert_4
  · exact good_sound (a := 4158) (b := 32832) sub' (by decide)
  · exact good_sound (a := 5419) (b := 35540) sub' (by decide)
  · exact good_sound (a := 5291) (b := 35668) sub' (by decide)
  · exact good_sound (a := 5291) (b := 35412) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 4271) (b := 34896) sub' (by decide)
  · exact good_sound (a := 8367) (b := 53328) sub' (by decide)
  · exact good_sound (a := 4271) (b := 57424) sub' (by decide)
  · exact good_sound (a := 4271) (b := 49232) sub' (by decide)
  · exact absurd rfl hne

private def g_s6 : Graph := extend g_0 5 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 38 (extend g_s6 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 39 (extend g_s6 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 41 (extend g_s6 2 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7226) (b := 33733) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7210) (b := 33749) sub' (by decide)
  · exact sound deg 3 39 _ sub' cert_9
  · exact good_sound (a := 7226) (b := 33733) sub' (by decide)
  · exact good_sound (a := 7226) (b := 33733) sub' (by decide)
  · exact good_sound (a := 7226) (b := 33733) sub' (by decide)
  · exact good_sound (a := 7226) (b := 33733) sub' (by decide)
  · exact sound deg 6 41 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact good_sound (a := 11306) (b := 54229) sub' (by decide)
  · exact good_sound (a := 7210) (b := 58325) sub' (by decide)
  · exact good_sound (a := 7210) (b := 50133) sub' (by decide)
  · exact good_sound (a := 7226) (b := 33733) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5162) (b := 35797) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 5162) (b := 35797) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5290) (b := 35669) sub' (by decide)
  · exact good_sound (a := 5418) (b := 35541) sub' (by decide)
  · exact good_sound (a := 5674) (b := 35285) sub' (by decide)
  · exact good_sound (a := 5162) (b := 35797) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 5162) (b := 35797) sub' (by decide)
  · exact good_sound (a := 13354) (b := 35797) sub' (by decide)
  · exact good_sound (a := 21546) (b := 35797) sub' (by decide)
  · exact good_sound (a := 37930) (b := 3029) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29748

theorem PEqualNP.Outside.L_lib_29748 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [12, 13], [5, 6], [0, 6], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29748.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
