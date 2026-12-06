import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30633

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [18, 19], [7, 20], [8, 9], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [6, 7, 19], [6, 7], [7, 8], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 21 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 30, 4, 30, 0, 0, 31, 7, 32, 8, 30, 33, 34, 30, 30, 35, 36, 0, 37, 38, 39, 30, 9, 30]), (14, [2, 40, 0, 0, 41, 42, 43, 44, 45, 40, 40, 46, 47, 40, 0, 48, 49, 3, 50, 51, 52, 40, 40, 40]), (23, [0, 0, 53, 54, 55, 56, 57, 58, 59, 60, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 60, 60, 0]), (3, [71, 72, 71, 0, 0, 73, 74, 75, 76, 77, 72, 71, 78, 79, 72, 71, 80, 0, 81, 82, 83, 72, 84, 72]), (14, [5, 40, 0, 0, 41, 42, 43, 44, 45, 40, 40, 46, 47, 40, 0, 48, 49, 6, 50, 51, 52, 40, 40, 40]), (23, [0, 0, 53, 53, 55, 56, 57, 58, 59, 60, 60, 61, 62, 63, 85, 53, 53, 53, 68, 69, 70, 60, 60, 0]), (3, [71, 72, 71, 0, 0, 73, 74, 75, 76, 77, 72, 71, 78, 79, 72, 71, 80, 0, 81, 82, 83, 72, 84, 72]), (19, [86, 87, 86, 87, 86, 86, 0, 0, 88, 89, 87, 86, 90, 91, 92, 86, 93, 87, 94, 0, 95, 87, 96, 87]), (7, [97, 98, 97, 98, 97, 97, 99, 0, 0, 0, 98, 97, 100, 101, 102, 97, 103, 98, 97, 104, 105, 98, 106, 98]), (7, [97, 98, 97, 98, 97, 97, 99, 0, 0, 0, 98, 97, 100, 101, 102, 97, 103, 98, 97, 104, 105, 98, 10, 98]), (19, [107, 108, 107, 108, 107, 107, 0, 0, 109, 108, 108, 107, 110, 111, 112, 107, 113, 108, 114, 0, 115, 108, 11, 108]), (5, [116, 117, 116, 117, 116, 0, 12, 18, 118, 117, 117, 116, 119, 120, 121, 116, 122, 117, 0, 0, 123, 117, 24, 117]), (14, [13, 124, 0, 0, 125, 126, 127, 128, 129, 124, 124, 130, 131, 124, 0, 132, 133, 14, 134, 135, 136, 124, 15, 124]), (23, [0, 0, 53, 54, 55, 56, 57, 58, 59, 60, 60, 61, 62, 63, 137, 65, 66, 67, 68, 69, 70, 60, 60, 0]), (3, [71, 138, 71, 0, 0, 139, 140, 141, 142, 77, 138, 71, 78, 79, 138, 71, 80, 0, 143, 144, 145, 138, 84, 138]), (23, [0, 0, 146, 147, 148, 149, 150, 151, 152, 153, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 153, 16, 0]), (9, [164, 164, 164, 164, 164, 164, 164, 164, 165, 0, 0, 164, 166, 164, 167, 164, 168, 169, 170, 171, 172, 173, 0, 17]), (10, [0, 174, 175, 176, 177, 178, 179, 180, 181, 182, 0, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 182, 193, 0]), (14, [19, 194, 0, 0, 125, 126, 195, 128, 196, 194, 194, 197, 198, 194, 0, 132, 133, 20, 199, 200, 201, 194, 21, 194]), (23, [0, 0, 53, 54, 55, 56, 57, 58, 59, 60, 60, 61, 62, 63, 137, 65, 66, 67, 68, 69, 70, 60, 60, 0]), (3, [71, 202, 71, 0, 0, 203, 204, 141, 205, 77, 202, 71, 78, 79, 202, 71, 80, 0, 143, 144, 206, 202, 84, 202]), (23, [0, 0, 146, 147, 148, 149, 207, 151, 208, 209, 209, 210, 155, 156, 211, 158, 159, 160, 212, 213, 214, 209, 22, 0]), (9, [215, 215, 215, 215, 215, 215, 216, 215, 217, 0, 0, 215, 218, 215, 219, 215, 220, 221, 222, 223, 224, 225, 0, 23]), (10, [0, 174, 226, 227, 177, 178, 228, 229, 230, 231, 0, 232, 233, 234, 235, 236, 188, 237, 238, 239, 240, 231, 241, 0]), (14, [25, 242, 0, 0, 125, 126, 243, 244, 245, 242, 242, 246, 247, 242, 0, 132, 133, 26, 248, 249, 250, 242, 27, 242]), (23, [0, 0, 53, 54, 55, 56, 57, 58, 59, 60, 60, 61, 62, 63, 137, 65, 66, 67, 68, 69, 70, 60, 60, 0]), (3, [71, 251, 71, 0, 0, 252, 253, 141, 254, 77, 251, 71, 78, 79, 251, 71, 80, 0, 143, 144, 255, 251, 84, 251]), (23, [0, 0, 146, 147, 148, 149, 256, 257, 258, 259, 259, 260, 155, 156, 261, 158, 159, 160, 262, 263, 264, 259, 28, 0]), (9, [265, 265, 265, 265, 265, 265, 266, 267, 268, 0, 0, 265, 269, 265, 270, 265, 271, 272, 273, 274, 275, 276, 0, 29]), (10, [0, 174, 277, 278, 177, 178, 279, 280, 281, 282, 0, 283, 284, 285, 286, 287, 188, 288, 289, 290, 291, 282, 292, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4492277, 10642442), (4491957, 11691338), (4492021, 10642698), (4494325, 10644490), (4492277, 10646538), (4525045, 10675210), (4492277, 10707978), (4754101, 11953482), (4491957, 12215626), (4492021, 11691274), (165901, 14706178), (165901, 16541682), (165901, 16541666), (165901, 15755202), (165901, 14706562), (165901, 14706434), (167949, 14708226), (165901, 14710274), (198669, 16574450), (165901, 16607218), (165901, 16541634), (165901, 16279490), (165901, 15755138), (18435, 16746492), (18435, 16648184), (18435, 16517104), (18435, 16517088), (18435, 15730624), (18435, 14681984), (18435, 14681856), (18435, 14681600), (20483, 16748540)]
private def lf_1 : List (Nat × Nat) := [(18435, 16750588), (18435, 16754684), (141323, 16631796), (18435, 16746488), (18435, 16713720), (18435, 16648176), (18435, 16517056), (18435, 16254912), (18435, 15730560), (34829, 16672754), (4492277, 10511370), (4491949, 11691346), (4491957, 11560266), (4229773, 12477810), (4492021, 10511626), (4229645, 12477938), (38925, 16672754), (43021, 16664562), (100365, 16672754), (4491917, 12215666), (4754061, 11953522), (4492021, 11560202), (4229133, 12478450), (4598443, 11650388), (559157, 14837642), (4230101, 11428906), (4229845, 11429162), (5016117, 10642826), (825397, 14837642), (829493, 14829450), (837685, 14821258), (886837, 14837642)]
private def lf_2 : List (Nat × Nat) := [(821301, 14837642), (4229845, 12477738), (5015605, 10643338), (297141, 14837258), (5278549, 11429034), (297205, 14837258), (301301, 14837258), (305397, 14829066), (313589, 14820874), (362741, 14837258), (821493, 14837258), (1345781, 14837258), (4491509, 10642954), (559157, 14837258), (4229333, 11429418), (4229333, 11429674), (825397, 14837258), (829493, 14829066), (837685, 14820874), (886837, 14837258), (821301, 14837258), (4229333, 12478250), (34869, 14837258), (4229333, 10642986), (4229333, 10643242), (38965, 14837258), (43061, 14829066), (51253, 14820874), (100405, 14837258), (4229333, 11691818), (4229373, 10511874), (4360205, 12347378)]
private def lf_3 : List (Nat × Nat) := [(4360205, 12347362), (4491453, 11560770), (5015613, 10512258), (4229373, 10512130), (4231421, 10513922), (4229373, 10515970), (4392973, 12380146), (4360205, 12412914), (4753469, 11823042), (4491453, 12085058), (4229373, 11560706), (4335627, 12437492), (4229365, 10511882), (4491437, 11691858), (4491445, 11560778), (4229261, 12478322), (4229365, 10512138), (4491405, 12216178), (4753421, 11954162), (4229365, 11560714), (4335627, 12421108), (4220931, 12453880), (4368399, 12322800), (4368399, 12322784), (4499647, 11536192), (5023807, 10487680), (4237567, 10487552), (4237567, 10487296), (4222979, 10522364), (4335627, 12425204), (4212739, 12560380), (4339723, 10536692)]
private def lf_4 : List (Nat × Nat) := [(4401167, 12355568), (4368399, 12388336), (4220931, 12453872), (4761663, 11798464), (4499647, 12060480), (4237567, 11536128), (43775, 14681088), (4237567, 2097920), (48127, 14681088), (60415, 14681088), (109567, 14681088), (175103, 14681088), (306175, 14681088), (568319, 14681088), (4237567, 3146496), (4237567, 2097664), (10329077, 6431754), (4225027, 2131708), (8432631, 6423560), (4368399, 3934192), (8432607, 7078944), (4499647, 3147584), (9481087, 6292608), (4237567, 2098944), (4237567, 2098688), (4222979, 2133756), (4220931, 2135804), (4216835, 2139900), (8432639, 6308864), (4225027, 2131704), (4368399, 3999728), (8432639, 6423552)]
private def lf_5 : List (Nat × Nat) := [(8432639, 7078912), (8432639, 6816768), (4237567, 3147520), (8432639, 6292480), (4229309, 10511874), (4229309, 11560770), (4229309, 10512130), (4231357, 10513922), (4229309, 10515970), (4229309, 12347202), (4229309, 12085058), (4229309, 11560706), (4229301, 10511882), (4229293, 11691858), (4229301, 11560778), (4229301, 10512138), (4229301, 11560714), (4237503, 11536192), (4237503, 10487552), (4237503, 10487296), (4222979, 10522300), (4339723, 10536628), (4237503, 12322624), (4237503, 12060480), (4237503, 11536128), (43711, 14681088), (4237503, 3146560), (4237503, 2097920), (48063, 14681088), (60351, 14681088), (109503, 14681088), (175039, 14681088)]
private def lf_6 : List (Nat × Nat) := [(4237503, 3932992), (4237503, 3670848), (4237503, 3146496), (4237503, 2097664), (4225027, 2131644), (8432567, 6423560), (4237503, 3147584), (9743231, 6292608), (4237503, 2098944), (4237503, 2098688), (4222979, 2133692), (4220931, 2135740), (4216835, 2139836), (8432575, 6308864), (4225027, 2131640), (8432575, 6423552), (4237503, 3934016), (4237503, 3671872), (4237503, 3147520), (8432575, 6292480), (4229181, 10511874), (4229181, 11560898), (4229181, 10512258), (4229181, 10512130), (4231229, 10513922), (4229181, 10515970), (4229181, 12347330), (4229181, 12085186), (4229181, 11560834), (4229173, 10511882), (4229165, 11691986), (4229173, 11560906)]
private def lf_7 : List (Nat × Nat) := [(4229173, 10512138), (4229173, 11560842), (4237375, 11536320), (4237375, 10487680), (4237375, 10487552), (4237375, 10487296), (4222979, 10784444), (4339723, 10798772), (4237375, 12322752), (4237375, 12060608), (4237375, 11536256), (305919, 14681088), (4237375, 3146688), (4237375, 2098048), (4237375, 2097920), (310271, 14681088), (322559, 14681088), (371711, 14681088), (437247, 14681088), (4237375, 3933120), (4237375, 3670976), (4237375, 3146624), (4237375, 2097664), (4225027, 2393788), (8694775, 6423560), (4237375, 3147712), (4237375, 2099072), (4237375, 2098944), (4237375, 2098688), (4222979, 2395836), (4220931, 2397884), (4216835, 2401980)]
private def lf_8 : List (Nat × Nat) := [(8694783, 6308864), (4401167, 3966960), (8694783, 6423552), (4237375, 3934144), (4237375, 3672000), (4237375, 3147648), (8694783, 6292480)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 30 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 30
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 17 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_0 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 17 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_0 17 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 17 22

private def g_s2 : Graph := extend g_s1 7 22

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 11 (extend g_s2 19 22) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 559157) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 4229333) (b := 11429418) sub' (by decide)
  · exact good_sound (a := 559157) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 4229333) (b := 11429418) sub' (by decide)
  · exact good_sound (a := 559157) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 559157) (b := 14837258) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4229333) (b := 11429674) sub' (by decide)
  · exact good_sound (a := 4229333) (b := 11429418) sub' (by decide)
  · exact good_sound (a := 4229333) (b := 11429418) sub' (by decide)
  · exact good_sound (a := 559157) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 825397) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 829493) (b := 14829066) sub' (by decide)
  · exact good_sound (a := 837685) (b := 14820874) sub' (by decide)
  · exact good_sound (a := 559157) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 886837) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 4229333) (b := 11429418) sub' (by decide)
  · exact good_sound (a := 821301) (b := 14837258) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4229333) (b := 12478250) sub' (by decide)
  · exact good_sound (a := 4229333) (b := 11429418) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_4
  · exact good_sound (a := 4229333) (b := 11429418) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 297141) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 5278549) (b := 11429034) sub' (by decide)
  · exact good_sound (a := 297141) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 5278549) (b := 11429034) sub' (by decide)
  · exact good_sound (a := 297141) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 297141) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 297205) (b := 14837258) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5278549) (b := 11429034) sub' (by decide)
  · exact good_sound (a := 297141) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 301301) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 305397) (b := 14829066) sub' (by decide)
  · exact good_sound (a := 313589) (b := 14820874) sub' (by decide)
  · exact good_sound (a := 297141) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 362741) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 5278549) (b := 11429034) sub' (by decide)
  · exact good_sound (a := 297141) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 821493) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 1345781) (b := 14837258) sub' (by decide)
  · exact good_sound (a := 5278549) (b := 11429034) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 5278549) (b := 11429034) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 4492277) (b := 10642442) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 4492277) (b := 10642442) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4491957) (b := 11691338) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact good_sound (a := 4492021) (b := 10642698) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 4492277) (b := 10642442) sub' (by decide)
  · exact good_sound (a := 4494325) (b := 10644490) sub' (by decide)
  · exact good_sound (a := 4492277) (b := 10646538) sub' (by decide)
  · exact good_sound (a := 4492277) (b := 10642442) sub' (by decide)
  · exact good_sound (a := 4492277) (b := 10642442) sub' (by decide)
  · exact good_sound (a := 4525045) (b := 10675210) sub' (by decide)
  · exact good_sound (a := 4492277) (b := 10707978) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4754101) (b := 11953482) sub' (by decide)
  · exact good_sound (a := 4491957) (b := 12215626) sub' (by decide)
  · exact good_sound (a := 4492021) (b := 11691274) sub' (by decide)
  · exact good_sound (a := 4492277) (b := 10642442) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4492277) (b := 10642442) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30633

theorem PEqualNP.Outside.L_lib_30633 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [18, 19], [7, 20], [8, 9], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [6, 7, 19], [6, 7], [7, 8], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30633.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
