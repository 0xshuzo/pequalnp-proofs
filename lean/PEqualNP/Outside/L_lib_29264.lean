import Mathlib

namespace PEqualNP.Outside.L_lib_29264

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 16], [7, 17], [8, 9], [9, 10], [10, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [6, 7], [7, 8], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 13 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 10 && b.testBit 13 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [329, 172, 330, 174, 331, 174, 332, 174, 333, 0, 0, 334, 335, 174, 179, 180, 174, 336, 0]), (1, [319, 0, 0, 320, 200, 86, 292, 321, 322, 323, 319, 319, 239, 0, 324, 325, 326, 327, 328]), (8, [225, 315, 209, 226, 209, 317, 209, 316, 0, 0, 0, 227, 228, 209, 229, 209, 230, 209, 318]), (8, [111, 315, 127, 128, 127, 129, 127, 316, 0, 0, 0, 131, 132, 127, 133, 127, 134, 127, 224]), (18, [0, 305, 306, 307, 308, 307, 309, 307, 307, 307, 0, 310, 311, 307, 312, 313, 307, 314, 0]), (18, [0, 33, 299, 137, 300, 137, 301, 137, 302, 137, 0, 303, 141, 137, 142, 143, 137, 304, 0]), (1, [290, 0, 0, 291, 200, 60, 292, 105, 293, 8, 290, 290, 294, 0, 295, 296, 297, 298, 186]), (1, [34, 0, 0, 275, 276, 277, 278, 279, 280, 8, 34, 34, 284, 0, 285, 286, 287, 288, 289]), (8, [111, 281, 127, 128, 127, 129, 127, 282, 0, 0, 0, 131, 132, 127, 133, 127, 283, 127, 224]), (9, [269, 172, 270, 174, 271, 174, 272, 174, 273, 0, 0, 177, 178, 174, 179, 180, 174, 274, 0]), (9, [260, 261, 262, 263, 262, 174, 264, 262, 265, 0, 0, 266, 178, 262, 267, 262, 262, 268, 0]), (7, [252, 253, 253, 254, 253, 166, 255, 0, 0, 0, 253, 256, 165, 257, 253, 257, 257, 258, 259]), (18, [0, 244, 245, 246, 245, 137, 247, 245, 248, 245, 0, 249, 141, 245, 250, 245, 245, 251, 0]), (1, [232, 0, 0, 233, 200, 234, 235, 236, 237, 238, 232, 232, 239, 0, 240, 241, 153, 242, 243]), (8, [225, 221, 209, 226, 209, 222, 209, 223, 0, 0, 0, 227, 228, 209, 229, 209, 230, 209, 231]), (8, [111, 221, 127, 128, 127, 222, 127, 223, 0, 0, 0, 131, 132, 127, 133, 127, 134, 127, 224]), (17, [210, 211, 101, 212, 101, 212, 212, 0, 0, 213, 214, 215, 216, 212, 217, 218, 219, 0, 220]), (1, [198, 0, 0, 199, 200, 201, 202, 203, 204, 127, 198, 198, 205, 0, 206, 207, 149, 208, 209]), (18, [0, 188, 189, 190, 191, 190, 190, 190, 190, 190, 0, 192, 193, 190, 194, 195, 196, 197, 0]), (9, [182, 172, 183, 174, 184, 174, 185, 174, 186, 0, 0, 177, 178, 174, 179, 180, 174, 187, 0]), (9, [171, 172, 173, 174, 175, 174, 175, 174, 176, 0, 0, 177, 178, 174, 179, 180, 174, 181, 0]), (7, [158, 159, 160, 161, 162, 163, 162, 0, 0, 0, 159, 164, 165, 166, 167, 168, 166, 169, 170]), (4, [145, 146, 147, 148, 0, 0, 0, 149, 150, 151, 146, 152, 153, 147, 154, 147, 155, 156, 157]), (18, [0, 33, 136, 137, 138, 137, 138, 137, 139, 137, 0, 140, 141, 137, 142, 143, 137, 144, 0]), (8, [111, 25, 127, 128, 127, 129, 127, 130, 0, 0, 0, 131, 132, 127, 133, 127, 134, 127, 135]), (15, [112, 113, 114, 0, 0, 115, 116, 117, 118, 119, 120, 121, 122, 114, 123, 0, 124, 125, 126]), (17, [100, 101, 102, 103, 102, 104, 102, 0, 0, 105, 101, 106, 107, 102, 108, 102, 109, 0, 110]), (15, [90, 41, 91, 0, 0, 92, 44, 93, 46, 94, 48, 95, 96, 91, 97, 0, 98, 53, 99]), (6, [78, 79, 80, 81, 82, 79, 0, 0, 83, 84, 79, 85, 86, 82, 87, 82, 88, 0, 89]), (8, [67, 68, 69, 70, 71, 69, 69, 72, 0, 0, 0, 73, 74, 69, 75, 69, 76, 69, 77]), (17, [55, 56, 57, 58, 57, 59, 57, 0, 0, 60, 61, 62, 63, 57, 64, 57, 65, 0, 66]), (15, [40, 41, 42, 0, 0, 43, 44, 45, 46, 47, 48, 49, 50, 42, 51, 0, 52, 53, 54])],
    [(18, [0, 33, 34, 34, 34, 34, 34, 34, 34, 34, 0, 35, 36, 34, 34, 37, 38, 39, 0])]]

def leaves : List (List (Nat × Nat)) := [
  [(150869, 336554), (3075, 287740), (5123, 289788), (3075, 291836), (3075, 320508), (3075, 353276), (3075, 418812), (1530, 45061), (7665, 40966), (3579, 40964), (132442, 373413), (181574, 340665), (132474, 307845), (50438, 340665), (1530, 307717), (50182, 340665), (5627, 43012), (3579, 45060), (3579, 57348), (132474, 373381), (181510, 340665), (1530, 307205), (66978, 176213), (118181, 139354), (69027, 172116), (118183, 139352), (7441, 172132), (66978, 438869), (132194, 307989), (71075, 174164), (69027, 176212), (69027, 155732)],
  [(7441, 237668), (66978, 438357), (67234, 176469), (7185, 172390), (7185, 172388), (19479, 8680), (69283, 172372), (7185, 41444), (5137, 174436), (19477, 12778), (7185, 188772), (7185, 237924), (67234, 438613), (66978, 45141), (1122, 439189), (50278, 406425), (1130, 439189), (69027, 41044), (1378, 438933), (66978, 307797), (3170, 438933), (69027, 45140), (17514, 438933), (138641, 106596), (66978, 307285), (1410, 45061), (3459, 40964), (118437, 139610), (52869, 139610), (1410, 307717), (5507, 43012), (3459, 45060)],
  [(3459, 57348), (118405, 139610), (1410, 307205), (1410, 176213), (150615, 74152), (3459, 172116), (3459, 155740), (3459, 155772), (1410, 438869), (5507, 174164), (3459, 176212), (3459, 155732), (3459, 221308), (1410, 438357), (1538, 176469), (1538, 45061), (7409, 40966), (3587, 40964), (115878, 406361), (72881, 172358), (50310, 406361), (7409, 41222), (52741, 139610), (50182, 406361), (5635, 43012), (3587, 45060), (3587, 57348), (115846, 406361), (7409, 172294), (1538, 307205), (3587, 172372), (3587, 155996)],
  [(3587, 156028), (3587, 25084), (5635, 174420), (3587, 176468), (3587, 155988), (3587, 237908), (1538, 438613), (138577, 369324), (150871, 336552), (68611, 303828), (68611, 304084), (152917, 338602), (150869, 340650), (167255, 352936), (150871, 369320), (68611, 434900), (67010, 45077), (66578, 308205), (69059, 40980), (69059, 24604), (197954, 307861), (66834, 307949), (67010, 307733), (68626, 307949), (69059, 45076), (82962, 307949), (66578, 307949), (197906, 307949), (67010, 307221), (67074, 45269), (66690, 439125), (138577, 106668)],
  [(66730, 439125), (69123, 41172), (66722, 439125), (68738, 439125), (150869, 77994), (150871, 73896), (83114, 439125), (150871, 106664), (69123, 172244), (67074, 307413), (328706, 45781), (150869, 74410), (138577, 107180), (150871, 74408), (330755, 41684), (330755, 41940), (152917, 76458), (150869, 78506), (167255, 90792), (150871, 107176), (330755, 172756), (263170, 111277), (265219, 107180), (265219, 90812), (265219, 25340), (265219, 25596), (265219, 156412), (19477, 271338), (138561, 369324), (19479, 271336), (138561, 369332), (21525, 273386)],
  [(19479, 275432), (35863, 287720), (19479, 304104), (19479, 336872), (19479, 402408), (3075, 25084), (132458, 307861), (132434, 373421), (132450, 307861), (132418, 307861), (3715, 172372), (1282, 307861), (5122, 305813), (148842, 307861), (165226, 291477), (132354, 307861), (265219, 172372), (17814, 143465), (19861, 139370), (19863, 139368), (17814, 406121), (138305, 41364), (17814, 145512), (19863, 143464), (36247, 155752), (19863, 172136), (19863, 204904), (17814, 405609), (19989, 139626), (19991, 139624), (19991, 8680), (3587, 434516)],
  [(263170, 176469), (265219, 155996), (267267, 174420), (265219, 176468), (265219, 155988), (265219, 237908), (19991, 401768), (3075, 28700), (3563, 45076), (3555, 45076), (3523, 45076), (3459, 45076), (3331, 45076), (3587, 45076), (5122, 371373), (19947, 45076), (36331, 28692), (134531, 45076), (265219, 45076), (138561, 369302), (138561, 369300), (138561, 352924), (85015, 271080), (85015, 271336), (136513, 371348), (138561, 352916), (85015, 402152), (83478, 12521), (83094, 406377), (138561, 90268), (85527, 8424), (85142, 406377)],
  [(138561, 106644), (85527, 139496), (83478, 274665), (345110, 13033), (138561, 107158), (138561, 107156), (138561, 90780), (347159, 8936), (347159, 9192), (136513, 109204), (138561, 90772), (347159, 140008), (279574, 13033), (138561, 107180), (138561, 90812), (281623, 8936), (281623, 9192), (281623, 140008), (66986, 176725), (132434, 111277), (66978, 176725), (132418, 111277), (1410, 176725), (1282, 176725), (151125, 74154), (151127, 74152), (3587, 221564), (5122, 174677), (83370, 176725), (99754, 160341), (66946, 176725), (132354, 111277)],
  [(263170, 176725), (3075, 25596), (66986, 438869), (132418, 373421), (1282, 438869), (5122, 436821), (83370, 438869), (99754, 422485), (66946, 438869), (132354, 373421), (7169, 369324), (7169, 352956), (7169, 287484), (7169, 287740), (5121, 338602), (7169, 467624), (19541, 336810), (138497, 369324), (19543, 336808), (138497, 352956), (138497, 303828), (21589, 338858), (19543, 471976), (35927, 353192), (19543, 369576), (19543, 467880), (20053, 74154), (20055, 74152), (265219, 156028), (20055, 467368), (3075, 28796), (69035, 45140)],
  [(3459, 45140), (3331, 45140), (3587, 45140), (85419, 45140), (101803, 28756), (68995, 45140), (134531, 45140), (265219, 45140), (279638, 209577), (138497, 107180), (138497, 90812), (138497, 25340), (281687, 74664), (279638, 211624), (281687, 209576), (281687, 205480)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 33 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 33
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 32 (extend g_s1 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 31 (extend g_s1 1 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 1 5

private def g_s3 : Graph := extend g_s2 15 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 30 (extend g_s3 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 29 (extend g_s3 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 28 (extend g_s3 4 17) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1506) (b := 45077) sub' (by decide)
  · exact good_sound (a := 52709) (b := 8218) sub' (by decide)
  · exact good_sound (a := 3555) (b := 40980) sub' (by decide)
  · exact good_sound (a := 52711) (b := 8216) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 132450) (b := 307861) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_2
  · exact good_sound (a := 1506) (b := 307733) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_3
  · exact good_sound (a := 5603) (b := 43028) sub' (by decide)
  · exact good_sound (a := 3555) (b := 45076) sub' (by decide)
  · exact good_sound (a := 3555) (b := 40980) sub' (by decide)
  · exact good_sound (a := 3555) (b := 24596) sub' (by decide)
  · exact good_sound (a := 3555) (b := 40980) sub' (by decide)
  · exact good_sound (a := 132450) (b := 373397) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_4
  · exact good_sound (a := 1506) (b := 307221) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1506) (b := 45061) sub' (by decide)
  · exact good_sound (a := 7665) (b := 40966) sub' (by decide)
  · exact good_sound (a := 3555) (b := 40964) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 181574) (b := 340665) sub' (by decide)
  · exact good_sound (a := 132450) (b := 307845) sub' (by decide)
  · exact good_sound (a := 50438) (b := 340665) sub' (by decide)
  · exact good_sound (a := 1506) (b := 307717) sub' (by decide)
  · exact good_sound (a := 50182) (b := 340665) sub' (by decide)
  · exact good_sound (a := 5603) (b := 43012) sub' (by decide)
  · exact good_sound (a := 3555) (b := 45060) sub' (by decide)
  · exact good_sound (a := 3555) (b := 40964) sub' (by decide)
  · exact good_sound (a := 3555) (b := 57348) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 132450) (b := 373381) sub' (by decide)
  · exact good_sound (a := 181510) (b := 340665) sub' (by decide)
  · exact good_sound (a := 1506) (b := 307205) sub' (by decide)

private def g_s4 : Graph := extend g_s1 1 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 27 (extend g_s4 8 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 26 (extend g_s4 8 7) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1666) (b := 176469) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_5
  · exact good_sound (a := 3715) (b := 172372) sub' (by decide)
  · exact good_sound (a := 3715) (b := 155996) sub' (by decide)
  · exact good_sound (a := 3715) (b := 172372) sub' (by decide)
  · exact good_sound (a := 3715) (b := 156028) sub' (by decide)
  · exact good_sound (a := 3715) (b := 172372) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5763) (b := 174420) sub' (by decide)
  · exact good_sound (a := 3715) (b := 176468) sub' (by decide)
  · exact good_sound (a := 3715) (b := 172372) sub' (by decide)
  · exact good_sound (a := 3715) (b := 155988) sub' (by decide)
  · exact good_sound (a := 3715) (b := 172372) sub' (by decide)
  · exact good_sound (a := 3715) (b := 221564) sub' (by decide)
  · exact good_sound (a := 3715) (b := 172372) sub' (by decide)
  · exact good_sound (a := 1666) (b := 438613) sub' (by decide)

private def g_s5 : Graph := extend g_s1 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 24 (extend g_s5 7 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1538) (b := 110765) sub' (by decide)
  · exact good_sound (a := 150869) (b := 73898) sub' (by decide)
  · exact good_sound (a := 3587) (b := 106668) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 3587) (b := 90300) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 3587) (b := 24828) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 24 _ sub' cert_7
  · exact good_sound (a := 152917) (b := 75946) sub' (by decide)
  · exact good_sound (a := 150869) (b := 77994) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 167255) (b := 90280) sub' (by decide)
  · exact good_sound (a := 150871) (b := 106664) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 3587) (b := 204968) sub' (by decide)
  · exact good_sound (a := 1538) (b := 372909) sub' (by decide)

private def g_s6 : Graph := extend g_s1 1 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 23 (extend g_s6 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 22 (extend g_s6 16 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 21 (extend g_s6 16 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 20 (extend g_s6 16 18) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 23 _ sub' cert_8
  · exact good_sound (a := 19925) (b := 73770) sub' (by decide)
  · exact good_sound (a := 7633) (b := 106540) sub' (by decide)
  · exact good_sound (a := 19927) (b := 73768) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_9
  · exact good_sound (a := 19927) (b := 73768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 66818) (b := 307925) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_10
  · exact good_sound (a := 66562) (b := 307925) sub' (by decide)
  · exact good_sound (a := 21973) (b := 75818) sub' (by decide)
  · exact good_sound (a := 19925) (b := 77866) sub' (by decide)
  · exact good_sound (a := 19927) (b := 73768) sub' (by decide)
  · exact good_sound (a := 36311) (b := 90152) sub' (by decide)
  · exact good_sound (a := 19927) (b := 106536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 197890) (b := 307925) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 19 (extend g_s1 1 18) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 32 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 31 _ sub' cert_1
  · exact good_sound (a := 132434) (b := 373421) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 132418) (b := 373421) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 1282) (b := 373421) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1026) (b := 291837) sub' (by decide)
  · exact good_sound (a := 3074) (b := 373421) sub' (by decide)
  · exact good_sound (a := 5122) (b := 371373) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 148818) (b := 373421) sub' (by decide)
  · exact good_sound (a := 165202) (b := 357037) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 132354) (b := 373421) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_12

private def g_s7 : Graph := extend g_0 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 18 (extend g_s7 4 0) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 17 (extend g_s8 8 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 17 (extend g_s8 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 16 (extend g_s8 8 7) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18070) (b := 143721) sub' (by decide)
  · exact good_sound (a := 20117) (b := 139626) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_14
  · exact good_sound (a := 20119) (b := 139624) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_15
  · exact good_sound (a := 20119) (b := 139624) sub' (by decide)
  · exact good_sound (a := 20119) (b := 139624) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_16
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18070) (b := 145768) sub' (by decide)
  · exact good_sound (a := 20119) (b := 143720) sub' (by decide)
  · exact good_sound (a := 20119) (b := 139624) sub' (by decide)
  · exact good_sound (a := 36503) (b := 156008) sub' (by decide)
  · exact good_sound (a := 20119) (b := 172392) sub' (by decide)
  · exact good_sound (a := 20119) (b := 205160) sub' (by decide)
  · exact good_sound (a := 20119) (b := 139624) sub' (by decide)
  · exact good_sound (a := 18070) (b := 405865) sub' (by decide)

private def g_s9 : Graph := extend g_s7 4 9

private def g_s10 : Graph := extend g_s9 7 10

private def g_s11 : Graph := extend g_s10 18 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 15 (extend g_s11 1 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 14 (extend g_s11 1 18) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3075) (b := 287740) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1258) (b := 307733) sub' (by decide)
  · exact good_sound (a := 132434) (b := 373421) sub' (by decide)
  · exact good_sound (a := 1250) (b := 307733) sub' (by decide)
  · exact good_sound (a := 1218) (b := 307733) sub' (by decide)
  · exact good_sound (a := 1154) (b := 307733) sub' (by decide)
  · exact good_sound (a := 1282) (b := 307733) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_17
  · exact good_sound (a := 3075) (b := 287740) sub' (by decide)
  · exact good_sound (a := 3075) (b := 287740) sub' (by decide)
  · exact good_sound (a := 5122) (b := 305685) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17642) (b := 307733) sub' (by decide)
  · exact good_sound (a := 34026) (b := 291349) sub' (by decide)
  · exact good_sound (a := 66754) (b := 307733) sub' (by decide)
  · exact good_sound (a := 132226) (b := 307733) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_18

private theorem node_10 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7361) (b := 303638) sub' (by decide)
  · exact good_sound (a := 7361) (b := 303636) sub' (by decide)
  · exact good_sound (a := 7361) (b := 287260) sub' (by decide)
  · exact good_sound (a := 7361) (b := 303636) sub' (by decide)
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 138561) (b := 303764) sub' (by decide)
  · exact good_sound (a := 7361) (b := 303892) sub' (by decide)
  · exact good_sound (a := 7361) (b := 303636) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5313) (b := 305684) sub' (by decide)
  · exact good_sound (a := 150869) (b := 340650) sub' (by decide)
  · exact good_sound (a := 7361) (b := 303636) sub' (by decide)
  · exact good_sound (a := 7361) (b := 287252) sub' (by decide)
  · exact good_sound (a := 7361) (b := 303636) sub' (by decide)
  · exact good_sound (a := 138561) (b := 369300) sub' (by decide)
  · exact good_sound (a := 7361) (b := 434964) sub' (by decide)
  · exact absurd rfl hne

private theorem node_9 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17942) (b := 12521) sub' (by decide)
  · exact good_sound (a := 150869) (b := 73898) sub' (by decide)
  · exact good_sound (a := 138561) (b := 106668) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 138561) (b := 90300) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 19991) (b := 8424) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 152917) (b := 75946) sub' (by decide)
  · exact good_sound (a := 150869) (b := 77994) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 167255) (b := 90280) sub' (by decide)
  · exact good_sound (a := 150871) (b := 106664) sub' (by decide)
  · exact good_sound (a := 150871) (b := 73896) sub' (by decide)
  · exact good_sound (a := 19991) (b := 204968) sub' (by decide)
  · exact good_sound (a := 17942) (b := 274665) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 13 (extend g_s7 4 12) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s7 4 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 12 (extend g_s12 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 11 (extend g_s12 16 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 10 (extend g_s12 16 18) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 12 _ sub' cert_20
  · exact good_sound (a := 7617) (b := 106518) sub' (by decide)
  · exact good_sound (a := 7617) (b := 106516) sub' (by decide)
  · exact good_sound (a := 7617) (b := 90140) sub' (by decide)
  · exact good_sound (a := 7617) (b := 106516) sub' (by decide)
  · exact good_sound (a := 19927) (b := 73768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 83222) (b := 275177) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_21
  · exact good_sound (a := 82966) (b := 275177) sub' (by decide)
  · exact good_sound (a := 5569) (b := 108564) sub' (by decide)
  · exact good_sound (a := 19925) (b := 77866) sub' (by decide)
  · exact good_sound (a := 7617) (b := 106516) sub' (by decide)
  · exact good_sound (a := 7617) (b := 90132) sub' (by decide)
  · exact good_sound (a := 7617) (b := 106516) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 214294) (b := 275177) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_22

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 9 (extend g_s7 4 18) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 18 _ sub' cert_13
  · exact good_sound (a := 17430) (b := 275433) sub' (by decide)
  · exact good_sound (a := 17430) (b := 275433) sub' (by decide)
  · exact good_sound (a := 7617) (b := 24604) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 17686) (b := 275177) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 17430) (b := 275433) sub' (by decide)
  · exact good_sound (a := 19478) (b := 275177) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_19
  · exact good_sound (a := 7617) (b := 40980) sub' (by decide)
  · exact good_sound (a := 17430) (b := 275433) sub' (by decide)
  · exact good_sound (a := 7617) (b := 40980) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 148758) (b := 275177) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_23

private def g_s13 : Graph := extend g_0 12 8

private def g_s14 : Graph := extend g_s13 18 8

private def g_s15 : Graph := extend g_s14 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 7 (extend g_s15 17 9) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 150615) (b := 336808) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172118) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 155740) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 155772) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 7 _ sub' cert_24
  · exact good_sound (a := 150615) (b := 336808) sub' (by decide)
  · exact good_sound (a := 5377) (b := 174164) sub' (by decide)
  · exact good_sound (a := 154711) (b := 336808) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 155732) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 221308) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 410710) (b := 78761) sub' (by decide)

private def g_s16 : Graph := extend g_s14 9 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 6 (extend g_s16 17 9) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 150615) (b := 74664) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172118) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 155740) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 155772) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 6 _ sub' cert_25
  · exact good_sound (a := 150615) (b := 74664) sub' (by decide)
  · exact good_sound (a := 5377) (b := 174164) sub' (by decide)
  · exact good_sound (a := 154711) (b := 74664) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 155732) sub' (by decide)
  · exact good_sound (a := 7425) (b := 172116) sub' (by decide)
  · exact good_sound (a := 7425) (b := 221308) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 412759) (b := 74664) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_15 deg sub'
  · exact good_sound (a := 150869) (b := 74410) sub' (by decide)
  · exact good_sound (a := 7425) (b := 107180) sub' (by decide)
  · exact good_sound (a := 150871) (b := 74408) sub' (by decide)
  · exact good_sound (a := 7425) (b := 90812) sub' (by decide)
  · exact good_sound (a := 150871) (b := 74408) sub' (by decide)
  · exact good_sound (a := 7425) (b := 25340) sub' (by decide)
  · exact good_sound (a := 150871) (b := 74408) sub' (by decide)
  · exact node_16 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 152917) (b := 76458) sub' (by decide)
  · exact good_sound (a := 150869) (b := 78506) sub' (by decide)
  · exact good_sound (a := 150871) (b := 74408) sub' (by decide)
  · exact good_sound (a := 167255) (b := 90792) sub' (by decide)
  · exact good_sound (a := 150871) (b := 107176) sub' (by decide)
  · exact good_sound (a := 150871) (b := 74408) sub' (by decide)
  · exact good_sound (a := 7425) (b := 156412) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_13 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 150869) (b := 336554) sub' (by decide)
  · exact good_sound (a := 7425) (b := 369324) sub' (by decide)
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact good_sound (a := 7425) (b := 352956) sub' (by decide)
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact good_sound (a := 7425) (b := 287484) sub' (by decide)
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 152917) (b := 338602) sub' (by decide)
  · exact good_sound (a := 150869) (b := 340650) sub' (by decide)
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact good_sound (a := 167255) (b := 352936) sub' (by decide)
  · exact good_sound (a := 150871) (b := 369320) sub' (by decide)
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact good_sound (a := 7425) (b := 467624) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 5 (extend g_0 12 10) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_0 12 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 4 (extend g_s17 6 0) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 6 9

private def g_s19 : Graph := extend g_s18 7 10

private def g_s20 : Graph := extend g_s19 16 10

private def g_s21 : Graph := extend g_s20 18 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 3 (extend g_s21 1 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 2 (extend g_s21 1 18) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3075) (b := 418812) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 68651) (b := 435028) sub' (by decide)
  · exact good_sound (a := 132434) (b := 373421) sub' (by decide)
  · exact good_sound (a := 68643) (b := 435028) sub' (by decide)
  · exact good_sound (a := 132418) (b := 373421) sub' (by decide)
  · exact good_sound (a := 3203) (b := 435028) sub' (by decide)
  · exact good_sound (a := 1282) (b := 307797) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_28
  · exact good_sound (a := 3075) (b := 418812) sub' (by decide)
  · exact good_sound (a := 3075) (b := 418812) sub' (by decide)
  · exact good_sound (a := 7171) (b := 435028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 85035) (b := 435028) sub' (by decide)
  · exact good_sound (a := 101419) (b := 418644) sub' (by decide)
  · exact good_sound (a := 68611) (b := 435028) sub' (by decide)
  · exact good_sound (a := 132226) (b := 307797) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_29

private theorem node_20 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 138369) (b := 303702) sub' (by decide)
  · exact good_sound (a := 138369) (b := 303700) sub' (by decide)
  · exact good_sound (a := 138369) (b := 287324) sub' (by decide)
  · exact good_sound (a := 138369) (b := 303700) sub' (by decide)
  · exact good_sound (a := 138369) (b := 287356) sub' (by decide)
  · exact good_sound (a := 138369) (b := 303700) sub' (by decide)
  · exact good_sound (a := 150871) (b := 336552) sub' (by decide)
  · exact good_sound (a := 138369) (b := 303956) sub' (by decide)
  · exact good_sound (a := 138369) (b := 303700) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 136321) (b := 305748) sub' (by decide)
  · exact good_sound (a := 150869) (b := 340650) sub' (by decide)
  · exact good_sound (a := 138369) (b := 303700) sub' (by decide)
  · exact good_sound (a := 138369) (b := 287316) sub' (by decide)
  · exact good_sound (a := 138369) (b := 303700) sub' (by decide)
  · exact good_sound (a := 138369) (b := 369236) sub' (by decide)
  · exact node_21 deg sub'
  · exact absurd rfl hne

private theorem node_19 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17622) (b := 471849) sub' (by decide)
  · exact good_sound (a := 19669) (b := 73770) sub' (by decide)
  · exact good_sound (a := 138369) (b := 106540) sub' (by decide)
  · exact good_sound (a := 19671) (b := 73768) sub' (by decide)
  · exact good_sound (a := 138369) (b := 90172) sub' (by decide)
  · exact good_sound (a := 19671) (b := 73768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17622) (b := 471849) sub' (by decide)
  · exact good_sound (a := 17622) (b := 471849) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 17622) (b := 473897) sub' (by decide)
  · exact good_sound (a := 17622) (b := 471849) sub' (by decide)
  · exact good_sound (a := 19671) (b := 73768) sub' (by decide)
  · exact good_sound (a := 36055) (b := 90152) sub' (by decide)
  · exact good_sound (a := 19671) (b := 106536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17622) (b := 471849) sub' (by decide)
  · exact good_sound (a := 17622) (b := 471849) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18006) (b := 209065) sub' (by decide)
  · exact good_sound (a := 20053) (b := 73898) sub' (by decide)
  · exact good_sound (a := 138497) (b := 106668) sub' (by decide)
  · exact good_sound (a := 20055) (b := 73896) sub' (by decide)
  · exact good_sound (a := 138497) (b := 90300) sub' (by decide)
  · exact good_sound (a := 20055) (b := 73896) sub' (by decide)
  · exact good_sound (a := 138497) (b := 24828) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact good_sound (a := 18006) (b := 211112) sub' (by decide)
  · exact good_sound (a := 20055) (b := 209064) sub' (by decide)
  · exact good_sound (a := 20055) (b := 73896) sub' (by decide)
  · exact good_sound (a := 36439) (b := 90280) sub' (by decide)
  · exact good_sound (a := 20055) (b := 106664) sub' (by decide)
  · exact good_sound (a := 20055) (b := 73896) sub' (by decide)
  · exact good_sound (a := 20055) (b := 204968) sub' (by decide)
  · exact good_sound (a := 18006) (b := 471209) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 1 (extend g_s17 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 0 (extend g_s17 6 18) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 4 _ sub' cert_27
  · exact good_sound (a := 17494) (b := 471977) sub' (by decide)
  · exact good_sound (a := 17494) (b := 471977) sub' (by decide)
  · exact good_sound (a := 138625) (b := 24668) sub' (by decide)
  · exact good_sound (a := 17494) (b := 471977) sub' (by decide)
  · exact good_sound (a := 138625) (b := 24700) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 17750) (b := 471721) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 17494) (b := 471977) sub' (by decide)
  · exact good_sound (a := 19542) (b := 471721) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_30
  · exact good_sound (a := 138625) (b := 41044) sub' (by decide)
  · exact good_sound (a := 17494) (b := 471977) sub' (by decide)
  · exact good_sound (a := 138625) (b := 41044) sub' (by decide)
  · exact good_sound (a := 138625) (b := 90236) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 0 _ sub' cert_31

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_26
  · exact good_sound (a := 148822) (b := 342697) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)
  · exact good_sound (a := 165206) (b := 357033) sub' (by decide)
  · exact good_sound (a := 148822) (b := 373417) sub' (by decide)
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 148822) (b := 340649) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29264

theorem PEqualNP.Outside.L_lib_29264 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 16], [7, 17], [8, 9], [9, 10], [10, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [6, 7], [7, 8], [0, 10]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29264.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
