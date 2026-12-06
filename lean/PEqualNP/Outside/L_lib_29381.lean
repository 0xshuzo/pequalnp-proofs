import Mathlib

namespace PEqualNP.Outside.L_lib_29381

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [0, 1], [1, 2, 12], [1, 2], [3, 4], [4, 5], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 13 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(3, [229, 229, 229, 0, 0, 374, 375, 376, 377, 378, 229, 229, 379, 1, 0, 382, 383, 247]), (2, [145, 145, 0, 0, 236, 380, 238, 239, 240, 151, 145, 145, 241, 0, 381, 242, 243, 244]), (2, [209, 209, 0, 0, 210, 371, 212, 213, 214, 3, 209, 209, 224, 0, 373, 226, 227, 228]), (16, [107, 372, 365, 217, 366, 367, 366, 368, 366, 0, 0, 369, 370, 366, 223, 366, 0, 125]), (16, [107, 203, 365, 217, 366, 367, 366, 368, 366, 0, 0, 369, 370, 366, 223, 366, 0, 125]), (12, [192, 0, 0, 192, 192, 192, 192, 192, 192, 192, 364, 194, 0, 192, 195, 196, 197, 192]), (8, [168, 359, 360, 359, 361, 359, 359, 359, 0, 0, 359, 362, 363, 361, 359, 361, 0, 176]), (6, [157, 349, 350, 349, 351, 349, 0, 0, 352, 353, 349, 354, 355, 351, 356, 0, 357, 358]), (3, [340, 340, 340, 0, 0, 341, 342, 343, 344, 345, 340, 340, 329, 330, 0, 346, 347, 348]), (3, [123, 123, 123, 0, 0, 274, 275, 337, 338, 339, 123, 123, 329, 330, 0, 287, 288, 289]), (3, [120, 120, 120, 0, 0, 326, 333, 334, 334, 328, 120, 120, 329, 330, 0, 335, 334, 336]), (3, [120, 120, 120, 0, 0, 326, 326, 327, 326, 328, 120, 120, 329, 330, 0, 331, 326, 332]), (15, [77, 318, 319, 320, 321, 322, 321, 0, 0, 80, 322, 323, 324, 321, 322, 0, 325, 86]), (7, [308, 309, 310, 309, 311, 309, 312, 0, 0, 0, 309, 313, 314, 311, 309, 315, 316, 317]), (5, [296, 297, 298, 297, 299, 0, 0, 0, 300, 301, 297, 302, 303, 299, 304, 305, 306, 307]), (3, [177, 248, 290, 0, 0, 291, 275, 292, 277, 184, 248, 293, 294, 295, 0, 287, 288, 190]), (3, [123, 123, 123, 0, 0, 274, 275, 276, 277, 278, 123, 123, 279, 17, 0, 287, 288, 289]), (2, [145, 145, 0, 0, 236, 280, 281, 282, 150, 283, 145, 145, 284, 0, 153, 285, 155, 286]), (12, [252, 0, 0, 19, 263, 264, 265, 266, 267, 268, 252, 252, 0, 269, 270, 271, 272, 273]), (2, [110, 110, 0, 0, 253, 254, 255, 256, 257, 217, 110, 110, 258, 0, 259, 260, 261, 262]), (3, [177, 248, 179, 0, 0, 249, 231, 250, 233, 234, 248, 251, 186, 187, 0, 245, 246, 190]), (3, [229, 229, 229, 0, 0, 230, 231, 232, 233, 234, 229, 229, 235, 22, 0, 245, 246, 247]), (2, [145, 145, 0, 0, 236, 237, 238, 239, 240, 151, 145, 145, 241, 0, 153, 242, 243, 244]), (2, [209, 209, 0, 0, 210, 211, 212, 213, 214, 24, 209, 209, 224, 0, 225, 226, 227, 228]), (16, [107, 215, 216, 217, 218, 219, 218, 220, 218, 0, 0, 221, 222, 218, 223, 218, 0, 125]), (2, [191, 26, 0, 0, 198, 199, 200, 201, 202, 203, 191, 191, 204, 0, 205, 206, 207, 208]), (12, [192, 0, 0, 192, 192, 192, 192, 192, 192, 192, 193, 194, 0, 192, 195, 196, 197, 192]), (3, [177, 178, 179, 0, 0, 180, 181, 182, 183, 184, 178, 185, 186, 187, 0, 188, 189, 190]), (8, [168, 169, 170, 169, 169, 169, 169, 169, 0, 0, 169, 171, 172, 173, 174, 175, 0, 176]), (6, [157, 158, 159, 158, 158, 158, 0, 0, 160, 161, 158, 162, 163, 164, 165, 0, 166, 167]), (2, [145, 145, 0, 0, 146, 147, 148, 149, 150, 151, 145, 145, 152, 0, 153, 154, 155, 156]), (17, [0, 126, 127, 32, 138, 139, 138, 138, 138, 138, 0, 140, 141, 138, 142, 143, 144, 0])],
    [(2, [89, 89, 0, 0, 128, 91, 129, 130, 131, 132, 89, 89, 133, 0, 134, 135, 136, 137]), (16, [107, 108, 109, 34, 120, 120, 120, 120, 120, 0, 0, 121, 122, 120, 123, 124, 0, 125]), (2, [110, 110, 0, 0, 111, 112, 113, 114, 115, 95, 110, 110, 116, 0, 117, 118, 119, 100]), (17, [0, 87, 88, 36, 101, 101, 101, 101, 101, 101, 0, 102, 103, 101, 104, 105, 106, 0]), (2, [89, 89, 0, 0, 90, 91, 92, 93, 94, 95, 89, 89, 96, 0, 97, 98, 99, 100]), (15, [77, 78, 79, 78, 78, 78, 78, 0, 0, 80, 78, 81, 82, 83, 84, 0, 85, 86]), (4, [64, 65, 66, 65, 0, 0, 0, 67, 68, 69, 65, 70, 71, 72, 73, 74, 75, 76]), (2, [41, 40, 0, 0, 53, 54, 55, 56, 57, 58, 41, 41, 59, 0, 60, 61, 62, 63]), (12, [42, 0, 0, 42, 42, 42, 43, 44, 45, 46, 47, 48, 0, 42, 49, 50, 51, 52])]]

def leaves : List (List (Nat × Nat)) := [
  [(3077, 140282), (1030, 12345), (1030, 12537), (1030, 12473), (1030, 144185), (1030, 143929), (7169, 140246), (1030, 14393), (1030, 28729), (1030, 45241), (1030, 209465), (1030, 143417), (101717, 156330), (3109, 140250), (101701, 156330), (3205, 172890), (68869, 139994), (3589, 74202), (7173, 140250), (19461, 140250), (101637, 139994), (68613, 140250), (134149, 74202), (18410, 12309), (1050, 12485), (19467, 8212), (51050, 12437), (1818, 12485), (1562, 12485), (3098, 176965), (5146, 174917), (19471, 8208)],
  [(17434, 176965), (34586, 12485), (66586, 176965), (132122, 12485), (18346, 45141), (33914, 144133), (19467, 41044), (83370, 176725), (35962, 144133), (38010, 142085), (19471, 41040), (50298, 144133), (99450, 144133), (18346, 176213), (3085, 140274), (3083, 140276), (3079, 140280), (101719, 156328), (3111, 140248), (101703, 139960), (3207, 172920), (68871, 140024), (3591, 74232), (7175, 140280), (19463, 140280), (101639, 140024), (68615, 140280), (134151, 74232), (3087, 140272), (5131, 142324), (3083, 144372), (3087, 156656)],
  [(3087, 173040), (3087, 205808), (18090, 110933), (3085, 74226), (19467, 74196), (3079, 74232), (2038, 28681), (3111, 74200), (1990, 12345), (3207, 106872), (1798, 12345), (7175, 74232), (19463, 74232), (34694, 12345), (66566, 12345), (3087, 74224), (21515, 76244), (19467, 78292), (3087, 90608), (3087, 106992), (18090, 242005), (3117, 140242), (3115, 140244), (101719, 139944), (101703, 139944), (3207, 172888), (68871, 139992), (3591, 74200), (7175, 140248), (19463, 140248), (101639, 139992), (68615, 140248)],
  [(134151, 74200), (3119, 140240), (19471, 140272), (5163, 142292), (3115, 144340), (3119, 156624), (3119, 173008), (3119, 205776), (3079, 8200), (3127, 8200), (3111, 8200), (3271, 8200), (3207, 8200), (3847, 8200), (3591, 8200), (7175, 8200), (19463, 8200), (35975, 8200), (68615, 8200), (134151, 8200), (18346, 12373), (1146, 45189), (19467, 8276), (1914, 45189), (1658, 45189), (3194, 176901), (5242, 174853), (19471, 8272), (17530, 176901), (66682, 176901), (132218, 45189), (18090, 45397)],
  [(1530, 209413), (19467, 8660), (3578, 209413), (5626, 207365), (19471, 8656), (17914, 209413), (34298, 209413), (18090, 176469), (18418, 12301), (1034, 12341), (19459, 8204), (18386, 12333), (1994, 12341), (51058, 12429), (1802, 12501), (83442, 143885), (3082, 176981), (19459, 12300), (19459, 8200), (34570, 12501), (66570, 176981), (18418, 143373), (3077, 9210), (1030, 144377), (7169, 106838), (1030, 146425), (1030, 160761), (1030, 177145), (1030, 209913), (101717, 25258), (3749, 106842), (101701, 25258)],
  [(3717, 106842), (68869, 25258), (3589, 106842), (7173, 106842), (19461, 106842), (101637, 25258), (68613, 25258), (134149, 106842), (3079, 9208), (101719, 25256), (134311, 41816), (101703, 25256), (134279, 41816), (68871, 25256), (19469, 106834), (19467, 106836), (3591, 106840), (19471, 106832), (19471, 106864), (19471, 74224), (21515, 108884), (19467, 110932), (3591, 123224), (7175, 25256), (19463, 8888), (101639, 25256), (68615, 25256), (134151, 25256), (3087, 25584), (134319, 58192), (34634, 143541), (134287, 58192)],
  [(1802, 143541), (1546, 143541), (5130, 141493), (4087, 8200), (134311, 58192), (101703, 25264), (134279, 58192), (68871, 25264), (7175, 25264), (101639, 25264), (68615, 25264), (134151, 25264), (34570, 143541), (66570, 143541), (134159, 25264), (1034, 144373), (51026, 143533), (51058, 143501), (3082, 143541), (7169, 24588), (99670, 160425), (3751, 106840), (99654, 160425), (3719, 106840), (66822, 160425), (7175, 106840), (19463, 106840), (99590, 160425), (66566, 160425), (134151, 106840), (8177, 24588), (8161, 24588)],
  [(8129, 24588), (8065, 24588), (7937, 24588), (7681, 24588), (17422, 144049), (24225, 106840), (40833, 24588), (72705, 24588), (138241, 24588), (3759, 123216), (99658, 144053), (3727, 123216), (66826, 144053), (3599, 123216), (7183, 123216), (3751, 123216), (4039, 8200), (3719, 123216), (3591, 123216), (7175, 123216), (36743, 8200), (134151, 123216), (99594, 144053), (66570, 144053), (134159, 123216), (20467, 8204), (116050, 144045), (116082, 144013), (3082, 144053), (20467, 12300), (20467, 8200), (18314, 12341)],
  [(17450, 144341), (20363, 8244), (20367, 8240), (83242, 144085), (83338, 143925), (19498, 144085), (20363, 12340), (17450, 144085), (116010, 144085), (82986, 144085), (18314, 143413), (17930, 12469), (17578, 176981), (19979, 8372), (19983, 8368), (19983, 8432), (19626, 176981), (19979, 12468), (19983, 41200), (83114, 176981), (17930, 143541), (20389, 41050), (20395, 41044), (20391, 41048), (20399, 41040), (50282, 144149), (22443, 43092), (20395, 45140), (115818, 144149), (19479, 74216), (19479, 74152), (3599, 74224)],
  [(19477, 12298), (19479, 8200), (19479, 106920), (134159, 106864), (19479, 74184), (19479, 74120), (19479, 106888), (134159, 74224), (3727, 123248), (66826, 144117), (3599, 90608), (3087, 24592), (4079, 24592), (4047, 24592), (3983, 24592), (3855, 24592), (3599, 24592), (36751, 24592), (68623, 24592), (134159, 24592), (17514, 177045), (20395, 8276), (20399, 8272), (83306, 176789), (83370, 143957), (19562, 176789), (20395, 12372), (17514, 176789), (83050, 176789), (18346, 143445), (17898, 209429), (20139, 41300)],
  [(20143, 41296), (19946, 209429), (20139, 45396), (7169, 25258), (20139, 106836), (20143, 106832), (150543, 106864), (150575, 74192), (22187, 108884), (20139, 110932), (134183, 8920), (20141, 106834), (150535, 8888), (134191, 25296), (1994, 143413), (1930, 143413), (1802, 143413), (1546, 143413), (5130, 141365), (134183, 25296), (20471, 8200), (34698, 143413), (66570, 143413)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 41 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 41
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 14 0

private def g_s2 : Graph := extend g_s1 7 0

private def g_s3 : Graph := extend g_s2 5 0

private def g_s4 : Graph := extend g_s3 1 0

private def g_s5 : Graph := extend g_s4 16 1

private def g_s6 : Graph := extend g_s5 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 39 (extend g_s6 17 1) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 39 _ sub' cert_0
  · exact good_sound (a := 3075) (b := 140284) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5123) (b := 142332) sub' (by decide)
  · exact good_sound (a := 3075) (b := 144380) sub' (by decide)
  · exact good_sound (a := 3075) (b := 140280) sub' (by decide)
  · exact good_sound (a := 3075) (b := 156664) sub' (by decide)
  · exact good_sound (a := 3075) (b := 173048) sub' (by decide)
  · exact good_sound (a := 3075) (b := 205816) sub' (by decide)
  · exact absurd rfl hne

private theorem node_5 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18092) (b := 110931) sub' (by decide)
  · exact good_sound (a := 18088) (b := 106838) sub' (by decide)
  · exact good_sound (a := 2032) (b := 28685) sub' (by decide)
  · exact good_sound (a := 2016) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1984) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1920) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1792) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1536) (b := 28685) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20140) (b := 110931) sub' (by decide)
  · exact good_sound (a := 22188) (b := 108883) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 18080) (b := 106838) sub' (by decide)
  · exact good_sound (a := 34688) (b := 28685) sub' (by decide)
  · exact good_sound (a := 66560) (b := 28685) sub' (by decide)
  · exact good_sound (a := 132096) (b := 28685) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18090) (b := 110933) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 3075) (b := 74236) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5123) (b := 76284) sub' (by decide)
  · exact good_sound (a := 3075) (b := 78332) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 90616) sub' (by decide)
  · exact good_sound (a := 3075) (b := 107000) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18090) (b := 242005) sub' (by decide)

private def g_s7 : Graph := extend g_s3 1 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 38 (extend g_s7 13 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 37 (extend g_s7 13 8) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 13 10

private def g_s9 : Graph := extend g_s8 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 35 (extend g_s9 16 3) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18090) (b := 110933) sub' (by decide)
  · exact good_sound (a := 3085) (b := 74226) sub' (by decide)
  · exact good_sound (a := 3083) (b := 74228) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_3
  · exact good_sound (a := 3087) (b := 74224) sub' (by decide)
  · exact good_sound (a := 3087) (b := 74224) sub' (by decide)
  · exact good_sound (a := 3087) (b := 74224) sub' (by decide)
  · exact good_sound (a := 3087) (b := 74224) sub' (by decide)
  · exact good_sound (a := 3087) (b := 74224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5131) (b := 76276) sub' (by decide)
  · exact good_sound (a := 3083) (b := 78324) sub' (by decide)
  · exact good_sound (a := 3087) (b := 74224) sub' (by decide)
  · exact good_sound (a := 3087) (b := 90608) sub' (by decide)
  · exact good_sound (a := 3087) (b := 106992) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18090) (b := 242005) sub' (by decide)

private def g_s10 : Graph := extend g_s8 3 2

private def g_s11 : Graph := extend g_s10 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 33 (extend g_s11 12 3) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1038) (b := 12337) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 33 _ sub' cert_4
  · exact good_sound (a := 1038) (b := 12337) sub' (by decide)
  · exact good_sound (a := 1038) (b := 12337) sub' (by decide)
  · exact good_sound (a := 1038) (b := 12529) sub' (by decide)
  · exact good_sound (a := 1038) (b := 12465) sub' (by decide)
  · exact good_sound (a := 1038) (b := 144177) sub' (by decide)
  · exact good_sound (a := 1038) (b := 143921) sub' (by decide)
  · exact good_sound (a := 7169) (b := 8204) sub' (by decide)
  · exact good_sound (a := 1038) (b := 14385) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1038) (b := 12337) sub' (by decide)
  · exact good_sound (a := 1038) (b := 28721) sub' (by decide)
  · exact good_sound (a := 1038) (b := 45233) sub' (by decide)
  · exact good_sound (a := 1038) (b := 209457) sub' (by decide)
  · exact good_sound (a := 1038) (b := 143409) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1036) (b := 12339) sub' (by decide)
  · exact good_sound (a := 1036) (b := 12339) sub' (by decide)
  · exact good_sound (a := 2032) (b := 8204) sub' (by decide)
  · exact good_sound (a := 2016) (b := 8204) sub' (by decide)
  · exact good_sound (a := 1984) (b := 12341) sub' (by decide)
  · exact good_sound (a := 1920) (b := 12341) sub' (by decide)
  · exact good_sound (a := 1792) (b := 12501) sub' (by decide)
  · exact good_sound (a := 1536) (b := 12501) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3084) (b := 12339) sub' (by decide)
  · exact good_sound (a := 5132) (b := 10291) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 18416) (b := 8204) sub' (by decide)
  · exact good_sound (a := 34560) (b := 12501) sub' (by decide)
  · exact good_sound (a := 66560) (b := 176981) sub' (by decide)
  · exact good_sound (a := 132096) (b := 12501) sub' (by decide)

private def g_s12 : Graph := extend g_s8 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 31 (extend g_s12 16 3) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1706) (b := 110933) sub' (by decide)
  · exact good_sound (a := 3117) (b := 74194) sub' (by decide)
  · exact good_sound (a := 3115) (b := 74196) sub' (by decide)
  · exact sound deg 3 31 _ sub' cert_5
  · exact good_sound (a := 3119) (b := 74192) sub' (by decide)
  · exact good_sound (a := 19471) (b := 74224) sub' (by decide)
  · exact good_sound (a := 3119) (b := 74192) sub' (by decide)
  · exact good_sound (a := 3119) (b := 74192) sub' (by decide)
  · exact good_sound (a := 3119) (b := 74192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5163) (b := 76244) sub' (by decide)
  · exact good_sound (a := 3115) (b := 78292) sub' (by decide)
  · exact good_sound (a := 3119) (b := 74192) sub' (by decide)
  · exact good_sound (a := 3119) (b := 90576) sub' (by decide)
  · exact good_sound (a := 3119) (b := 106960) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1706) (b := 242005) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 30 (extend g_s8 3 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact good_sound (a := 1034) (b := 12341) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 1994) (b := 12341) sub' (by decide)
  · exact good_sound (a := 1930) (b := 12341) sub' (by decide)
  · exact good_sound (a := 1802) (b := 12501) sub' (by decide)
  · exact good_sound (a := 1546) (b := 12501) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12341) sub' (by decide)
  · exact good_sound (a := 3082) (b := 176981) sub' (by decide)
  · exact good_sound (a := 5130) (b := 10453) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 34570) (b := 12501) sub' (by decide)
  · exact good_sound (a := 66570) (b := 176981) sub' (by decide)
  · exact good_sound (a := 132106) (b := 12501) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 29 (extend g_s7 13 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 28 (extend g_s7 13 16) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2042) (b := 12293) sub' (by decide)
  · exact good_sound (a := 3133) (b := 8194) sub' (by decide)
  · exact good_sound (a := 3131) (b := 8196) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2010) (b := 12325) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_1
  · exact good_sound (a := 34682) (b := 12421) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_2
  · exact good_sound (a := 67066) (b := 143877) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 5179) (b := 10244) sub' (by decide)
  · exact good_sound (a := 3131) (b := 12292) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2042) (b := 28677) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_7
  · exact sound deg 2 28 _ sub' cert_8
  · exact good_sound (a := 2042) (b := 143365) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 27 (extend g_s3 1 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2034) (b := 28685) sub' (by decide)
  · exact good_sound (a := 2018) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1986) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1922) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1794) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1538) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1026) (b := 12349) sub' (by decide)
  · exact good_sound (a := 3074) (b := 28685) sub' (by decide)
  · exact good_sound (a := 5122) (b := 26637) sub' (by decide)
  · exact node_7 deg sub'
  · exact sound deg 2 27 _ sub' cert_9
  · exact good_sound (a := 34690) (b := 28685) sub' (by decide)
  · exact good_sound (a := 66562) (b := 28685) sub' (by decide)
  · exact good_sound (a := 132098) (b := 28685) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 17450) (b := 12501) sub' (by decide)
  · exact good_sound (a := 19467) (b := 8244) sub' (by decide)
  · exact good_sound (a := 17450) (b := 12501) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8240) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18218) (b := 12501) sub' (by decide)
  · exact good_sound (a := 17962) (b := 12501) sub' (by decide)
  · exact good_sound (a := 17450) (b := 12501) sub' (by decide)
  · exact good_sound (a := 19498) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19467) (b := 12340) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8240) sub' (by decide)
  · exact good_sound (a := 17450) (b := 176981) sub' (by decide)
  · exact good_sound (a := 50986) (b := 12501) sub' (by decide)
  · exact good_sound (a := 82986) (b := 176981) sub' (by decide)
  · exact good_sound (a := 148522) (b := 12501) sub' (by decide)

private def g_s13 : Graph := extend g_s1 7 17

private def g_s14 : Graph := extend g_s13 1 0

private def g_s15 : Graph := extend g_s14 9 1

private def g_s16 : Graph := extend g_s15 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 25 (extend g_s16 16 1) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18090) (b := 110933) sub' (by decide)
  · exact sound deg 3 25 _ sub' cert_10
  · exact good_sound (a := 3075) (b := 74236) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5123) (b := 76284) sub' (by decide)
  · exact good_sound (a := 3075) (b := 78332) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74232) sub' (by decide)
  · exact good_sound (a := 3075) (b := 90616) sub' (by decide)
  · exact good_sound (a := 3075) (b := 107000) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18090) (b := 242005) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 148652) (b := 45907) sub' (by decide)
  · exact good_sound (a := 148648) (b := 41814) sub' (by decide)
  · exact good_sound (a := 2032) (b := 28685) sub' (by decide)
  · exact good_sound (a := 2016) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1984) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1920) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1792) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1536) (b := 28685) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 150700) (b := 45907) sub' (by decide)
  · exact good_sound (a := 152748) (b := 43859) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 148640) (b := 41814) sub' (by decide)
  · exact good_sound (a := 34688) (b := 28685) sub' (by decide)
  · exact good_sound (a := 66560) (b := 28685) sub' (by decide)
  · exact good_sound (a := 132096) (b := 28685) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 148650) (b := 45909) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 3075) (b := 9212) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5123) (b := 11260) sub' (by decide)
  · exact good_sound (a := 3075) (b := 13308) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 3075) (b := 25592) sub' (by decide)
  · exact good_sound (a := 3075) (b := 41976) sub' (by decide)
  · exact good_sound (a := 3075) (b := 74744) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s17 : Graph := extend g_s13 1 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 23 (extend g_s17 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 21 (extend g_s17 9 14) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 148650) (b := 45909) sub' (by decide)
  · exact good_sound (a := 19469) (b := 8882) sub' (by decide)
  · exact good_sound (a := 19467) (b := 8884) sub' (by decide)
  · exact sound deg 3 23 _ sub' cert_11
  · exact good_sound (a := 19471) (b := 8880) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8880) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8944) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8880) sub' (by decide)
  · exact good_sound (a := 19471) (b := 41808) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 21515) (b := 10932) sub' (by decide)
  · exact good_sound (a := 19467) (b := 12980) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8880) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_12
  · exact good_sound (a := 19471) (b := 41712) sub' (by decide)
  · exact good_sound (a := 19471) (b := 107344) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 20 (extend g_s13 1 14) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_14 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2034) (b := 28685) sub' (by decide)
  · exact good_sound (a := 2018) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1986) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1922) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1794) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1538) (b := 28685) sub' (by decide)
  · exact good_sound (a := 1026) (b := 144381) sub' (by decide)
  · exact good_sound (a := 3074) (b := 28685) sub' (by decide)
  · exact good_sound (a := 5122) (b := 26637) sub' (by decide)
  · exact node_17 deg sub'
  · exact sound deg 2 20 _ sub' cert_13
  · exact good_sound (a := 34690) (b := 28685) sub' (by decide)
  · exact good_sound (a := 66562) (b := 28685) sub' (by decide)
  · exact good_sound (a := 132098) (b := 28685) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19467) (b := 8372) sub' (by decide)
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8368) sub' (by decide)
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19626) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19467) (b := 12468) sub' (by decide)
  · exact good_sound (a := 19471) (b := 8368) sub' (by decide)
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19471) (b := 41200) sub' (by decide)
  · exact good_sound (a := 83114) (b := 176981) sub' (by decide)
  · exact node_13 deg sub'

private def g_s18 : Graph := extend g_0 14 2

private def g_s19 : Graph := extend g_s18 1 13

private def g_s20 : Graph := extend g_s19 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 18 (extend g_s20 16 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 16 (extend g_s20 16 14) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18090) (b := 110933) sub' (by decide)
  · exact good_sound (a := 19469) (b := 106834) sub' (by decide)
  · exact good_sound (a := 20139) (b := 106836) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_14
  · exact good_sound (a := 19471) (b := 106832) sub' (by decide)
  · exact good_sound (a := 19471) (b := 106864) sub' (by decide)
  · exact good_sound (a := 19471) (b := 106832) sub' (by decide)
  · exact good_sound (a := 19471) (b := 74224) sub' (by decide)
  · exact good_sound (a := 19471) (b := 106832) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22187) (b := 108884) sub' (by decide)
  · exact good_sound (a := 20139) (b := 110932) sub' (by decide)
  · exact good_sound (a := 19471) (b := 106832) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_15
  · exact good_sound (a := 19471) (b := 106832) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18090) (b := 242005) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17420) (b := 144051) sub' (by decide)
  · exact good_sound (a := 17420) (b := 144051) sub' (by decide)
  · exact good_sound (a := 2032) (b := 24588) sub' (by decide)
  · exact good_sound (a := 2016) (b := 24588) sub' (by decide)
  · exact good_sound (a := 1984) (b := 24588) sub' (by decide)
  · exact good_sound (a := 1920) (b := 24588) sub' (by decide)
  · exact good_sound (a := 1792) (b := 24588) sub' (by decide)
  · exact good_sound (a := 1536) (b := 24588) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 19468) (b := 144051) sub' (by decide)
  · exact good_sound (a := 21516) (b := 142003) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 17420) (b := 144051) sub' (by decide)
  · exact good_sound (a := 34688) (b := 24588) sub' (by decide)
  · exact good_sound (a := 66560) (b := 24588) sub' (by decide)
  · exact good_sound (a := 132096) (b := 24588) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 15 (extend g_s18 1 14) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3075) (b := 24588) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4083) (b := 24588) sub' (by decide)
  · exact good_sound (a := 4067) (b := 24588) sub' (by decide)
  · exact good_sound (a := 4035) (b := 24588) sub' (by decide)
  · exact good_sound (a := 3971) (b := 24588) sub' (by decide)
  · exact good_sound (a := 3843) (b := 24588) sub' (by decide)
  · exact good_sound (a := 3587) (b := 24588) sub' (by decide)
  · exact good_sound (a := 3075) (b := 24588) sub' (by decide)
  · exact good_sound (a := 3075) (b := 24588) sub' (by decide)
  · exact good_sound (a := 7171) (b := 24588) sub' (by decide)
  · exact node_19 deg sub'
  · exact sound deg 2 15 _ sub' cert_16
  · exact good_sound (a := 36739) (b := 24588) sub' (by decide)
  · exact good_sound (a := 68611) (b := 24588) sub' (by decide)
  · exact good_sound (a := 134147) (b := 24588) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 14 (extend g_0 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 13 (extend g_0 14 9) = true := by
  decide +kernel

private def g_s21 : Graph := extend g_0 14 13

private def g_s22 : Graph := extend g_s21 2 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 12 (extend g_s22 4 8) = true := by
  decide +kernel

private def g_s23 : Graph := extend g_s22 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 11 (extend g_s23 16 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 10 (extend g_s23 16 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 9 (extend g_s23 16 14) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18090) (b := 110933) sub' (by decide)
  · exact good_sound (a := 20133) (b := 106842) sub' (by decide)
  · exact good_sound (a := 20139) (b := 106836) sub' (by decide)
  · exact good_sound (a := 20135) (b := 106840) sub' (by decide)
  · exact good_sound (a := 20143) (b := 106832) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_20
  · exact good_sound (a := 20143) (b := 106832) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_21
  · exact good_sound (a := 20143) (b := 106832) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22187) (b := 108884) sub' (by decide)
  · exact good_sound (a := 20139) (b := 110932) sub' (by decide)
  · exact good_sound (a := 20143) (b := 106832) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_22
  · exact good_sound (a := 20143) (b := 106832) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18090) (b := 242005) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 8 (extend g_s22 4 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 7 (extend g_s22 4 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 6 (extend g_s22 4 16) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18410) (b := 12309) sub' (by decide)
  · exact good_sound (a := 20453) (b := 8218) sub' (by decide)
  · exact good_sound (a := 20459) (b := 8212) sub' (by decide)
  · exact good_sound (a := 20455) (b := 8216) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 116074) (b := 144021) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_19
  · exact good_sound (a := 83434) (b := 143893) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 22507) (b := 10260) sub' (by decide)
  · exact good_sound (a := 20459) (b := 12308) sub' (by decide)
  · exact good_sound (a := 20463) (b := 8208) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_23
  · exact sound deg 2 7 _ sub' cert_24
  · exact sound deg 2 6 _ sub' cert_25
  · exact good_sound (a := 18410) (b := 143381) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 24584) sub' (by decide)
  · exact good_sound (a := 3079) (b := 24584) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4087) (b := 24584) sub' (by decide)
  · exact good_sound (a := 4071) (b := 24584) sub' (by decide)
  · exact good_sound (a := 4039) (b := 24584) sub' (by decide)
  · exact good_sound (a := 3975) (b := 24584) sub' (by decide)
  · exact good_sound (a := 3847) (b := 24584) sub' (by decide)
  · exact good_sound (a := 3591) (b := 24584) sub' (by decide)
  · exact good_sound (a := 3079) (b := 24584) sub' (by decide)
  · exact good_sound (a := 3079) (b := 24584) sub' (by decide)
  · exact good_sound (a := 7175) (b := 24584) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_22 deg sub'
  · exact good_sound (a := 36743) (b := 24584) sub' (by decide)
  · exact good_sound (a := 68615) (b := 24584) sub' (by decide)
  · exact good_sound (a := 134151) (b := 24584) sub' (by decide)

private def g_s24 : Graph := extend g_0 14 17

private def g_s25 : Graph := extend g_s24 7 17

private def g_s26 : Graph := extend g_s25 5 17

private def g_s27 : Graph := extend g_s26 9 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 5 (extend g_s27 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 4 (extend g_s27 2 9) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 9210) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_26
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 101717) (b := 25258) sub' (by decide)
  · exact good_sound (a := 134181) (b := 8922) sub' (by decide)
  · exact good_sound (a := 101701) (b := 25258) sub' (by decide)
  · exact good_sound (a := 134277) (b := 41818) sub' (by decide)
  · exact good_sound (a := 68869) (b := 25258) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_27
  · exact good_sound (a := 3077) (b := 9210) sub' (by decide)
  · exact good_sound (a := 3077) (b := 9210) sub' (by decide)
  · exact good_sound (a := 7173) (b := 25258) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 150533) (b := 8890) sub' (by decide)
  · exact good_sound (a := 101637) (b := 25258) sub' (by decide)
  · exact good_sound (a := 68613) (b := 25258) sub' (by decide)
  · exact good_sound (a := 134149) (b := 25258) sub' (by decide)

private def g_s28 : Graph := extend g_s26 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 3 2 (extend g_s28 1 13) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2034) (b := 159757) sub' (by decide)
  · exact good_sound (a := 2018) (b := 159757) sub' (by decide)
  · exact good_sound (a := 1986) (b := 159757) sub' (by decide)
  · exact good_sound (a := 1922) (b := 159757) sub' (by decide)
  · exact good_sound (a := 1794) (b := 159757) sub' (by decide)
  · exact good_sound (a := 1538) (b := 159757) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 3075) (b := 9208) sub' (by decide)
  · exact good_sound (a := 5122) (b := 157709) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_28
  · exact good_sound (a := 150531) (b := 8888) sub' (by decide)
  · exact good_sound (a := 34690) (b := 159757) sub' (by decide)
  · exact good_sound (a := 66562) (b := 159757) sub' (by decide)
  · exact good_sound (a := 134147) (b := 25256) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 3 0 (extend g_s26 9 14) = true := by
  decide +kernel

private theorem node_26 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 148490) (b := 12981) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 150539) (b := 8884) sub' (by decide)
  · exact node_28 deg sub'
  · exact good_sound (a := 150543) (b := 8880) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8880) sub' (by decide)
  · exact good_sound (a := 150575) (b := 8912) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8880) sub' (by decide)
  · exact good_sound (a := 150703) (b := 41808) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 152587) (b := 10932) sub' (by decide)
  · exact good_sound (a := 150539) (b := 12980) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8880) sub' (by decide)
  · exact sound deg 3 0 _ sub' cert_29
  · exact good_sound (a := 150575) (b := 41680) sub' (by decide)
  · exact good_sound (a := 150703) (b := 107344) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_25 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 148490) (b := 12341) sub' (by decide)
  · exact good_sound (a := 17450) (b := 144341) sub' (by decide)
  · exact good_sound (a := 150539) (b := 8244) sub' (by decide)
  · exact good_sound (a := 17450) (b := 144341) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8240) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18218) (b := 143573) sub' (by decide)
  · exact good_sound (a := 17962) (b := 143573) sub' (by decide)
  · exact good_sound (a := 17450) (b := 144341) sub' (by decide)
  · exact good_sound (a := 19498) (b := 143573) sub' (by decide)
  · exact good_sound (a := 150539) (b := 12340) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8240) sub' (by decide)
  · exact good_sound (a := 17450) (b := 143573) sub' (by decide)
  · exact good_sound (a := 50986) (b := 143573) sub' (by decide)
  · exact good_sound (a := 82986) (b := 143573) sub' (by decide)
  · exact node_26 deg sub'

private theorem node_24 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 148490) (b := 12469) sub' (by decide)
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 150539) (b := 8372) sub' (by decide)
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8368) sub' (by decide)
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 19626) (b := 176981) sub' (by decide)
  · exact good_sound (a := 150539) (b := 12468) sub' (by decide)
  · exact good_sound (a := 150543) (b := 8368) sub' (by decide)
  · exact good_sound (a := 17578) (b := 176981) sub' (by decide)
  · exact good_sound (a := 150543) (b := 41200) sub' (by decide)
  · exact good_sound (a := 83114) (b := 176981) sub' (by decide)
  · exact node_25 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 17418) (b := 144053) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 17418) (b := 144053) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 116042) (b := 144053) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_17
  · exact good_sound (a := 83210) (b := 144053) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_18
  · exact good_sound (a := 17418) (b := 144053) sub' (by decide)
  · exact good_sound (a := 19466) (b := 144053) sub' (by decide)
  · exact good_sound (a := 21514) (b := 142005) sub' (by decide)
  · exact node_21 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 115978) (b := 144053) sub' (by decide)
  · exact good_sound (a := 82954) (b := 144053) sub' (by decide)
  · exact node_24 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29381

theorem PEqualNP.Outside.L_lib_29381 :
  let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [0, 1], [1, 2, 12], [1, 2], [3, 4], [4, 5], [7, 8], [9, 10], [0, 10]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29381.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
