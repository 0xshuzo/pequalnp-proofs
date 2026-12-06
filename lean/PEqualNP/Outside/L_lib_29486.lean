import Mathlib

namespace PEqualNP.Outside.L_lib_29486

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 19], [7, 20], [8, 9], [9, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(13, [214, 214, 0, 0, 215, 216, 217, 218, 1, 214, 230, 214, 231, 0, 232, 301, 234, 235, 236, 237, 238, 239]), (7, [219, 299, 53, 289, 289, 289, 289, 0, 0, 0, 290, 221, 222, 300, 224, 225, 226, 289, 227, 228, 229, 203]), (1, [292, 0, 0, 292, 292, 292, 292, 292, 292, 205, 205, 292, 206, 0, 293, 294, 209, 292, 210, 211, 212, 213]), (7, [35, 190, 191, 289, 289, 289, 289, 0, 0, 0, 290, 194, 195, 196, 197, 198, 199, 289, 200, 201, 202, 203]), (13, [120, 174, 0, 0, 175, 176, 177, 178, 179, 174, 174, 180, 181, 0, 182, 286, 184, 185, 186, 187, 188, 189]), (13, [214, 214, 0, 0, 215, 297, 217, 298, 6, 214, 230, 214, 231, 0, 232, 301, 302, 235, 236, 303, 238, 239]), (7, [219, 299, 53, 289, 289, 289, 289, 0, 0, 0, 290, 221, 222, 300, 224, 225, 226, 289, 227, 228, 229, 291]), (1, [292, 0, 0, 292, 292, 292, 292, 292, 292, 205, 205, 292, 206, 0, 293, 294, 295, 292, 210, 296, 212, 213]), (7, [35, 190, 191, 289, 289, 289, 289, 0, 0, 0, 290, 194, 195, 196, 197, 198, 199, 289, 200, 201, 202, 291]), (13, [120, 174, 0, 0, 175, 284, 177, 285, 179, 174, 174, 180, 181, 0, 182, 286, 287, 185, 186, 288, 188, 189]), (6, [162, 273, 162, 274, 274, 274, 0, 0, 275, 162, 276, 277, 162, 278, 279, 162, 280, 274, 281, 282, 0, 283]), (1, [261, 0, 0, 262, 263, 262, 264, 262, 265, 261, 266, 261, 267, 0, 256, 268, 258, 269, 270, 260, 271, 272]), (1, [13, 0, 0, 254, 254, 254, 254, 254, 127, 128, 128, 255, 129, 0, 256, 257, 258, 254, 259, 260, 135, 136]), (10, [0, 0, 126, 240, 241, 240, 242, 240, 243, 244, 0, 245, 246, 126, 126, 247, 248, 249, 250, 251, 252, 253]), (13, [214, 214, 0, 0, 215, 216, 217, 218, 15, 214, 230, 214, 231, 0, 232, 233, 234, 235, 236, 237, 238, 239]), (7, [219, 220, 53, 192, 192, 192, 192, 0, 0, 0, 193, 221, 222, 223, 224, 225, 226, 192, 227, 228, 229, 203]), (1, [204, 0, 0, 204, 204, 204, 204, 204, 204, 205, 205, 204, 206, 0, 207, 208, 209, 204, 210, 211, 212, 213]), (7, [35, 190, 191, 192, 192, 192, 192, 0, 0, 0, 193, 194, 195, 196, 197, 198, 199, 192, 200, 201, 202, 203]), (13, [120, 174, 0, 0, 175, 176, 177, 178, 179, 174, 174, 180, 181, 0, 182, 183, 184, 185, 186, 187, 188, 189]), (6, [162, 163, 162, 164, 164, 164, 0, 0, 165, 162, 166, 167, 162, 168, 169, 162, 170, 164, 171, 172, 0, 173]), (13, [48, 48, 0, 0, 153, 154, 51, 155, 53, 48, 54, 48, 55, 0, 156, 157, 158, 159, 160, 161, 62, 63]), (12, [68, 0, 0, 143, 144, 145, 72, 73, 74, 68, 75, 68, 0, 146, 147, 148, 149, 150, 151, 152, 83, 84]), (10, [0, 0, 119, 120, 121, 122, 34, 123, 35, 36, 0, 124, 125, 23, 137, 138, 139, 140, 141, 142, 46, 47]), (1, [126, 0, 0, 126, 126, 126, 126, 126, 127, 128, 128, 126, 129, 0, 130, 131, 132, 126, 133, 134, 135, 136]), (20, [99, 109, 99, 110, 110, 110, 110, 0, 0, 99, 111, 112, 99, 113, 114, 99, 115, 110, 116, 117, 0, 118]), (20, [99, 100, 99, 101, 101, 101, 101, 0, 0, 99, 102, 103, 99, 104, 105, 99, 106, 101, 99, 107, 0, 108]), (18, [85, 86, 85, 87, 85, 0, 0, 88, 89, 85, 90, 91, 85, 92, 93, 85, 94, 95, 0, 96, 97, 98]), (12, [68, 0, 0, 69, 70, 71, 72, 73, 74, 68, 75, 68, 0, 76, 77, 78, 79, 80, 81, 82, 83, 84]), (13, [48, 48, 0, 0, 49, 64, 51, 65, 53, 48, 54, 48, 55, 0, 56, 57, 66, 59, 60, 67, 62, 63]), (13, [48, 48, 0, 0, 49, 50, 51, 52, 53, 48, 54, 48, 55, 0, 56, 57, 58, 59, 60, 61, 62, 63]), (10, [0, 0, 31, 32, 33, 32, 34, 32, 35, 36, 0, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47])]]

def leaves : List (List (Nat × Nat)) := [
  [(600235, 1345364), (2229752, 35335), (608431, 1312592), (673983, 1050432), (149759, 1792), (149759, 1536), (602283, 1347412), (600235, 1349460), (2237944, 35335), (2246136, 35335), (608431, 1345360), (2295288, 35335), (805055, 1181504), (673983, 1312576), (2754040, 35335), (149759, 1050368), (149759, 2098688), (147708, 10755), (606380, 1321811), (3294556, 537251), (671932, 1059651), (3294588, 12931), (147708, 11011), (147708, 11779), (147708, 14851), (622764, 1338195), (147708, 43523), (3294556, 602787), (803004, 1190723), (671932, 1321795), (3294588, 537219), (147708, 1059587)],
  [(147708, 2107907), (3296604, 537251), (3296636, 12931), (3296604, 602787), (3296636, 537219), (147708, 6657), (2233848, 35335), (606380, 1317713), (3294558, 529057), (671932, 1055553), (3294590, 4737), (147708, 6913), (147708, 7681), (2242040, 35335), (2250232, 35335), (606380, 1350481), (3294558, 594593), (803004, 1186625), (671932, 1317697), (3294590, 529025), (147708, 1055489), (147708, 2103809), (2172394, 299541), (401434, 1086277), (393240, 1086277), (3220842, 299669), (2499866, 37573), (402458, 1086277), (403482, 1086277), (401432, 1086277), (409624, 1086277), (458776, 1086277)],
  [(2172394, 430613), (3220842, 823957), (3548442, 37573), (2499610, 1086277), (2696618, 1348181), (1187962, 37637), (1179768, 37637), (1188986, 37637), (1190010, 37637), (1187960, 37637), (1196152, 37637), (1245304, 37637), (1704056, 37637), (3286138, 37637), (1187962, 38405), (1179768, 38405), (1123434, 299797), (1190010, 38405), (1187960, 38405), (1196152, 38405), (1245304, 38405), (1441912, 38405), (1704056, 38405), (3220586, 299797), (2246140, 12803), (2229752, 12803), (84207, 263696), (3295583, 525984), (3295615, 1664), (2248188, 12803), (149759, 5632), (133371, 58884)],
  [(149757, 1794), (149757, 1538), (149757, 5634), (149755, 42500), (149757, 34306), (3295581, 591522), (149757, 263682), (3295613, 525954), (149757, 1050370), (149757, 2098690), (2246136, 12803), (149759, 34304), (3295583, 591520), (84207, 394752), (149759, 263680), (3295615, 525952), (2234873, 34310), (82156, 269841), (410654, 1053537), (2243065, 34310), (2251257, 34310), (147708, 40449), (410654, 1119073), (82156, 400897), (147708, 269825), (410654, 1577793), (82156, 273939), (3293532, 535203), (3293564, 10883), (98540, 290323), (147708, 44547), (3293532, 600739)],
  [(82156, 404995), (147708, 273923), (3293564, 535171), (2696618, 299605), (139386, 36357), (131192, 52743), (2172266, 1348245), (74858, 1348373), (141434, 38405), (139384, 38405), (147576, 38405), (196728, 38405), (393336, 38405), (655480, 38405), (2172010, 1348373), (150013, 9730), (84461, 2369042), (1198429, 534178), (674237, 3155522), (1198461, 9858), (3277944, 13059), (152061, 11778), (150013, 13826), (100845, 2385426), (150013, 42498), (1198429, 599714), (84461, 2500098), (150013, 2369026), (1198461, 534146), (150013, 3155458), (150013, 2106882), (147710, 1792)],
  [(147708, 1792), (131320, 52743), (74986, 2396693), (149758, 1792), (151806, 1792), (139512, 1792), (147704, 1792), (164088, 1792), (196856, 1792), (393464, 1792), (655608, 1792), (1179896, 1792), (2696362, 1348437), (133627, 58884), (150013, 1538), (150013, 5634), (150011, 42500), (150013, 34306), (1198429, 591522), (150013, 2360834), (1198461, 525954), (150013, 3147266), (150013, 2098690), (147964, 10755), (82412, 2370067), (1196380, 535203), (672188, 3156547), (1196412, 10883), (149757, 9986), (139514, 36357), (149756, 13059), (151804, 11011)],
  [(139512, 38405), (147704, 11011), (164088, 11011), (196856, 11011), (393464, 11011), (655608, 11011), (1179896, 11011), (147964, 11779), (147964, 14851), (98796, 2386451), (147964, 44547), (1196380, 600739), (82412, 2501123), (147964, 2370051), (1196412, 535171), (147964, 3156483), (147964, 2107907), (2229752, 61957), (592043, 1312592), (657595, 1050432), (133371, 1792), (133371, 1536), (135419, 60932), (133371, 62980), (133371, 42500), (2295288, 45573), (788667, 1181504), (657595, 1312576), (2754040, 45573), (133371, 1050368), (133371, 2098688), (2229754, 61957)],
  [(2231802, 45573), (2246138, 45573), (608429, 1345362), (2295290, 45573), (673981, 1312578), (2754042, 45573), (147708, 2563), (2229754, 45573), (606380, 1313619), (671932, 1051459), (147708, 2819), (147708, 3587), (147708, 6659), (606380, 1346387), (803004, 1182531), (671932, 1313603), (147708, 1051395), (147708, 2099715), (139386, 1084037), (131192, 1100423), (2237818, 1086085), (140410, 1086213), (141434, 1086213), (139384, 1086213), (147576, 1086213), (196728, 1086213), (393336, 1086213), (655480, 1086213), (2237562, 1086213), (149853, 534178), (149885, 9858), (150013, 2139650)],
  [(149853, 599714), (149885, 534146), (131320, 2148871), (140538, 2134533), (2696362, 299861), (133627, 2156036), (150011, 2139652), (150013, 2131458), (149853, 591522), (149885, 525954), (147804, 535203), (147836, 10883), (139514, 2132485), (139512, 2134533), (147964, 2140675), (147804, 600739), (147836, 535171)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 31 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 31
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 15 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 30 (extend g_s1 7 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 29 (extend g_s2 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 28 (extend g_s2 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 27 (extend g_s2 10 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 29 _ sub' cert_1
  · exact good_sound (a := 2229752) (b := 35335) sub' (by decide)
  · exact good_sound (a := 606380) (b := 1312592) sub' (by decide)
  · exact good_sound (a := 2229752) (b := 35335) sub' (by decide)
  · exact good_sound (a := 671932) (b := 1050432) sub' (by decide)
  · exact good_sound (a := 2229752) (b := 35335) sub' (by decide)
  · exact good_sound (a := 147708) (b := 1792) sub' (by decide)
  · exact good_sound (a := 147708) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 28 _ sub' cert_2
  · exact sound deg 2 27 _ sub' cert_3
  · exact good_sound (a := 2237944) (b := 35335) sub' (by decide)
  · exact good_sound (a := 2246136) (b := 35335) sub' (by decide)
  · exact good_sound (a := 606380) (b := 1345360) sub' (by decide)
  · exact good_sound (a := 2295288) (b := 35335) sub' (by decide)
  · exact good_sound (a := 803004) (b := 1181504) sub' (by decide)
  · exact good_sound (a := 671932) (b := 1312576) sub' (by decide)
  · exact good_sound (a := 2754040) (b := 35335) sub' (by decide)
  · exact good_sound (a := 147708) (b := 1050368) sub' (by decide)
  · exact good_sound (a := 147708) (b := 2098688) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 30 _ sub' cert_0
  · exact good_sound (a := 598186) (b := 1346389) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 131320) (b := 51719) sub' (by decide)
  · exact good_sound (a := 131320) (b := 51719) sub' (by decide)
  · exact good_sound (a := 131320) (b := 51719) sub' (by decide)
  · exact good_sound (a := 131320) (b := 51719) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 599210) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 600234) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 602282) (b := 1346389) sub' (by decide)
  · exact good_sound (a := 598184) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 606376) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 622760) (b := 1332053) sub' (by decide)
  · exact good_sound (a := 589992) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 131320) (b := 51719) sub' (by decide)
  · exact good_sound (a := 852136) (b := 1217365) sub' (by decide)
  · exact good_sound (a := 589992) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 1179896) (b := 35335) sub' (by decide)
  · exact good_sound (a := 2696362) (b := 1348437) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 26 (extend g_0 15 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_0 15 8) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 15 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 24 (extend g_s3 18 8) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 18 10

private def g_s5 : Graph := extend g_s4 7 0

private def g_s6 : Graph := extend g_s5 12 10

private def g_s7 : Graph := extend g_s6 9 3

private def g_s8 : Graph := extend g_s7 21 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 22 (extend g_s8 13 0) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 22 _ sub' cert_7
  · exact good_sound (a := 149757) (b := 9730) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 84205) (b := 271890) sub' (by decide)
  · exact good_sound (a := 3295581) (b := 534178) sub' (by decide)
  · exact good_sound (a := 673981) (b := 1058626) sub' (by decide)
  · exact good_sound (a := 3295613) (b := 9858) sub' (by decide)
  · exact good_sound (a := 149757) (b := 9986) sub' (by decide)
  · exact good_sound (a := 149757) (b := 9730) sub' (by decide)
  · exact good_sound (a := 149757) (b := 9730) sub' (by decide)
  · exact good_sound (a := 151805) (b := 11778) sub' (by decide)
  · exact good_sound (a := 149757) (b := 13826) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 100589) (b := 288274) sub' (by decide)
  · exact good_sound (a := 149757) (b := 42498) sub' (by decide)
  · exact good_sound (a := 3295581) (b := 599714) sub' (by decide)
  · exact good_sound (a := 84205) (b := 402946) sub' (by decide)
  · exact good_sound (a := 149757) (b := 271874) sub' (by decide)
  · exact good_sound (a := 3295613) (b := 534146) sub' (by decide)
  · exact good_sound (a := 149757) (b := 1058562) sub' (by decide)
  · exact good_sound (a := 149757) (b := 2106882) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 2245118) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2245116) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 5633) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2247166) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2241018) (b := 36357) sub' (by decide)
  · exact good_sound (a := 2236920) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2245112) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2261496) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2294264) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2490872) (b := 5633) sub' (by decide)
  · exact good_sound (a := 2753016) (b := 5633) sub' (by decide)
  · exact good_sound (a := 3277304) (b := 5633) sub' (by decide)
  · exact absurd rfl hne

private theorem node_6 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 597161) (b := 1344342) sub' (by decide)
  · exact good_sound (a := 600235) (b := 1344340) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 608431) (b := 1311568) sub' (by decide)
  · exact good_sound (a := 412703) (b := 1049440) sub' (by decide)
  · exact good_sound (a := 673983) (b := 1049408) sub' (by decide)
  · exact good_sound (a := 3296639) (b := 640) sub' (by decide)
  · exact good_sound (a := 149759) (b := 768) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 602283) (b := 1346388) sub' (by decide)
  · exact good_sound (a := 600235) (b := 1348436) sub' (by decide)
  · exact good_sound (a := 597161) (b := 1352532) sub' (by decide)
  · exact good_sound (a := 624815) (b := 1327952) sub' (by decide)
  · exact good_sound (a := 608431) (b := 1344336) sub' (by decide)
  · exact good_sound (a := 412703) (b := 1114976) sub' (by decide)
  · exact good_sound (a := 805055) (b := 1180480) sub' (by decide)
  · exact good_sound (a := 673983) (b := 1311552) sub' (by decide)
  · exact good_sound (a := 412703) (b := 1573696) sub' (by decide)
  · exact good_sound (a := 149759) (b := 1049344) sub' (by decide)
  · exact good_sound (a := 149759) (b := 2097664) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2246142) (b := 4609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 137465) (b := 34310) sub' (by decide)
  · exact good_sound (a := 137465) (b := 34310) sub' (by decide)
  · exact good_sound (a := 410654) (b := 1053537) sub' (by decide)
  · exact good_sound (a := 410654) (b := 1053505) sub' (by decide)
  · exact good_sound (a := 3294590) (b := 4737) sub' (by decide)
  · exact good_sound (a := 410654) (b := 4865) sub' (by decide)
  · exact good_sound (a := 2246142) (b := 4609) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2246142) (b := 6657) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 145657) (b := 34310) sub' (by decide)
  · exact good_sound (a := 153849) (b := 34310) sub' (by decide)
  · exact good_sound (a := 104681) (b := 280086) sub' (by decide)
  · exact good_sound (a := 410654) (b := 1119073) sub' (by decide)
  · exact good_sound (a := 279582) (b := 1184609) sub' (by decide)
  · exact good_sound (a := 3294558) (b := 791201) sub' (by decide)
  · exact good_sound (a := 410654) (b := 1577793) sub' (by decide)
  · exact good_sound (a := 410654) (b := 1053441) sub' (by decide)
  · exact good_sound (a := 410654) (b := 2101761) sub' (by decide)

private def g_s9 : Graph := extend g_s4 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 21 (extend g_s9 21 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 20 (extend g_s9 21 2) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 21 _ sub' cert_8
  · exact good_sound (a := 2236922) (b := 36357) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_9
  · exact good_sound (a := 2228728) (b := 36359) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 36359) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 36359) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 36359) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 36359) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 36359) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2238970) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2241018) (b := 36357) sub' (by decide)
  · exact good_sound (a := 2236920) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2245112) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2195944) (b := 284181) sub' (by decide)
  · exact good_sound (a := 2294264) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2228728) (b := 36359) sub' (by decide)
  · exact good_sound (a := 2490872) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2753016) (b := 38405) sub' (by decide)
  · exact good_sound (a := 3277304) (b := 38405) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 139514) (b := 36357) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 131320) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131320) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131320) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131320) (b := 52743) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 599210) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 141562) (b := 38405) sub' (by decide)
  · exact good_sound (a := 143610) (b := 36357) sub' (by decide)
  · exact good_sound (a := 139512) (b := 38405) sub' (by decide)
  · exact good_sound (a := 147704) (b := 38405) sub' (by decide)
  · exact good_sound (a := 98536) (b := 284181) sub' (by decide)
  · exact good_sound (a := 196856) (b := 38405) sub' (by decide)
  · exact good_sound (a := 131320) (b := 52743) sub' (by decide)
  · exact good_sound (a := 393464) (b := 38405) sub' (by decide)
  · exact good_sound (a := 655608) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1179896) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2696362) (b := 1348437) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 19 (extend g_s3 18 20) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s3 18 21

private def g_s11 : Graph := extend g_s10 20 21

private def g_s12 : Graph := extend g_s11 8 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 18 (extend g_s12 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 17 (extend g_s12 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 16 (extend g_s12 10 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141819) (b := 34308) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_11
  · exact good_sound (a := 84463) (b := 2360848) sub' (by decide)
  · exact good_sound (a := 1198431) (b := 525984) sub' (by decide)
  · exact good_sound (a := 674239) (b := 3147328) sub' (by decide)
  · exact good_sound (a := 1198463) (b := 1664) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_12
  · exact good_sound (a := 150015) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 143867) (b := 36356) sub' (by decide)
  · exact good_sound (a := 141819) (b := 38404) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_13
  · exact good_sound (a := 141819) (b := 50688) sub' (by decide)
  · exact good_sound (a := 150015) (b := 34304) sub' (by decide)
  · exact good_sound (a := 1198431) (b := 591520) sub' (by decide)
  · exact good_sound (a := 84463) (b := 2491904) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2360832) sub' (by decide)
  · exact good_sound (a := 1198463) (b := 525952) sub' (by decide)
  · exact good_sound (a := 150015) (b := 3147264) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2098688) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 14 (extend g_s11 8 2) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_12 deg sub'
  · exact good_sound (a := 139770) (b := 36357) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_14
  · exact good_sound (a := 131576) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131576) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131576) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131576) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131576) (b := 52743) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 75242) (b := 2396693) sub' (by decide)
  · exact good_sound (a := 141818) (b := 38405) sub' (by decide)
  · exact good_sound (a := 143866) (b := 36357) sub' (by decide)
  · exact good_sound (a := 139768) (b := 52743) sub' (by decide)
  · exact good_sound (a := 147960) (b := 36359) sub' (by decide)
  · exact good_sound (a := 98792) (b := 2378263) sub' (by decide)
  · exact good_sound (a := 197112) (b := 52743) sub' (by decide)
  · exact good_sound (a := 131576) (b := 52743) sub' (by decide)
  · exact good_sound (a := 393720) (b := 52743) sub' (by decide)
  · exact good_sound (a := 655864) (b := 52743) sub' (by decide)
  · exact good_sound (a := 1180152) (b := 52743) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_10 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1187962) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 38405) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1123434) (b := 2396693) sub' (by decide)
  · exact good_sound (a := 1190010) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1187960) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1196152) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1245304) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1441912) (b := 38405) sub' (by decide)
  · exact good_sound (a := 1704056) (b := 38405) sub' (by decide)
  · exact absurd rfl hne
  · exact node_11 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 401434) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 393240) (b := 38405) sub' (by decide)
  · exact good_sound (a := 393240) (b := 38405) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3220842) (b := 299669) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_6
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 403482) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 401432) (b := 38405) sub' (by decide)
  · exact good_sound (a := 409624) (b := 38405) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 458776) (b := 38405) sub' (by decide)
  · exact good_sound (a := 393240) (b := 38405) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3220842) (b := 823957) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_10
  · exact node_10 deg sub'

private def g_s13 : Graph := extend g_0 15 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 12 (extend g_s13 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 11 (extend g_s13 7 2) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 12 _ sub' cert_15
  · exact good_sound (a := 598186) (b := 1346389) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_16
  · exact good_sound (a := 131320) (b := 59911) sub' (by decide)
  · exact good_sound (a := 131320) (b := 59911) sub' (by decide)
  · exact good_sound (a := 131320) (b := 59911) sub' (by decide)
  · exact good_sound (a := 131320) (b := 59911) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 599210) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 600234) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 602282) (b := 1346389) sub' (by decide)
  · exact good_sound (a := 598184) (b := 1348437) sub' (by decide)
  · exact good_sound (a := 147704) (b := 45573) sub' (by decide)
  · exact good_sound (a := 622760) (b := 1332053) sub' (by decide)
  · exact good_sound (a := 196856) (b := 45573) sub' (by decide)
  · exact good_sound (a := 131320) (b := 59911) sub' (by decide)
  · exact good_sound (a := 393464) (b := 45573) sub' (by decide)
  · exact good_sound (a := 655608) (b := 45573) sub' (by decide)
  · exact good_sound (a := 1179896) (b := 45573) sub' (by decide)
  · exact good_sound (a := 2696362) (b := 1348437) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 10 (extend g_0 15 20) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_0 15 21

private def g_s15 : Graph := extend g_s14 20 21

private def g_s16 : Graph := extend g_s15 6 8

private def g_s17 : Graph := extend g_s16 18 21

private def g_s18 : Graph := extend g_s17 8 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 9 (extend g_s18 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 8 (extend g_s18 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 7 (extend g_s18 10 13) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141819) (b := 2131460) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_18
  · exact good_sound (a := 84463) (b := 2360848) sub' (by decide)
  · exact good_sound (a := 149855) (b := 525984) sub' (by decide)
  · exact good_sound (a := 674239) (b := 3147328) sub' (by decide)
  · exact good_sound (a := 149887) (b := 1664) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_19
  · exact good_sound (a := 150015) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 143867) (b := 2133508) sub' (by decide)
  · exact good_sound (a := 141819) (b := 2135556) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_20
  · exact good_sound (a := 141819) (b := 2147840) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2131456) sub' (by decide)
  · exact good_sound (a := 149855) (b := 591520) sub' (by decide)
  · exact good_sound (a := 84463) (b := 2491904) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2360832) sub' (by decide)
  · exact good_sound (a := 149887) (b := 525952) sub' (by decide)
  · exact good_sound (a := 150015) (b := 3147264) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2098688) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 5 (extend g_s17 8 2) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_18 deg sub'
  · exact good_sound (a := 139770) (b := 2132485) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_21
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 140794) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 141818) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 143866) (b := 2132485) sub' (by decide)
  · exact good_sound (a := 139768) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 147960) (b := 2132487) sub' (by decide)
  · exact good_sound (a := 98792) (b := 2378263) sub' (by decide)
  · exact good_sound (a := 197112) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 393720) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 655864) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 1180152) (b := 2148871) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_16 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 401434) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 393240) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2172266) (b := 299669) sub' (by decide)
  · exact good_sound (a := 3220586) (b := 299797) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 402458) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 403482) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 401432) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 409624) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 458776) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 430613) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2172266) (b := 823957) sub' (by decide)
  · exact good_sound (a := 2172266) (b := 1348245) sub' (by decide)
  · exact node_17 deg sub'

private def g_s19 : Graph := extend g_s15 6 21

private def g_s20 : Graph := extend g_s19 18 21

private def g_s21 : Graph := extend g_s20 8 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 4 (extend g_s21 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 3 (extend g_s21 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 2 (extend g_s21 10 13) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141819) (b := 2131460) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_22
  · exact good_sound (a := 84463) (b := 2360848) sub' (by decide)
  · exact good_sound (a := 1198431) (b := 525984) sub' (by decide)
  · exact good_sound (a := 674239) (b := 3147328) sub' (by decide)
  · exact good_sound (a := 1198463) (b := 1664) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_23
  · exact good_sound (a := 150015) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 143867) (b := 2133508) sub' (by decide)
  · exact good_sound (a := 141819) (b := 2135556) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_24
  · exact good_sound (a := 141819) (b := 2147840) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2131456) sub' (by decide)
  · exact good_sound (a := 1198431) (b := 591520) sub' (by decide)
  · exact good_sound (a := 84463) (b := 2491904) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2360832) sub' (by decide)
  · exact good_sound (a := 1198463) (b := 525952) sub' (by decide)
  · exact good_sound (a := 150015) (b := 3147264) sub' (by decide)
  · exact good_sound (a := 150015) (b := 2098688) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 0 (extend g_s20 8 2) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_21 deg sub'
  · exact good_sound (a := 139770) (b := 2132485) sub' (by decide)
  · exact sound deg 3 0 _ sub' cert_25
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 140794) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 141818) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 143866) (b := 2132485) sub' (by decide)
  · exact good_sound (a := 139768) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 147960) (b := 2132487) sub' (by decide)
  · exact good_sound (a := 98792) (b := 2378263) sub' (by decide)
  · exact good_sound (a := 197112) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131576) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 393720) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 655864) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 1180152) (b := 2148871) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_19 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 401434) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 393240) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3220842) (b := 299669) sub' (by decide)
  · exact good_sound (a := 3220586) (b := 299797) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 402458) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 403482) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 401432) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 409624) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 299541) sub' (by decide)
  · exact good_sound (a := 458776) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2172394) (b := 430613) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3220842) (b := 823957) sub' (by decide)
  · exact good_sound (a := 2172010) (b := 1348373) sub' (by decide)
  · exact node_20 deg sub'

private theorem node_15 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2696618) (b := 299605) sub' (by decide)
  · exact good_sound (a := 139386) (b := 2132485) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 299605) sub' (by decide)
  · exact good_sound (a := 131192) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131192) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 131192) (b := 2148871) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 2696618) (b := 299605) sub' (by decide)
  · exact good_sound (a := 140410) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 141434) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 299605) sub' (by decide)
  · exact good_sound (a := 139384) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 147576) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 299605) sub' (by decide)
  · exact good_sound (a := 196728) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 131192) (b := 2148871) sub' (by decide)
  · exact good_sound (a := 393336) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 655480) (b := 2134533) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_19 deg sub'

private theorem node_14 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1187962) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 2134533) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1188986) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1190010) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1187960) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1196152) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 2696618) (b := 1348181) sub' (by decide)
  · exact good_sound (a := 1245304) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1179768) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1441912) (b := 2134533) sub' (by decide)
  · exact good_sound (a := 1704056) (b := 2134533) sub' (by decide)
  · exact absurd rfl hne
  · exact node_15 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2237946) (b := 37381) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2237946) (b := 37381) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286362) (b := 561829) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_4
  · exact good_sound (a := 3286394) (b := 37509) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_5
  · exact good_sound (a := 2237946) (b := 37381) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2237946) (b := 35333) sub' (by decide)
  · exact good_sound (a := 2237946) (b := 37381) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 2237946) (b := 53765) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3286362) (b := 627365) sub' (by decide)
  · exact good_sound (a := 3417434) (b := 692901) sub' (by decide)
  · exact good_sound (a := 3286362) (b := 823973) sub' (by decide)
  · exact good_sound (a := 3286394) (b := 561797) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_17
  · exact node_14 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29486

theorem PEqualNP.Outside.L_lib_29486 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 19], [7, 20], [8, 9], [9, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [9, 10]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29486.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
