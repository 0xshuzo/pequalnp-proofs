import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29884

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 10 ∧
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
  a.testBit 5 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 46, 24, 47, 0, 0, 48, 49, 50, 51, 47, 0, 52, 53, 43, 54]), (1, [2, 0, 0, 3, 55, 56, 56, 57, 58, 59, 0, 17, 60, 61, 62, 56]), (15, [0, 0, 63, 64, 65, 66, 66, 67, 68, 69, 64, 64, 70, 71, 72, 0]), (14, [0, 73, 74, 75, 76, 77, 0, 78, 79, 80, 4, 81, 82, 83, 0, 84]), (5, [5, 85, 86, 87, 88, 0, 0, 89, 90, 91, 11, 92, 93, 94, 0, 95]), (15, [0, 0, 96, 6, 96, 66, 96, 97, 98, 99, 96, 10, 96, 96, 100, 0]), (10, [101, 102, 0, 0, 103, 7, 104, 105, 106, 107, 0, 108, 109, 110, 111, 112]), (2, [113, 113, 0, 0, 0, 113, 8, 113, 114, 115, 116, 117, 118, 119, 120, 9]), (13, [121, 122, 123, 124, 124, 0, 0, 125, 126, 127, 124, 124, 124, 0, 128, 129]), (6, [0, 130, 131, 132, 132, 133, 0, 134, 135, 136, 132, 132, 132, 132, 137, 0]), (3, [138, 138, 139, 0, 0, 138, 140, 138, 141, 142, 143, 0, 144, 145, 146, 147]), (15, [0, 0, 63, 12, 65, 66, 66, 67, 68, 69, 148, 16, 70, 71, 72, 0]), (10, [101, 149, 0, 0, 150, 13, 151, 152, 153, 154, 0, 108, 155, 156, 157, 158]), (2, [159, 160, 0, 0, 0, 120, 14, 161, 162, 163, 164, 165, 166, 167, 168, 15]), (13, [121, 122, 169, 124, 124, 0, 0, 170, 171, 172, 124, 124, 124, 0, 128, 129]), (6, [0, 173, 174, 175, 176, 133, 0, 177, 178, 179, 180, 181, 182, 183, 184, 0]), (3, [185, 186, 139, 0, 0, 187, 188, 189, 190, 191, 192, 0, 193, 194, 195, 196]), (3, [197, 186, 198, 0, 0, 18, 188, 199, 200, 201, 198, 0, 202, 203, 204, 196]), (14, [0, 205, 74, 206, 76, 77, 0, 207, 208, 209, 19, 81, 82, 83, 0, 210]), (15, [0, 0, 63, 211, 65, 66, 66, 67, 68, 69, 211, 20, 70, 71, 72, 0]), (10, [212, 213, 0, 0, 214, 21, 214, 215, 216, 217, 0, 214, 214, 214, 218, 219]), (2, [220, 221, 0, 0, 0, 120, 22, 222, 223, 224, 225, 226, 166, 167, 227, 23]), (13, [228, 122, 229, 124, 124, 0, 0, 170, 230, 231, 124, 124, 124, 0, 128, 129]), (6, [0, 232, 174, 233, 176, 133, 0, 234, 235, 236, 237, 181, 182, 183, 184, 0]), (9, [238, 0, 0, 239, 240, 238, 238, 238, 241, 0, 25, 242, 243, 244, 245, 246]), (1, [247, 0, 0, 26, 248, 247, 247, 247, 249, 250, 0, 37, 251, 252, 253, 254]), (3, [255, 186, 27, 0, 0, 32, 188, 256, 257, 258, 192, 0, 202, 203, 259, 196]), (10, [260, 213, 0, 0, 261, 28, 262, 263, 264, 265, 0, 266, 267, 268, 269, 219]), (15, [0, 0, 148, 29, 270, 271, 271, 272, 273, 274, 148, 139, 275, 276, 277, 0]), (2, [159, 160, 0, 0, 0, 120, 30, 161, 162, 163, 164, 278, 166, 167, 279, 31]), (13, [280, 122, 169, 124, 124, 0, 0, 170, 281, 282, 124, 124, 124, 0, 283, 129]), (6, [0, 173, 284, 175, 176, 133, 0, 177, 178, 179, 180, 285, 182, 183, 184, 0])]
private def br_1 : List (Nat × List Nat) := [(10, [286, 213, 0, 0, 261, 33, 262, 287, 288, 289, 0, 266, 267, 268, 290, 219]), (15, [0, 0, 291, 34, 270, 271, 271, 292, 293, 294, 291, 187, 275, 276, 277, 0]), (2, [295, 296, 0, 0, 0, 120, 35, 297, 298, 299, 300, 301, 166, 167, 302, 36]), (13, [303, 122, 304, 124, 124, 0, 0, 170, 281, 282, 124, 124, 124, 0, 305, 129]), (6, [0, 306, 307, 308, 176, 133, 0, 309, 310, 311, 307, 181, 182, 183, 184, 0]), (3, [197, 186, 198, 0, 0, 38, 188, 199, 200, 201, 198, 0, 202, 203, 204, 196]), (10, [312, 213, 0, 0, 266, 39, 266, 313, 314, 315, 0, 266, 266, 266, 316, 219]), (15, [0, 0, 211, 211, 270, 271, 271, 317, 318, 319, 211, 40, 275, 276, 277, 0]), (2, [220, 221, 0, 0, 0, 120, 41, 222, 223, 224, 225, 226, 166, 167, 320, 42]), (13, [228, 122, 229, 124, 124, 0, 0, 170, 281, 282, 124, 124, 124, 0, 321, 129]), (6, [0, 232, 237, 233, 176, 133, 0, 234, 235, 236, 237, 181, 182, 183, 184, 0]), (14, [0, 322, 44, 323, 45, 77, 0, 324, 325, 326, 323, 323, 82, 83, 0, 327]), (9, [328, 0, 0, 329, 330, 328, 328, 328, 331, 0, 329, 329, 332, 333, 329, 334]), (2, [335, 336, 0, 0, 0, 335, 337, 335, 335, 338, 339, 226, 340, 341, 335, 342])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4597, 3082), (4343, 3080), (20917, 35914), (4469, 3722), (4853, 3338), (4597, 3594), (25013, 40010), (20917, 44106), (4597, 35850), (36978, 3981), (32866, 3981), (32994, 3853), (33122, 3725), (33378, 3469), (36962, 3981), (41058, 3981), (49250, 3981), (36980, 3979), (16547, 48220), (36976, 3983), (32864, 3983), (37620, 3339), (37236, 3723), (37492, 3467), (36960, 3983), (41056, 3983), (49248, 3983), (18474, 47061), (20532, 3979), (18472, 47063), (20528, 3983), (16416, 49119)]
private def lf_1 : List (Nat × Nat) := [(18602, 46933), (18730, 46805), (18986, 46549), (18464, 47071), (20512, 45023), (24608, 40927), (51242, 14293), (2090, 47061), (4148, 3979), (2088, 47063), (4144, 3983), (2218, 46933), (2346, 46805), (2602, 46549), (2080, 47071), (4128, 45023), (8224, 40927), (34858, 14293), (2219, 46164), (2347, 46804), (2219, 46932), (2219, 46676), (2219, 62548), (34920, 1923), (2477, 1026), (2477, 46162), (2477, 33858), (2349, 1666), (2733, 1282), (2477, 1538), (36984, 3971), (2477, 46146)]
private def lf_2 : List (Nat × Nat) := [(2477, 42050), (2223, 17408), (2477, 33794), (167, 48216), (423, 48216), (679, 48216), (2219, 1028), (2215, 46168), (4263, 44120), (8359, 40024), (16551, 48216), (34922, 14229), (485, 15386), (2219, 13332), (231, 15384), (2347, 13972), (2219, 14100), (2219, 13844), (231, 31768), (231, 48152), (33189, 15450), (2219, 13396), (32935, 15448), (96, 36751), (2347, 14036), (2219, 14164), (2219, 13908), (32935, 31832), (171, 48212), (34912, 1036), (4533, 33866), (427, 48212)]
private def lf_3 : List (Nat × Nat) := [(683, 48212), (4279, 1032), (4267, 44116), (8363, 40020), (4279, 17416), (4533, 33802), (18603, 46164), (2541, 1026), (18861, 46162), (18861, 33858), (2413, 1666), (2797, 1282), (2541, 1538), (18861, 46146), (18861, 42050), (2287, 17408), (2541, 33794), (34922, 1925), (34920, 1030), (2411, 1668), (2283, 1796), (2283, 1540), (2283, 1028), (36986, 3973), (20647, 44120), (24743, 40024), (2283, 17412), (2283, 13332), (357, 16026), (2283, 14100), (2283, 13844), (2154, 34693)]
private def lf_4 : List (Nat × Nat) := [(4212, 3979), (2152, 34695), (4208, 36751), (2282, 34565), (2410, 34437), (2666, 34181), (49319, 15448), (2144, 34695), (4192, 36751), (8288, 36751), (16480, 36751), (34912, 1935), (4597, 1034), (16555, 48212), (20917, 33866), (4469, 1674), (4853, 1290), (4597, 1546), (4343, 1032), (20651, 44116), (24747, 40020), (4343, 17416), (4597, 33802), (34914, 1933), (2275, 1036), (2403, 1676), (2275, 1804), (2275, 1548), (25013, 37962), (20917, 42058), (34914, 18317), (18466, 47069)]
private def lf_5 : List (Nat × Nat) := [(16424, 49111), (18594, 46941), (18722, 46813), (18978, 46557), (51234, 14301), (18595, 46172), (34912, 1923), (493, 1026), (16559, 48208), (365, 1666), (749, 1282), (493, 1538), (2275, 17408), (493, 33794), (34912, 1927), (34912, 1030), (2403, 1668), (2275, 1796), (2275, 1540), (2275, 1028), (18853, 46170), (2275, 17412), (34912, 14239), (2275, 13340), (2275, 14108), (2275, 13852), (2146, 34693), (104, 36743), (2274, 34565), (2402, 34437), (2658, 34181), (18595, 13404)]
private def lf_6 : List (Nat × Nat) := [(737, 3084), (19369, 46166), (5105, 3084), (993, 3084), (19361, 46174), (5089, 3084), (9185, 3084), (17377, 3084), (33761, 3084), (227, 3084), (4339, 3084), (483, 3084), (739, 3084), (4323, 3084), (8419, 3084), (16611, 3084), (32995, 3084), (36982, 1929), (4471, 1672), (4343, 1800), (4343, 1544), (36982, 18313), (32878, 1921), (16813, 46162), (16813, 33858), (367, 1664), (239, 1792), (239, 1536), (16813, 48210), (16813, 46146), (16813, 42050), (32878, 18305)]
private def lf_7 : List (Nat × Nat) := [(36976, 3084), (32864, 3084), (18731, 46804), (18603, 46932), (18603, 46676), (36960, 3084), (41056, 3084), (49248, 3084), (4347, 3076), (34922, 18309), (32870, 16281), (231, 16152), (231, 15896), (32870, 32665), (18603, 13396), (2144, 34703), (32874, 1921), (363, 1664), (235, 1792), (235, 1536), (32874, 18305), (16555, 46164), (16683, 46804), (16555, 46932), (16555, 46676), (32872, 1927), (32872, 1030), (363, 1668), (235, 1796), (235, 1540), (235, 1028), (235, 3076)]
private def lf_8 : List (Nat × Nat) := [(32872, 18311), (32872, 14231), (235, 13332), (32872, 30615), (106, 34693), (16555, 13396), (104, 34695), (234, 34565), (362, 34437), (618, 34181), (34914, 1921), (2403, 1664), (2275, 1792), (2275, 1536), (34914, 18305), (18723, 46812), (18595, 46940), (18595, 46684), (34912, 18311), (34912, 30623), (4597, 19466), (4343, 19464), (4469, 20106), (4853, 19722), (4597, 19978), (4597, 52234), (737, 19468), (36982, 20361), (5105, 19468), (993, 19468), (5089, 19468), (9185, 19468)]
private def lf_9 : List (Nat × Nat) := [(33761, 19468), (16805, 48218), (20528, 1030), (20528, 34759), (17317, 48218), (20528, 1028), (20901, 44122), (24997, 40026), (20528, 34695)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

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

private def g_s1 : Graph := extend g_0 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 1 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s2 14 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 18474) (b := 47061) sub' (by decide)
  · exact good_sound (a := 20532) (b := 3979) sub' (by decide)
  · exact good_sound (a := 18472) (b := 47063) sub' (by decide)
  · exact good_sound (a := 20528) (b := 3983) sub' (by decide)
  · exact good_sound (a := 16416) (b := 49119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18602) (b := 46933) sub' (by decide)
  · exact good_sound (a := 18730) (b := 46805) sub' (by decide)
  · exact good_sound (a := 18986) (b := 46549) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 18464) (b := 47071) sub' (by decide)
  · exact good_sound (a := 20512) (b := 45023) sub' (by decide)
  · exact good_sound (a := 24608) (b := 40927) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 51242) (b := 14293) sub' (by decide)

private def g_s3 : Graph := extend g_s1 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 18 (extend g_s3 3 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34914) (b := 1933) sub' (by decide)
  · exact good_sound (a := 4597) (b := 1034) sub' (by decide)
  · exact good_sound (a := 2275) (b := 1036) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 18 _ sub' cert_2
  · exact good_sound (a := 20917) (b := 33866) sub' (by decide)
  · exact good_sound (a := 2403) (b := 1676) sub' (by decide)
  · exact good_sound (a := 2275) (b := 1804) sub' (by decide)
  · exact good_sound (a := 2275) (b := 1548) sub' (by decide)
  · exact good_sound (a := 2275) (b := 1036) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 25013) (b := 37962) sub' (by decide)
  · exact good_sound (a := 20917) (b := 42058) sub' (by decide)
  · exact good_sound (a := 34914) (b := 18317) sub' (by decide)
  · exact good_sound (a := 4597) (b := 33802) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 36978) (b := 3981) sub' (by decide)
  · exact good_sound (a := 32866) (b := 3981) sub' (by decide)
  · exact good_sound (a := 32866) (b := 3981) sub' (by decide)
  · exact good_sound (a := 32994) (b := 3853) sub' (by decide)
  · exact good_sound (a := 33122) (b := 3725) sub' (by decide)
  · exact good_sound (a := 33378) (b := 3469) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 36962) (b := 3981) sub' (by decide)
  · exact good_sound (a := 41058) (b := 3981) sub' (by decide)
  · exact good_sound (a := 49250) (b := 3981) sub' (by decide)
  · exact good_sound (a := 32866) (b := 3981) sub' (by decide)

private def g_s4 : Graph := extend g_0 11 2

private def g_s5 : Graph := extend g_s4 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 26 (extend g_s5 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 37 (extend g_s5 1 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 227) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 26 _ sub' cert_3
  · exact good_sound (a := 4339) (b := 3084) sub' (by decide)
  · exact good_sound (a := 227) (b := 3084) sub' (by decide)
  · exact good_sound (a := 227) (b := 3084) sub' (by decide)
  · exact good_sound (a := 227) (b := 3084) sub' (by decide)
  · exact good_sound (a := 483) (b := 3084) sub' (by decide)
  · exact good_sound (a := 739) (b := 3084) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 37 _ sub' cert_4
  · exact good_sound (a := 4323) (b := 3084) sub' (by decide)
  · exact good_sound (a := 8419) (b := 3084) sub' (by decide)
  · exact good_sound (a := 16611) (b := 3084) sub' (by decide)
  · exact good_sound (a := 32995) (b := 3084) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 737) (b := 3084) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19369) (b := 46166) sub' (by decide)
  · exact good_sound (a := 5105) (b := 3084) sub' (by decide)
  · exact good_sound (a := 737) (b := 3084) sub' (by decide)
  · exact good_sound (a := 737) (b := 3084) sub' (by decide)
  · exact good_sound (a := 737) (b := 3084) sub' (by decide)
  · exact good_sound (a := 993) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 19361) (b := 46174) sub' (by decide)
  · exact good_sound (a := 5089) (b := 3084) sub' (by decide)
  · exact good_sound (a := 9185) (b := 3084) sub' (by decide)
  · exact good_sound (a := 17377) (b := 3084) sub' (by decide)
  · exact good_sound (a := 33761) (b := 3084) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 43 (extend g_0 11 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 4597) (b := 3082) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4343) (b := 3080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20917) (b := 35914) sub' (by decide)
  · exact good_sound (a := 4469) (b := 3722) sub' (by decide)
  · exact good_sound (a := 4853) (b := 3338) sub' (by decide)
  · exact good_sound (a := 4597) (b := 3594) sub' (by decide)
  · exact good_sound (a := 4343) (b := 3080) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25013) (b := 40010) sub' (by decide)
  · exact good_sound (a := 20917) (b := 44106) sub' (by decide)
  · exact sound deg 3 43 _ sub' cert_5
  · exact good_sound (a := 4597) (b := 35850) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29884

theorem PEqualNP.Outside.L_lib_29884 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29884.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
