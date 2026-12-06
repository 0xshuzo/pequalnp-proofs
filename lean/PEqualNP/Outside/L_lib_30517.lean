import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30517

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [6, 18], [19, 20], [8, 9], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [6, 7], [7, 8, 20], [7, 8], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 22 ∧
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
  a.testBit 13 && b.testBit 22 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 22 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 27, 16, 28, 23, 28, 24, 0, 0, 0, 29, 30, 31, 28, 32, 33, 34, 28, 28, 35, 36, 37, 26, 38]), (9, [2, 39, 40, 41, 40, 41, 40, 41, 40, 0, 0, 42, 43, 40, 44, 40, 45, 41, 41, 40, 46, 47, 0, 48]), (22, [0, 49, 50, 51, 52, 53, 54, 55, 56, 57, 0, 58, 59, 3, 60, 61, 62, 63, 64, 65, 66, 67, 0, 68]), (18, [4, 69, 14, 69, 15, 69, 0, 0, 70, 71, 69, 72, 73, 74, 69, 75, 76, 69, 0, 77, 78, 79, 69, 69]), (17, [5, 80, 12, 80, 0, 0, 81, 82, 83, 84, 80, 85, 86, 87, 80, 88, 89, 0, 13, 90, 91, 92, 80, 80]), (5, [6, 93, 94, 93, 94, 0, 0, 9, 95, 96, 93, 97, 98, 94, 93, 94, 99, 93, 0, 100, 101, 102, 93, 93]), (14, [7, 103, 0, 0, 104, 105, 106, 107, 108, 109, 103, 110, 111, 112, 0, 113, 114, 8, 115, 116, 117, 118, 103, 103]), (23, [0, 0, 119, 119, 119, 119, 120, 121, 122, 123, 124, 125, 126, 119, 127, 119, 128, 129, 130, 131, 132, 133, 124, 0]), (3, [134, 135, 136, 0, 0, 137, 138, 139, 140, 141, 135, 142, 143, 144, 135, 136, 145, 0, 146, 147, 148, 149, 135, 135]), (14, [10, 150, 0, 0, 104, 105, 151, 152, 153, 154, 150, 155, 156, 112, 0, 113, 114, 11, 157, 158, 159, 160, 150, 150]), (23, [0, 0, 119, 119, 119, 119, 119, 119, 161, 162, 163, 125, 126, 119, 127, 119, 128, 129, 164, 119, 165, 166, 163, 0]), (3, [134, 167, 136, 0, 0, 168, 169, 139, 170, 141, 167, 142, 143, 144, 167, 136, 145, 0, 146, 147, 148, 171, 167, 167]), (12, [172, 0, 0, 173, 174, 175, 176, 177, 178, 179, 172, 172, 0, 180, 181, 182, 183, 184, 185, 186, 187, 188, 172, 172]), (5, [189, 93, 190, 93, 190, 0, 0, 191, 95, 192, 93, 193, 194, 190, 93, 190, 195, 93, 0, 196, 197, 102, 93, 93]), (12, [198, 0, 0, 199, 200, 201, 202, 203, 204, 205, 198, 198, 0, 206, 207, 208, 209, 210, 211, 212, 213, 214, 198, 198]), (16, [215, 216, 217, 0, 0, 218, 219, 220, 221, 222, 216, 223, 224, 217, 216, 225, 0, 226, 227, 228, 229, 230, 216, 216]), (12, [231, 0, 0, 232, 233, 234, 235, 236, 237, 238, 231, 231, 0, 17, 239, 240, 241, 242, 243, 244, 245, 246, 231, 231]), (18, [247, 247, 18, 247, 22, 247, 0, 0, 248, 249, 247, 247, 247, 74, 247, 250, 251, 247, 0, 252, 253, 254, 247, 247]), (17, [255, 255, 19, 255, 0, 0, 256, 257, 258, 259, 255, 255, 255, 87, 255, 260, 261, 0, 21, 262, 263, 264, 255, 255]), (14, [265, 265, 0, 0, 266, 267, 268, 269, 270, 271, 265, 265, 265, 112, 0, 272, 273, 20, 274, 275, 276, 277, 265, 265]), (3, [134, 278, 136, 0, 0, 279, 280, 281, 282, 283, 278, 142, 143, 144, 278, 136, 145, 0, 284, 285, 286, 287, 278, 278]), (5, [189, 288, 190, 288, 190, 0, 0, 289, 290, 291, 288, 193, 194, 190, 288, 190, 195, 288, 0, 292, 293, 294, 288, 288]), (16, [215, 216, 217, 0, 0, 295, 296, 297, 298, 299, 216, 223, 224, 217, 216, 225, 0, 300, 301, 302, 303, 304, 216, 216]), (16, [215, 305, 217, 0, 0, 306, 307, 308, 309, 310, 305, 223, 224, 217, 305, 225, 0, 311, 312, 313, 314, 315, 305, 305]), (16, [215, 305, 217, 0, 0, 306, 25, 308, 309, 310, 305, 223, 224, 217, 305, 225, 0, 311, 312, 313, 314, 315, 305, 305]), (4, [316, 317, 318, 317, 0, 0, 0, 319, 320, 321, 317, 322, 323, 318, 317, 318, 324, 317, 325, 326, 327, 328, 317, 317]), (9, [329, 39, 40, 41, 40, 41, 40, 41, 40, 0, 0, 42, 43, 40, 44, 40, 45, 41, 41, 40, 46, 47, 0, 48])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(401578, 16359253), (401576, 16375639), (8791210, 7969621), (403626, 16357205), (405674, 16355157), (417960, 16359253), (434344, 16342871), (467112, 16310103), (925864, 15851351), (1450152, 15327063), (10888362, 5872469), (8790186, 7970645), (402090, 16358741), (566100, 12999851), (402088, 16375127), (568148, 12997803), (570196, 12995755), (418472, 16358741), (631636, 12999851), (1614676, 12999851), (2663252, 12999851), (8790698, 7970133), (2665813, 4604586), (403627, 7963476), (2665813, 4588200), (436397, 7865168), (2665821, 4457120), (305341, 7865152), (2665853, 4194944), (567549, 6292224), (567549, 4194816), (2667861, 4606634)]
private def lf_1 : List (Nat × Nat) := [(2665813, 4608682), (2665813, 4604584), (469165, 7897936), (436397, 7930704), (2665821, 4588192), (2665853, 4457088), (1091837, 6816512), (567549, 7340800), (567549, 6291968), (2665813, 12993194), (567509, 12993578), (567509, 15091498), (567509, 12994090), (569557, 12995626), (567509, 12997674), (401448, 16375767), (600277, 13026346), (567509, 13059114), (1091797, 15615786), (567509, 16140074), (567509, 15091242), (567541, 12731402), (305205, 16402378), (305205, 14829450), (567541, 14829322), (567541, 12731914), (569589, 12733450), (567541, 12735498), (139272, 16637943), (600309, 12764170), (567541, 12796938), (1091829, 15353610)]
private def lf_2 : List (Nat × Nat) := [(567541, 15877898), (567541, 14829066), (567509, 12731434), (41012, 12737547), (567509, 14829354), (567509, 12731946), (43060, 12735499), (45108, 12733451), (106548, 12737547), (1091797, 15353642), (567509, 15877930), (567509, 14829098), (43069, 12600322), (174093, 16533490), (174093, 16533474), (43069, 16271298), (43069, 14698370), (43069, 14698242), (43069, 12600834), (45117, 12602370), (43069, 12604418), (24576, 16752637), (206861, 16566258), (174093, 16599026), (43069, 16533442), (43069, 16271234), (43069, 15746946), (43069, 14697986), (8955900, 4216835), (43069, 16254912), (43069, 14681984), (43069, 14681856)]
private def lf_3 : List (Nat × Nat) := [(43069, 12584448), (43069, 12583936), (8957948, 4214787), (8959996, 4212739), (145419, 13158132), (9021436, 4216835), (9086972, 4216835), (43069, 16517056), (43069, 16254848), (43069, 15730560), (43069, 14681600), (43021, 16664562), (43061, 12600330), (40972, 16670707), (43053, 16402386), (43061, 16271306), (43149, 16664434), (43061, 14698250), (43533, 16664050), (43020, 16668659), (45068, 16666611), (8200, 16769015), (106508, 16670707), (305165, 16402418), (567437, 16140146), (1091725, 15615858), (43061, 14697994), (567549, 12600322), (43197, 16271170), (305213, 14698370), (567549, 14698242), (567549, 12600834)]
private def lf_4 : List (Nat × Nat) := [(569597, 12602370), (567549, 12604418), (43197, 16533314), (1091837, 15222530), (567549, 15746818), (567549, 14697986), (567549, 14681856), (567549, 12584448), (567549, 12583936), (9218044, 4216835), (567549, 15730432), (567549, 14681600), (567541, 12600330), (43181, 16402258), (43189, 16271178), (567541, 14698250), (567541, 14697994), (172044, 12590081), (8955862, 4593705), (172044, 16523249), (172044, 16523233), (172044, 16261057), (172044, 14688129), (172044, 14688001), (172044, 12590593), (405545, 16369622), (8955862, 4610089), (204812, 16556017), (172044, 16588785), (8955870, 4593697), (172044, 16523201), (172044, 16260993)]
private def lf_5 : List (Nat × Nat) := [(172044, 15736705), (172044, 14687745), (43061, 16664522), (41012, 16670667), (43189, 16664394), (43573, 16664010), (43060, 16668619), (45108, 16666571), (106548, 16670667), (567477, 16140106), (1091765, 15615818), (303164, 12590081), (8955734, 4593833), (434220, 16261073), (8955742, 4462753), (303164, 16261057), (303164, 14688129), (303164, 14688001), (303164, 12590593), (405673, 16369494), (8955734, 4610217), (466988, 16293841), (434220, 16326609), (8955742, 4593825), (8955774, 4462721), (303164, 16260993), (303164, 15736705), (303164, 14687745), (108549, 16664570), (270392, 12704775), (73732, 16670715), (370853, 16402266)]
private def lf_6 : List (Nat × Nat) := [(633029, 12993594), (108677, 16664442), (109317, 12993594), (109061, 16664058), (108548, 16668667), (110596, 16666619), (106500, 16670715), (501925, 16271194), (370821, 16402298), (632965, 16140154), (1157253, 15615866), (2206213, 12993594), (565500, 12590081), (11052374, 4594345), (434348, 16260945), (11052382, 4463265), (303292, 16260929), (11052414, 4201089), (565500, 14688001), (565500, 12590593), (11052374, 4610729), (467116, 16293713), (434348, 16326481), (11052382, 4594337), (11052414, 4463233), (1089788, 15212289), (565500, 15736577), (565500, 14687745), (565460, 12999723), (565460, 15097643), (565460, 13000235), (598228, 13032491)]
private def lf_7 : List (Nat × Nat) := [(565460, 13065259), (1089748, 15621931), (565460, 16146219), (565460, 15097387), (303156, 12737547), (303156, 16408523), (303156, 14835595), (303156, 14835467), (303156, 12738059), (335924, 12770315), (303156, 12803083), (303156, 16408459), (303156, 15884171), (303156, 14835211), (172044, 12606467), (172044, 16539635), (172044, 16539619), (172044, 16277443), (172044, 14704515), (172044, 14704387), (172044, 12606979), (204812, 16572403), (172044, 16605171), (172044, 16539587), (172044, 16277379), (172044, 15753091), (172044, 14704131), (303156, 12606475), (303148, 16408531), (303156, 16277451), (41100, 16670579), (303156, 14704395)]
private def lf_8 : List (Nat × Nat) := [(303156, 12606987), (303116, 16408563), (565388, 16146291), (1089676, 15622003), (303156, 14704139), (565460, 12737579), (41140, 16670539), (565460, 14835499), (565460, 12738091), (565428, 16146251), (1089716, 15621963), (565460, 14835243), (368804, 16408411), (630980, 12999739), (106628, 16670587), (270392, 14802695), (270392, 12705287), (499876, 16277339), (368772, 16408443), (630916, 16146299), (1155204, 15622011), (270392, 14802439), (532728, 12704775), (11019610, 4561573), (270520, 16375623), (11019642, 4299397), (532728, 14802695), (532728, 12705287), (11019610, 4692645), (11019642, 4561541), (1057016, 15326983), (532728, 15851271)]
private def lf_9 : List (Nat × Nat) := [(532728, 14802439), (43029, 16664554), (630980, 12737563), (40980, 16670699), (11150698, 4299413), (630980, 14835483), (630980, 12738075), (43028, 16668651), (45076, 16666603), (106516, 16670699), (11150698, 4561557), (1155268, 15359771), (630980, 15884059), (630980, 14835227), (568149, 12993706)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 27 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 27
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

private def g_s1 : Graph := extend g_0 7 0

private def g_s2 : Graph := extend g_s1 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 22 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 22 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2665813) (b := 4604586) sub' (by decide)
  · exact good_sound (a := 403627) (b := 7963476) sub' (by decide)
  · exact good_sound (a := 2665813) (b := 4588200) sub' (by decide)
  · exact good_sound (a := 436397) (b := 7865168) sub' (by decide)
  · exact good_sound (a := 2665821) (b := 4457120) sub' (by decide)
  · exact good_sound (a := 305341) (b := 7865152) sub' (by decide)
  · exact good_sound (a := 2665853) (b := 4194944) sub' (by decide)
  · exact good_sound (a := 567549) (b := 6292224) sub' (by decide)
  · exact good_sound (a := 567549) (b := 4194816) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2667861) (b := 4606634) sub' (by decide)
  · exact good_sound (a := 2665813) (b := 4608682) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 2665813) (b := 4604584) sub' (by decide)
  · exact good_sound (a := 469165) (b := 7897936) sub' (by decide)
  · exact good_sound (a := 436397) (b := 7930704) sub' (by decide)
  · exact good_sound (a := 2665821) (b := 4588192) sub' (by decide)
  · exact good_sound (a := 2665853) (b := 4457088) sub' (by decide)
  · exact good_sound (a := 1091837) (b := 6816512) sub' (by decide)
  · exact good_sound (a := 567549) (b := 7340800) sub' (by decide)
  · exact good_sound (a := 567549) (b := 6291968) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2665813) (b := 12993194) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 402090) (b := 16358741) sub' (by decide)
  · exact good_sound (a := 566100) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 402088) (b := 16375127) sub' (by decide)
  · exact good_sound (a := 566100) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 402088) (b := 16375127) sub' (by decide)
  · exact good_sound (a := 566100) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 402088) (b := 16375127) sub' (by decide)
  · exact good_sound (a := 566100) (b := 12999851) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 568148) (b := 12997803) sub' (by decide)
  · exact good_sound (a := 570196) (b := 12995755) sub' (by decide)
  · exact good_sound (a := 566100) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 418472) (b := 16358741) sub' (by decide)
  · exact good_sound (a := 566100) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 631636) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 402088) (b := 16375127) sub' (by decide)
  · exact good_sound (a := 402088) (b := 16375127) sub' (by decide)
  · exact good_sound (a := 566100) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 1614676) (b := 12999851) sub' (by decide)
  · exact good_sound (a := 2663252) (b := 12999851) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8790698) (b := 7970133) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 16 (extend g_0 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 23 (extend g_0 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 24 (extend g_0 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 26 (extend g_0 7 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 401578) (b := 16359253) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_1
  · exact good_sound (a := 401576) (b := 16375639) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_2
  · exact good_sound (a := 401576) (b := 16375639) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8791210) (b := 7969621) sub' (by decide)
  · exact good_sound (a := 403626) (b := 16357205) sub' (by decide)
  · exact good_sound (a := 405674) (b := 16355157) sub' (by decide)
  · exact good_sound (a := 401576) (b := 16375639) sub' (by decide)
  · exact good_sound (a := 417960) (b := 16359253) sub' (by decide)
  · exact good_sound (a := 434344) (b := 16342871) sub' (by decide)
  · exact good_sound (a := 467112) (b := 16310103) sub' (by decide)
  · exact good_sound (a := 401576) (b := 16375639) sub' (by decide)
  · exact good_sound (a := 401576) (b := 16375639) sub' (by decide)
  · exact good_sound (a := 925864) (b := 15851351) sub' (by decide)
  · exact good_sound (a := 1450152) (b := 15327063) sub' (by decide)
  · exact good_sound (a := 10888362) (b := 5872469) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_4
  · exact good_sound (a := 8790186) (b := 7970645) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30517

theorem PEqualNP.Outside.L_lib_30517 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [6, 18], [19, 20], [8, 9], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [6, 7], [7, 8, 20], [7, 8], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30517.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
