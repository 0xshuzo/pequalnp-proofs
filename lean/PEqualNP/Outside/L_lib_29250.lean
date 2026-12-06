import Mathlib

namespace PEqualNP.Outside.L_lib_29250

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [19, 20], [7, 8], [8, 21], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [6, 7, 20], [6, 7], [8, 9]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 21 ∧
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
  a.testBit 17 && b.testBit 21 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(4, [317, 318, 317, 319, 0, 0, 320, 307, 321, 317, 322, 323, 317, 324, 325, 326, 317, 327, 0, 328, 248, 317]), (4, [303, 304, 305, 304, 0, 0, 306, 307, 304, 308, 304, 309, 310, 311, 304, 312, 313, 2, 0, 315, 316, 304]), (3, [236, 236, 236, 0, 0, 237, 238, 239, 236, 236, 240, 236, 241, 236, 242, 236, 243, 0, 244, 245, 314, 236]), (3, [278, 278, 278, 0, 0, 279, 280, 281, 278, 278, 282, 278, 283, 278, 284, 278, 285, 0, 4, 301, 302, 278]), (4, [286, 287, 288, 289, 0, 0, 290, 290, 289, 291, 292, 293, 294, 295, 296, 297, 298, 244, 0, 299, 300, 289]), (6, [249, 250, 251, 252, 253, 253, 0, 0, 0, 254, 6, 269, 270, 271, 272, 273, 274, 253, 275, 253, 276, 277]), (8, [255, 80, 170, 256, 257, 258, 257, 194, 0, 0, 0, 259, 260, 261, 262, 263, 264, 257, 265, 266, 267, 268]), (4, [225, 226, 227, 226, 0, 0, 228, 229, 226, 230, 226, 231, 232, 233, 226, 234, 235, 8, 0, 247, 248, 226]), (3, [236, 236, 236, 0, 0, 237, 238, 239, 236, 236, 240, 236, 241, 236, 242, 236, 243, 0, 244, 245, 246, 236]), (7, [203, 204, 205, 206, 207, 207, 10, 0, 0, 215, 216, 217, 218, 219, 220, 221, 222, 207, 223, 207, 224, 0]), (18, [208, 208, 208, 208, 208, 0, 0, 108, 208, 208, 209, 208, 210, 208, 211, 208, 212, 213, 0, 115, 214, 208]), (6, [179, 180, 181, 182, 183, 12, 0, 0, 0, 193, 194, 195, 196, 197, 198, 199, 200, 183, 193, 201, 202, 193]), (18, [184, 184, 184, 184, 184, 0, 0, 185, 184, 184, 186, 184, 187, 184, 188, 184, 189, 190, 0, 191, 192, 184]), (3, [152, 152, 14, 0, 0, 168, 169, 170, 152, 152, 171, 152, 172, 152, 173, 174, 175, 0, 176, 177, 178, 152]), (12, [153, 0, 0, 154, 155, 156, 157, 158, 153, 153, 159, 153, 0, 160, 161, 162, 163, 164, 165, 166, 167, 153]), (3, [138, 139, 140, 0, 0, 141, 142, 143, 139, 139, 139, 144, 145, 146, 139, 147, 148, 0, 149, 150, 151, 139]), (14, [128, 128, 0, 0, 129, 128, 128, 128, 130, 131, 132, 128, 133, 128, 0, 134, 135, 128, 136, 128, 137, 132]), (6, [117, 118, 117, 119, 120, 120, 0, 0, 0, 117, 121, 122, 117, 123, 124, 125, 117, 120, 126, 120, 127, 117]), (18, [104, 105, 104, 106, 107, 0, 0, 108, 109, 104, 110, 111, 104, 112, 113, 114, 104, 107, 0, 115, 116, 104]), (8, [74, 20, 92, 93, 94, 94, 94, 94, 0, 0, 0, 95, 96, 97, 98, 99, 100, 94, 101, 94, 102, 103]), (10, [0, 0, 75, 76, 77, 78, 79, 80, 81, 82, 0, 83, 84, 85, 86, 35, 87, 88, 89, 90, 91, 82]), (10, [0, 0, 64, 52, 65, 65, 65, 54, 55, 55, 0, 66, 67, 68, 69, 70, 71, 65, 72, 65, 73, 55]), (10, [0, 0, 51, 52, 53, 54, 53, 54, 55, 55, 0, 56, 57, 58, 59, 60, 61, 53, 53, 62, 63, 55]), (14, [40, 40, 0, 0, 41, 42, 43, 42, 40, 40, 44, 40, 45, 40, 0, 46, 47, 42, 48, 49, 50, 40]), (10, [0, 0, 25, 26, 27, 28, 29, 28, 30, 30, 0, 31, 32, 33, 34, 35, 36, 28, 37, 38, 39, 30])]]

def leaves : List (List (Nat × Nat)) := [
  [(665771, 2426708), (764071, 2361176), (698543, 2361168), (656880, 2181639), (698551, 2099008), (698615, 2098944), (667819, 2428756), (665771, 2430804), (772263, 2369368), (764071, 2377560), (689648, 2181639), (698543, 2426704), (698551, 2361152), (1222839, 2623296), (698551, 3147584), (688372, 2124547), (688300, 2386771), (681458, 2167309), (688308, 2124611), (688372, 2125571), (688372, 2128643), (714226, 2167309), (688372, 2190083), (688308, 2386755), (1212596, 2648899), (688308, 3173187), (427348, 3166891), (762022, 2361176), (394576, 3166891), (656880, 2183687), (688372, 2098944), (429396, 3166891)],
  [(398672, 3164843), (435540, 3166891), (443732, 3158699), (427344, 3166891), (460112, 3166891), (918864, 3166891), (1443152, 2642603), (689524, 2118283), (656752, 2118283), (691572, 2118283), (660848, 2116235), (697716, 2118283), (705908, 2110091), (689520, 2118283), (722288, 2118283), (918896, 2118283), (1705328, 2118283), (665258, 2429269), (666283, 2426196), (764583, 2360664), (699055, 2360656), (434518, 3147424), (699063, 2098496), (696694, 2098816), (699127, 2098432), (696822, 2098688), (668331, 2428244), (666283, 2430292), (772775, 2368856), (764583, 2377048), (699055, 2426192), (657056, 2376026)],
  [(699063, 2360640), (1220982, 2623104), (696694, 3147392), (666283, 2425172), (655864, 2206215), (655856, 2206215), (668331, 2427220), (666283, 2429268), (772775, 2367832), (764583, 2376024), (688624, 2181639), (699055, 2425168), (699063, 2359616), (699063, 3146048), (699127, 2097408), (665066, 2429461), (401434, 2168133), (393240, 2168133), (393232, 2168133), (664938, 2429589), (402714, 2167493), (402458, 2167493), (403482, 2168133), (401432, 2168133), (409624, 2168133), (426000, 2168133), (1189226, 2953877), (664938, 3478165), (665002, 2429525), (663674, 2165509), (655480, 2206471), (655472, 2206471)],
  [(664698, 2167557), (665722, 2168069), (663672, 2168069), (671864, 2168069), (688240, 2168069), (917616, 2168069), (1704048, 2168069), (682211, 2361112), (690413, 2377490), (682467, 2360856), (682723, 2360600), (690421, 2115330), (686307, 2361112), (723181, 2410258), (690421, 2180866), (690421, 2377474), (1730787, 2361112), (656880, 2118155), (690421, 2115338), (656880, 2175503), (428373, 3163818), (690357, 2115402), (690549, 2115210), (692469, 2117386), (690421, 2119434), (690421, 2107146), (723189, 2148106), (690421, 2180874), (690421, 2377482), (1214837, 2639498), (690549, 3163786), (688372, 2108171)],
  [(688372, 2104065), (763046, 2364249), (688364, 2367249), (426324, 3152545), (688308, 2104129), (688500, 2103937), (688372, 2105089), (771238, 2372441), (763046, 2380633), (695409, 2162956), (688372, 2170625), (662641, 2162956), (688372, 2367233), (1212788, 2628225), (688500, 3152513), (426324, 3156651), (688308, 2108235), (688500, 2108043), (688372, 2109195), (688372, 2112267), (688372, 2124555), (721140, 2140939), (688372, 2173707), (688372, 2371339), (1212788, 2632331), (688500, 3156619), (436311, 3146144), (434262, 3146144), (426068, 3146144), (393304, 3146144), (393296, 3146144), (655456, 2403103)],
  [(655456, 2403231), (655456, 2404127), (655456, 2407199), (655456, 2419487), (655456, 2468639), (393232, 3146144), (1179744, 2927519), (655456, 3451679), (655776, 2402911), (655776, 2403935), (436310, 3147424), (655776, 2407007), (434260, 3147424), (655776, 2419295), (426064, 3147424), (655776, 2468447), (917584, 3147424), (655776, 3451487), (690357, 3163978), (663722, 2427733), (688308, 3156811), (655528, 2403159), (655536, 3189583), (655584, 2403103), (655584, 2404127), (655584, 2407199), (655584, 2419487), (655584, 2468639), (393232, 3163530), (655584, 3451679), (690869, 3163466), (664746, 2429781)],
  [(690356, 3163466), (692404, 3163466), (696500, 3163466), (704692, 3155274), (688304, 3163466), (721072, 3163466), (917680, 3163466), (1704096, 2377050), (1966112, 2118427), (1966112, 2114842), (1966112, 2168085), (1966112, 2114906), (1966112, 2114970), (1966112, 2115354), (1966112, 2116890), (1966112, 2118938), (1966112, 2106650), (1966112, 2147610), (1966112, 2180378), (131088, 2140943), (131088, 2665327), (131088, 2141007), (131088, 2141071), (131088, 2141967), (131088, 2145039), (131088, 2157327), (131088, 2206479), (131088, 2927471), (131088, 2665295), (131088, 3189583), (1441824, 2639194), (664938, 3216021)],
  [(698487, 2099072), (696438, 2099072), (688244, 2108299), (655480, 2124675), (655472, 2141071), (698999, 2098560), (698743, 2098816), (655736, 2124419), (655728, 2140815), (393424, 3146016), (698742, 2098816), (700790, 2098816), (696692, 2098816), (699511, 2113928), (688496, 2098816), (699511, 2163080), (917872, 2098816), (393424, 3670272), (655600, 3145984), (655600, 2097408), (698486, 2098560), (700534, 2098560), (696436, 2098560), (704628, 2098560), (688240, 2098560), (721008, 2098560), (917616, 2098560), (1704048, 2098560), (656800, 2429525), (655600, 2140943), (393232, 3189551), (393232, 2114890)],
  [(393232, 2114954), (655600, 2141967), (655600, 2145039), (655600, 2157327), (655600, 2206479), (165909, 2901866), (655584, 2116379), (163860, 2894699), (655584, 2140959), (131280, 3451695), (166421, 3425578), (655584, 2141983), (165908, 3429163), (655584, 2145055), (172052, 3427115), (655584, 2157343), (163856, 3484463), (655584, 2206495), (655568, 3451695), (655584, 3189535), (393232, 3713807), (655600, 3189519), (917728, 2118427), (917728, 2114842), (917728, 2168085), (917664, 2114906), (664938, 2167445), (917728, 2115354), (917728, 2116890), (917728, 2118938), (917728, 2106650), (917728, 2147610)],
  [(917728, 2180378), (131088, 3189519), (1441952, 2639194), (917728, 3163418), (665066, 2167317), (139290, 2952037), (131096, 2992999), (140634, 3478181), (140570, 3478181), (140314, 3478181), (141338, 2954597), (139288, 2954597), (147480, 2954597), (163856, 2954597), (131088, 2992999), (664922, 3478181)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 25 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 25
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

private def g_s1 : Graph := extend g_0 16 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 24 (extend g_s1 7 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 7 2

private def g_s3 : Graph := extend g_s2 12 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 23 (extend g_s3 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 22 (extend g_s3 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 21 (extend g_s3 3 7) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 688372) (b := 2108171) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2108171) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 22 _ sub' cert_2
  · exact good_sound (a := 688308) (b := 2108235) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_3
  · exact good_sound (a := 688372) (b := 2108171) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2108171) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2109195) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2108171) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2112267) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2108171) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2124555) sub' (by decide)
  · exact good_sound (a := 721140) (b := 2140939) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2173707) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 688308) (b := 2370379) sub' (by decide)
  · exact good_sound (a := 1212596) (b := 2632523) sub' (by decide)
  · exact good_sound (a := 688308) (b := 3156811) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2108171) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 688372) (b := 2104065) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 762022) (b := 2366297) sub' (by decide)
  · exact good_sound (a := 688300) (b := 2366289) sub' (by decide)
  · exact good_sound (a := 435542) (b := 3150497) sub' (by decide)
  · exact good_sound (a := 688308) (b := 2104129) sub' (by decide)
  · exact good_sound (a := 697718) (b := 2101889) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2104065) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2104065) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2105089) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2104065) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 770214) (b := 2374489) sub' (by decide)
  · exact good_sound (a := 762022) (b := 2382681) sub' (by decide)
  · exact good_sound (a := 729254) (b := 2399065) sub' (by decide)
  · exact good_sound (a := 688300) (b := 2431825) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 688308) (b := 2366273) sub' (by decide)
  · exact good_sound (a := 1222006) (b := 2626177) sub' (by decide)
  · exact good_sound (a := 697718) (b := 3150465) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2104065) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 19 (extend g_s1 7 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 24 _ sub' cert_0
  · exact good_sound (a := 663722) (b := 2427733) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 655608) (b := 2206471) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206471) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206471) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206471) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 19 _ sub' cert_4
  · exact good_sound (a := 664746) (b := 2429781) sub' (by decide)
  · exact good_sound (a := 665770) (b := 2430293) sub' (by decide)
  · exact good_sound (a := 667818) (b := 2428245) sub' (by decide)
  · exact good_sound (a := 663720) (b := 2430293) sub' (by decide)
  · exact good_sound (a := 671912) (b := 2430293) sub' (by decide)
  · exact good_sound (a := 688296) (b := 2430293) sub' (by decide)
  · exact good_sound (a := 729258) (b := 2397525) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206471) sub' (by decide)
  · exact good_sound (a := 917744) (b := 2181895) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206471) sub' (by decide)
  · exact good_sound (a := 1704096) (b := 2377050) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 18 (extend g_0 16 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 17 (extend g_0 16 8) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 16 10

private def g_s5 : Graph := extend g_s4 6 10

private def g_s6 : Graph := extend g_s5 18 10

private def g_s7 : Graph := extend g_s6 8 0

private def g_s8 : Graph := extend g_s7 12 10

private def g_s9 : Graph := extend g_s8 7 0

private def g_s10 : Graph := extend g_s9 9 17

private def g_s11 : Graph := extend g_s10 21 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 16 (extend g_s11 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 15 (extend g_s11 10 17) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 665851) (b := 2164484) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_7
  · exact good_sound (a := 698607) (b := 2361104) sub' (by decide)
  · exact good_sound (a := 436567) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 698551) (b := 2099008) sub' (by decide)
  · exact good_sound (a := 698743) (b := 2098816) sub' (by decide)
  · exact good_sound (a := 698615) (b := 2098944) sub' (by decide)
  · exact good_sound (a := 698615) (b := 2098944) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 667899) (b := 2166532) sub' (by decide)
  · exact good_sound (a := 698615) (b := 2103040) sub' (by decide)
  · exact good_sound (a := 674043) (b := 2172676) sub' (by decide)
  · exact good_sound (a := 665851) (b := 2180868) sub' (by decide)
  · exact good_sound (a := 665851) (b := 2197248) sub' (by decide)
  · exact good_sound (a := 698615) (b := 2164480) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_8
  · exact good_sound (a := 698615) (b := 2361088) sub' (by decide)
  · exact good_sound (a := 1223031) (b := 2623104) sub' (by decide)
  · exact good_sound (a := 698743) (b := 3147392) sub' (by decide)
  · exact good_sound (a := 698615) (b := 2098944) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 656368) (b := 2102273) sub' (by decide)
  · exact good_sound (a := 656352) (b := 2376730) sub' (by decide)
  · exact good_sound (a := 656368) (b := 2180102) sub' (by decide)
  · exact good_sound (a := 656352) (b := 2364441) sub' (by decide)
  · exact good_sound (a := 656352) (b := 2364433) sub' (by decide)
  · exact good_sound (a := 436567) (b := 3145888) sub' (by decide)
  · exact good_sound (a := 656304) (b := 2102337) sub' (by decide)
  · exact good_sound (a := 698743) (b := 2097280) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 656368) (b := 2102273) sub' (by decide)
  · exact good_sound (a := 656368) (b := 2104321) sub' (by decide)
  · exact good_sound (a := 656368) (b := 2102273) sub' (by decide)
  · exact good_sound (a := 656352) (b := 2372633) sub' (by decide)
  · exact good_sound (a := 656352) (b := 2380825) sub' (by decide)
  · exact good_sound (a := 656368) (b := 2200577) sub' (by decide)
  · exact good_sound (a := 656368) (b := 2167809) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 656368) (b := 2364417) sub' (by decide)
  · exact good_sound (a := 1223031) (b := 2621568) sub' (by decide)
  · exact good_sound (a := 698743) (b := 3145856) sub' (by decide)
  · exact absurd rfl hne

private theorem node_9 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 756901) (b := 2376538) sub' (by decide)
  · exact good_sound (a := 665771) (b := 2425684) sub' (by decide)
  · exact good_sound (a := 765095) (b := 2360152) sub' (by decide)
  · exact good_sound (a := 698543) (b := 2360144) sub' (by decide)
  · exact good_sound (a := 436567) (b := 3146400) sub' (by decide)
  · exact good_sound (a := 698551) (b := 2097984) sub' (by decide)
  · exact good_sound (a := 698743) (b := 2097792) sub' (by decide)
  · exact good_sound (a := 698615) (b := 2097920) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 758949) (b := 2378586) sub' (by decide)
  · exact good_sound (a := 756901) (b := 2380634) sub' (by decide)
  · exact good_sound (a := 773287) (b := 2368344) sub' (by decide)
  · exact good_sound (a := 765095) (b := 2376536) sub' (by decide)
  · exact good_sound (a := 731311) (b := 2392912) sub' (by decide)
  · exact good_sound (a := 698543) (b := 2425680) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 698551) (b := 2360128) sub' (by decide)
  · exact good_sound (a := 1223031) (b := 2622080) sub' (by decide)
  · exact good_sound (a := 698743) (b := 3146368) sub' (by decide)
  · exact good_sound (a := 698615) (b := 2097920) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact good_sound (a := 696566) (b := 2104577) sub' (by decide)
  · exact good_sound (a := 688372) (b := 2104577) sub' (by decide)
  · exact good_sound (a := 655608) (b := 2206983) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206983) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206983) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206983) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 665258) (b := 2429269) sub' (by decide)
  · exact good_sound (a := 664746) (b := 2429269) sub' (by decide)
  · exact good_sound (a := 698614) (b := 2102529) sub' (by decide)
  · exact good_sound (a := 667898) (b := 2166277) sub' (by decide)
  · exact good_sound (a := 696564) (b := 2102529) sub' (by decide)
  · exact good_sound (a := 704756) (b := 2102529) sub' (by decide)
  · exact good_sound (a := 688368) (b := 2102529) sub' (by decide)
  · exact good_sound (a := 721136) (b := 2102529) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206983) sub' (by decide)
  · exact good_sound (a := 917744) (b := 2102529) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206983) sub' (by decide)
  · exact good_sound (a := 1704176) (b := 2102529) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_7 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 697846) (b := 2101761) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 662009) (b := 2180614) sub' (by decide)
  · exact good_sound (a := 662001) (b := 2180614) sub' (by decide)
  · exact good_sound (a := 435542) (b := 3150497) sub' (by decide)
  · exact good_sound (a := 435222) (b := 2101953) sub' (by decide)
  · exact good_sound (a := 697718) (b := 2101889) sub' (by decide)
  · exact good_sound (a := 697462) (b := 2101505) sub' (by decide)
  · exact good_sound (a := 697846) (b := 2101761) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 697846) (b := 2103809) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 670201) (b := 2180614) sub' (by decide)
  · exact good_sound (a := 678393) (b := 2172422) sub' (by decide)
  · exact good_sound (a := 694769) (b := 2180614) sub' (by decide)
  · exact good_sound (a := 727529) (b := 2410006) sub' (by decide)
  · exact good_sound (a := 661985) (b := 2377242) sub' (by decide)
  · exact good_sound (a := 924145) (b := 2180614) sub' (by decide)
  · exact good_sound (a := 1222006) (b := 2626177) sub' (by decide)
  · exact good_sound (a := 697718) (b := 3150465) sub' (by decide)
  · exact good_sound (a := 697846) (b := 2101761) sub' (by decide)

private def g_s12 : Graph := extend g_s6 8 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 13 (extend g_s12 7 2) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 665771) (b := 2425172) sub' (by decide)
  · exact good_sound (a := 663802) (b := 2166021) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_9
  · exact good_sound (a := 655608) (b := 2198789) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2198789) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2198789) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2198789) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 666283) (b := 2425172) sub' (by decide)
  · exact good_sound (a := 666795) (b := 2425172) sub' (by decide)
  · exact good_sound (a := 665850) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 667898) (b := 2166277) sub' (by decide)
  · exact good_sound (a := 663800) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 671992) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 688368) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 721128) (b := 2397717) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2198789) sub' (by decide)
  · exact good_sound (a := 917744) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2198789) sub' (by decide)
  · exact good_sound (a := 1704160) (b := 2369050) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 664058) (b := 2166277) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 655864) (b := 2207239) sub' (by decide)
  · exact good_sound (a := 655856) (b := 2207239) sub' (by decide)
  · exact good_sound (a := 655856) (b := 2207239) sub' (by decide)
  · exact good_sound (a := 655856) (b := 2207239) sub' (by decide)
  · exact good_sound (a := 655856) (b := 2207239) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 666106) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 668154) (b := 2166277) sub' (by decide)
  · exact good_sound (a := 664056) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 672248) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 688624) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 721384) (b := 2397717) sub' (by decide)
  · exact good_sound (a := 655856) (b := 2207239) sub' (by decide)
  · exact good_sound (a := 918000) (b := 2168325) sub' (by decide)
  · exact good_sound (a := 655856) (b := 2207239) sub' (by decide)
  · exact good_sound (a := 699511) (b := 3146112) sub' (by decide)
  · exact good_sound (a := 699511) (b := 2097408) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 665066) (b := 2429461) sub' (by decide)
  · exact good_sound (a := 401434) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 665066) (b := 2429461) sub' (by decide)
  · exact good_sound (a := 393240) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 393232) (b := 2168069) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 664938) (b := 2429589) sub' (by decide)
  · exact good_sound (a := 664682) (b := 2429717) sub' (by decide)
  · exact good_sound (a := 665066) (b := 2429461) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 403482) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 665066) (b := 2429461) sub' (by decide)
  · exact good_sound (a := 401432) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 409624) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 426000) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 665066) (b := 2429461) sub' (by decide)
  · exact good_sound (a := 393232) (b := 2168069) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1189226) (b := 2953877) sub' (by decide)
  · exact good_sound (a := 664938) (b := 3478165) sub' (by decide)
  · exact good_sound (a := 665066) (b := 2429461) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 665002) (b := 2429525) sub' (by decide)
  · exact good_sound (a := 663674) (b := 2166533) sub' (by decide)
  · exact good_sound (a := 665002) (b := 2429525) sub' (by decide)
  · exact good_sound (a := 655480) (b := 2207495) sub' (by decide)
  · exact good_sound (a := 655472) (b := 2207495) sub' (by decide)
  · exact good_sound (a := 655472) (b := 2207495) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 665002) (b := 2429525) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 665722) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 665002) (b := 2429525) sub' (by decide)
  · exact good_sound (a := 663672) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 671864) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 688240) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 665002) (b := 2429525) sub' (by decide)
  · exact good_sound (a := 655472) (b := 2207495) sub' (by decide)
  · exact good_sound (a := 917616) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 655472) (b := 2207495) sub' (by decide)
  · exact good_sound (a := 1704048) (b := 2168069) sub' (by decide)
  · exact good_sound (a := 665002) (b := 2429525) sub' (by decide)

private def g_s13 : Graph := extend g_0 16 17

private def g_s14 : Graph := extend g_s13 20 4

private def g_s15 : Graph := extend g_s14 17 21

private def g_s16 : Graph := extend g_s15 3 5

private def g_s17 : Graph := extend g_s16 14 5

private def g_s18 : Graph := extend g_s17 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 11 (extend g_s18 8 5) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 436567) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 434518) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 426324) (b := 3156651) sub' (by decide)
  · exact good_sound (a := 393560) (b := 3173027) sub' (by decide)
  · exact good_sound (a := 393552) (b := 3189423) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_10
  · exact good_sound (a := 393552) (b := 3189423) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2097536) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 436566) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 438614) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 434516) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 442708) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 426320) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 459088) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 393552) (b := 3189423) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2359616) sub' (by decide)
  · exact good_sound (a := 917840) (b := 3147424) sub' (by decide)
  · exact good_sound (a := 1442128) (b := 2623136) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2097408) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 427348) (b := 3166891) sub' (by decide)
  · exact good_sound (a := 394584) (b := 3166883) sub' (by decide)
  · exact good_sound (a := 394576) (b := 3166891) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 1703984) (b := 2098496) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2098560) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2098432) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2098944) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 429396) (b := 3166891) sub' (by decide)
  · exact good_sound (a := 431444) (b := 3164843) sub' (by decide)
  · exact good_sound (a := 435540) (b := 3166891) sub' (by decide)
  · exact good_sound (a := 443732) (b := 3158699) sub' (by decide)
  · exact good_sound (a := 427344) (b := 3166891) sub' (by decide)
  · exact good_sound (a := 460112) (b := 3166891) sub' (by decide)
  · exact good_sound (a := 394576) (b := 3166891) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2360640) sub' (by decide)
  · exact good_sound (a := 1179696) (b := 2622784) sub' (by decide)
  · exact good_sound (a := 1443152) (b := 2642603) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2098432) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1703984) (b := 2118403) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114818) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 419154) (b := 3216045) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 1703984) (b := 2114882) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114946) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114818) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2115330) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114818) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2116866) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2118914) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2123010) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 451922) (b := 3216045) sub' (by decide)
  · exact good_sound (a := 484690) (b := 3183277) sub' (by decide)
  · exact good_sound (a := 419154) (b := 3216045) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2377026) sub' (by decide)
  · exact good_sound (a := 1179696) (b := 2639170) sub' (by decide)
  · exact good_sound (a := 1467730) (b := 2691757) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114818) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 9 (extend g_s15 3 20) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1703984) (b := 2118411) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114826) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2173711) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 1703984) (b := 2114890) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114954) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114826) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2115338) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114826) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2116874) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2118922) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2106634) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2114826) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2147594) sub' (by decide)
  · exact good_sound (a := 1703984) (b := 2180362) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1703984) (b := 2377034) sub' (by decide)
  · exact good_sound (a := 1179696) (b := 2639178) sub' (by decide)
  · exact sound deg 3 9 _ sub' cert_11
  · exact good_sound (a := 1703984) (b := 2114826) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 231429) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 139274) (b := 2689909) sub' (by decide)
  · exact good_sound (a := 229380) (b := 2368858) sub' (by decide)
  · exact good_sound (a := 131080) (b := 2665335) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 140746) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 140682) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 140554) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 231941) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 140298) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 231428) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 233476) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 237572) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 245764) (b := 2368858) sub' (by decide)
  · exact good_sound (a := 229376) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 196608) (b := 2377050) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 402890) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 665034) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 1189194) (b := 2691765) sub' (by decide)
  · exact node_15 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 7 (extend g_s13 20 18) = true := by
  decide +kernel

private def g_s19 : Graph := extend g_s13 20 21

private def g_s20 : Graph := extend g_s19 17 21

private def g_s21 : Graph := extend g_s20 7 4

private def g_s22 : Graph := extend g_s21 3 7

private def g_s23 : Graph := extend g_s22 14 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 5 (extend g_s23 10 7) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 689524) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 656760) (b := 2118275) sub' (by decide)
  · exact good_sound (a := 656752) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 393424) (b := 3147552) sub' (by decide)
  · exact good_sound (a := 656752) (b := 2118283) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_13
  · exact good_sound (a := 655600) (b := 2098944) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2098944) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 691572) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 693620) (b := 2116235) sub' (by decide)
  · exact good_sound (a := 697716) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 705908) (b := 2110091) sub' (by decide)
  · exact good_sound (a := 689520) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 722288) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 656752) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 918896) (b := 2118283) sub' (by decide)
  · exact good_sound (a := 393424) (b := 3671808) sub' (by decide)
  · exact good_sound (a := 655600) (b := 3147520) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2098944) sub' (by decide)

private theorem node_22 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 655600) (b := 2124547) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2124547) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 681330) (b := 2167437) sub' (by decide)
  · exact good_sound (a := 393424) (b := 3173155) sub' (by decide)
  · exact good_sound (a := 681330) (b := 2167437) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 655600) (b := 2124547) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2124547) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2125571) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2124547) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2128643) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2124547) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 714098) (b := 2167437) sub' (by decide)
  · exact good_sound (a := 746866) (b := 2134669) sub' (by decide)
  · exact good_sound (a := 681330) (b := 2167437) sub' (by decide)
  · exact good_sound (a := 943474) (b := 2167437) sub' (by decide)
  · exact good_sound (a := 393424) (b := 3697411) sub' (by decide)
  · exact good_sound (a := 655600) (b := 3173123) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2124547) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 393424) (b := 3189551) sub' (by decide)
  · exact good_sound (a := 655536) (b := 2141007) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2141967) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2145039) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2157327) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2206479) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 655536) (b := 2403151) sub' (by decide)
  · exact good_sound (a := 393424) (b := 3713807) sub' (by decide)
  · exact good_sound (a := 655600) (b := 3189519) sub' (by decide)
  · exact good_sound (a := 655600) (b := 2140943) sub' (by decide)

private def g_s24 : Graph := extend g_s20 7 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 3 (extend g_s24 18 17) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 664938) (b := 2429589) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2404127) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2407199) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2419487) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2468639) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_14
  · exact absurd rfl hne
  · exact good_sound (a := 1189226) (b := 2953877) sub' (by decide)
  · exact good_sound (a := 655584) (b := 3451679) sub' (by decide)
  · exact good_sound (a := 655584) (b := 2403103) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 1 (extend g_s20 7 18) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 755877) (b := 2377562) sub' (by decide)
  · exact good_sound (a := 663722) (b := 2427733) sub' (by decide)
  · exact good_sound (a := 753828) (b := 2370395) sub' (by decide)
  · exact good_sound (a := 655528) (b := 2403159) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 655520) (b := 2403167) sub' (by decide)
  · exact node_24 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 756389) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 664746) (b := 2429781) sub' (by decide)
  · exact good_sound (a := 755876) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 757924) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 762020) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 770212) (b := 2368858) sub' (by decide)
  · exact good_sound (a := 753824) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 721056) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 655520) (b := 2403167) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_15
  · exact good_sound (a := 655520) (b := 2403167) sub' (by decide)
  · exact good_sound (a := 1704096) (b := 2377050) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_19 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 231429) (b := 2639226) sub' (by decide)
  · exact good_sound (a := 139274) (b := 2689909) sub' (by decide)
  · exact good_sound (a := 229380) (b := 2631034) sub' (by decide)
  · exact good_sound (a := 131080) (b := 2665335) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 140746) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 140682) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 140554) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 231941) (b := 2639226) sub' (by decide)
  · exact good_sound (a := 140298) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 231428) (b := 2639226) sub' (by decide)
  · exact good_sound (a := 233476) (b := 2639226) sub' (by decide)
  · exact good_sound (a := 237572) (b := 2639226) sub' (by decide)
  · exact good_sound (a := 245764) (b := 2631034) sub' (by decide)
  · exact good_sound (a := 229376) (b := 2639226) sub' (by decide)
  · exact good_sound (a := 196608) (b := 2639226) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 402890) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 665034) (b := 3215925) sub' (by decide)
  · exact good_sound (a := 1189194) (b := 2691765) sub' (by decide)
  · exact node_20 deg sub'

private theorem node_13 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1804325) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1712170) (b := 2430293) sub' (by decide)
  · exact good_sound (a := 1802276) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1703976) (b := 2430293) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 1703968) (b := 2377050) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1713450) (b := 2429653) sub' (by decide)
  · exact good_sound (a := 1804837) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1713194) (b := 2429653) sub' (by decide)
  · exact good_sound (a := 1804324) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1806372) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1810468) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1818660) (b := 2368858) sub' (by decide)
  · exact good_sound (a := 1802272) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1769504) (b := 2377050) sub' (by decide)
  · exact good_sound (a := 1703968) (b := 2377050) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_12
  · exact good_sound (a := 1703968) (b := 2377050) sub' (by decide)
  · exact absurd rfl hne
  · exact node_19 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 0 (extend g_0 16 18) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 665082) (b := 2167301) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 665082) (b := 2167301) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 402778) (b := 3216037) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_5
  · exact good_sound (a := 664954) (b := 2167429) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_6
  · exact good_sound (a := 665082) (b := 2167301) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 665082) (b := 2165253) sub' (by decide)
  · exact good_sound (a := 665082) (b := 2167301) sub' (by decide)
  · exact good_sound (a := 673274) (b := 2175493) sub' (by decide)
  · exact good_sound (a := 665082) (b := 2183685) sub' (by decide)
  · exact good_sound (a := 665082) (b := 2200069) sub' (by decide)
  · exact absurd rfl hne
  · exact node_13 deg sub'
  · exact sound deg 2 0 _ sub' cert_16
  · exact good_sound (a := 1189242) (b := 2691717) sub' (by decide)
  · exact good_sound (a := 664954) (b := 3216005) sub' (by decide)
  · exact good_sound (a := 665082) (b := 2167301) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29250

theorem PEqualNP.Outside.L_lib_29250 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [19, 20], [7, 8], [8, 21], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [6, 7, 20], [6, 7], [8, 9]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 21 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29250.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
