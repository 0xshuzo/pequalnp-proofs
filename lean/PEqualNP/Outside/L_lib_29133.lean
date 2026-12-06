import Mathlib

namespace PEqualNP.Outside.L_lib_29133

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [6, 13], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(13, [0, 394, 404, 396, 397, 396, 0, 405, 406, 400, 404, 396, 396, 0, 404]), (13, [0, 394, 401, 396, 397, 396, 0, 402, 403, 400, 401, 396, 396, 0, 401]), (13, [0, 394, 395, 396, 397, 396, 0, 398, 399, 400, 395, 396, 396, 0, 395]), (12, [191, 390, 391, 379, 380, 379, 0, 354, 355, 381, 392, 379, 0, 0, 393]), (5, [189, 387, 106, 106, 376, 0, 0, 346, 347, 377, 388, 375, 0, 190, 389]), (3, [76, 382, 78, 0, 0, 0, 383, 384, 385, 372, 386, 373, 85, 86, 168]), (12, [191, 378, 176, 379, 380, 379, 0, 177, 178, 381, 180, 379, 0, 0, 141]), (5, [189, 374, 106, 375, 376, 0, 0, 170, 171, 377, 173, 375, 0, 190, 137]), (3, [153, 77, 78, 0, 0, 0, 161, 155, 163, 372, 165, 373, 85, 86, 168]), (7, [366, 0, 367, 366, 368, 366, 333, 0, 0, 10, 338, 366, 366, 366, 339]), (9, [359, 0, 0, 369, 370, 369, 264, 371, 369, 0, 266, 369, 369, 369, 337]), (0, [0, 0, 361, 362, 260, 362, 363, 0, 364, 365, 328, 362, 362, 362, 329]), (9, [359, 0, 0, 359, 360, 359, 226, 359, 359, 0, 227, 359, 359, 359, 228]), (12, [191, 351, 139, 352, 353, 352, 0, 354, 355, 356, 357, 352, 0, 0, 358]), (5, [189, 343, 106, 344, 345, 0, 0, 346, 347, 348, 349, 344, 0, 190, 350]), (3, [153, 77, 78, 0, 0, 0, 154, 155, 156, 340, 83, 341, 85, 86, 342]), (7, [330, 0, 331, 330, 332, 330, 333, 0, 0, 17, 338, 330, 330, 330, 339]), (9, [322, 0, 0, 334, 335, 334, 264, 336, 334, 0, 266, 334, 334, 334, 337]), (0, [0, 0, 324, 325, 256, 325, 324, 0, 326, 327, 328, 325, 325, 325, 329]), (9, [322, 0, 0, 322, 323, 322, 226, 322, 322, 0, 227, 322, 322, 322, 228]), (6, [0, 314, 315, 316, 315, 316, 0, 317, 318, 319, 198, 194, 320, 321, 0]), (12, [294, 295, 296, 250, 22, 250, 0, 309, 310, 311, 312, 250, 0, 0, 313]), (3, [297, 298, 299, 0, 0, 0, 249, 300, 301, 235, 302, 237, 23, 249, 249]), (5, [303, 304, 240, 241, 240, 0, 0, 305, 306, 307, 240, 241, 0, 308, 292]), (3, [285, 286, 287, 0, 0, 0, 278, 288, 289, 235, 290, 237, 25, 293, 284]), (5, [238, 239, 240, 241, 240, 0, 0, 242, 243, 244, 240, 241, 0, 291, 292]), (3, [275, 276, 277, 0, 0, 0, 278, 279, 280, 235, 281, 237, 282, 283, 284]), (1, [165, 0, 0, 0, 63, 83, 63, 269, 270, 271, 272, 63, 273, 274, 63]), (7, [261, 0, 262, 261, 262, 261, 262, 0, 0, 29, 262, 261, 261, 261, 268]), (9, [225, 0, 0, 263, 264, 263, 264, 265, 263, 0, 266, 263, 263, 263, 267]), (0, [0, 0, 256, 257, 256, 257, 256, 0, 258, 259, 256, 257, 257, 257, 260]), (3, [229, 230, 231, 0, 0, 0, 232, 233, 234, 235, 236, 237, 33, 32, 255])],
    [(12, [247, 248, 249, 250, 249, 250, 0, 251, 252, 253, 249, 250, 0, 0, 254]), (5, [238, 239, 240, 241, 240, 0, 0, 242, 243, 244, 240, 241, 0, 245, 246]), (9, [225, 0, 0, 225, 226, 225, 226, 225, 225, 0, 227, 225, 225, 225, 228]), (14, [0, 0, 216, 217, 218, 217, 217, 219, 220, 221, 222, 217, 223, 224, 0]), (6, [0, 212, 213, 213, 213, 213, 0, 195, 196, 197, 198, 194, 214, 215, 0]), (4, [201, 202, 203, 203, 0, 0, 0, 204, 205, 206, 207, 208, 209, 210, 211]), (6, [0, 192, 193, 193, 194, 193, 0, 195, 196, 197, 198, 194, 199, 200, 0]), (3, [153, 77, 78, 0, 0, 0, 161, 155, 163, 164, 165, 84, 85, 86, 168]), (12, [191, 116, 176, 118, 119, 118, 0, 177, 178, 179, 180, 118, 0, 0, 141]), (5, [189, 105, 106, 107, 108, 0, 0, 170, 171, 172, 173, 107, 0, 190, 137]), (3, [142, 77, 78, 0, 0, 0, 161, 144, 163, 164, 165, 84, 85, 86, 168]), (12, [187, 116, 176, 118, 119, 118, 0, 188, 178, 179, 180, 118, 0, 0, 141]), (5, [184, 105, 106, 107, 108, 0, 0, 185, 171, 172, 173, 107, 0, 186, 137]), (3, [125, 77, 78, 0, 0, 0, 161, 181, 163, 164, 165, 84, 182, 183, 168]), (12, [175, 116, 176, 118, 119, 118, 0, 177, 178, 179, 180, 118, 0, 0, 141]), (5, [169, 105, 106, 107, 108, 0, 0, 170, 171, 172, 173, 107, 0, 174, 137]), (3, [160, 77, 78, 0, 0, 0, 161, 162, 163, 164, 165, 84, 166, 167, 168]), (3, [153, 77, 78, 0, 0, 0, 154, 155, 156, 157, 158, 84, 147, 148, 159]), (12, [152, 116, 139, 118, 119, 118, 0, 120, 121, 122, 123, 118, 0, 0, 141]), (5, [150, 105, 106, 107, 108, 0, 0, 109, 110, 111, 112, 107, 0, 151, 137]), (3, [142, 77, 78, 0, 0, 0, 143, 144, 145, 129, 146, 84, 147, 148, 149]), (12, [138, 116, 139, 118, 119, 118, 0, 140, 121, 122, 123, 118, 0, 0, 141]), (5, [134, 105, 106, 107, 108, 0, 0, 135, 110, 111, 112, 107, 0, 136, 137]), (3, [125, 77, 78, 0, 0, 0, 126, 127, 128, 129, 130, 84, 131, 132, 133]), (12, [115, 116, 117, 118, 119, 118, 0, 120, 121, 122, 123, 118, 0, 0, 124]), (5, [104, 105, 106, 107, 108, 0, 0, 109, 110, 111, 112, 107, 0, 113, 114]), (3, [95, 77, 78, 0, 0, 0, 96, 97, 98, 99, 100, 84, 101, 102, 103]), (1, [74, 0, 0, 0, 75, 60, 63, 88, 89, 90, 91, 75, 92, 93, 94]), (3, [76, 77, 78, 0, 0, 0, 79, 80, 81, 82, 83, 84, 85, 86, 87]), (1, [62, 0, 0, 0, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73])]]

def leaves : List (List (Nat × Nat)) := [
  [(16508, 2051), (12717, 18514), (16476, 14371), (12733, 18498), (16508, 2178), (16508, 2818), (509, 2562), (509, 3074), (509, 2050), (16508, 14339), (16508, 10243), (509, 18434), (16492, 2067), (493, 2066), (397, 18546), (14, 4081), (12, 2163), (16460, 16305), (396, 18546), (268, 18546), (524, 18546), (1036, 18546), (1030, 2056), (12685, 18546), (8589, 18546), (16396, 16305), (16492, 2194), (16492, 2834), (493, 2578), (493, 3090), (16492, 14355), (16492, 10259)],
  [(493, 18450), (13, 2162), (77, 14514), (396, 2162), (268, 14514), (524, 14514), (1036, 14514), (12301, 2162), (8205, 2162), (16396, 14514), (45, 6226), (46, 4049), (44, 6227), (1030, 2088), (1030, 2104), (428, 6226), (300, 6226), (556, 6226), (1068, 6226), (8237, 6226), (16428, 6226), (4141, 10322), (4142, 4049), (4140, 10322), (1030, 6184), (1030, 6200), (4524, 10322), (4396, 10322), (4652, 10322), (5164, 10322), (20524, 10322), (15, 16176)],
  [(79, 16176), (140, 16176), (268, 2162), (524, 2162), (1036, 15154), (12429, 2162), (8333, 2162), (16396, 16176), (173, 6226), (172, 6226), (8365, 6226), (16428, 4049), (4269, 10322), (4140, 4049), (4268, 10322), (20524, 4049), (15, 15920), (79, 15920), (142, 15920), (268, 15920), (1036, 14898), (12685, 2162), (8589, 2162), (16396, 15920), (429, 6226), (8621, 6226), (4525, 10322), (15, 15408), (79, 15408), (142, 15408), (268, 15408), (524, 15408)],
  [(1036, 2162), (16396, 15408), (13, 18546), (76, 14387), (396, 14387), (268, 14387), (524, 14387), (1036, 14387), (12301, 18546), (8205, 18546), (16396, 14387), (45, 22610), (428, 6227), (300, 6227), (556, 6227), (1068, 6227), (8237, 22610), (4141, 26706), (4140, 10323), (4524, 10323), (4396, 10323), (4652, 10323), (5164, 10323), (140, 14387), (12429, 18546), (8333, 18546), (173, 22610), (172, 6227), (8365, 22610), (4269, 26706), (4268, 10323), (429, 22610)],
  [(8621, 22610), (4525, 26706), (110, 20369), (108, 20369), (12335, 2128), (12335, 4048), (12335, 3920), (12335, 3664), (12335, 3152), (1030, 6248), (1030, 10344), (16492, 3985), (30, 4033), (28, 4033), (111, 3984), (111, 3856), (111, 3600), (111, 3088), (111, 2064), (16492, 16273), (16492, 12177), (16412, 4033), (126, 20353), (124, 20353), (1030, 6264), (1030, 10360), (17492, 14379), (1046, 18536), (12335, 18512), (17876, 14379), (17748, 14379), (18004, 14379)],
  [(12335, 19536), (1046, 22632), (1046, 26728), (17494, 15273), (12332, 3025), (12332, 4049), (12332, 19409), (15, 14384), (14, 14384), (12, 14384), (13364, 18504), (13364, 2186), (13364, 2826), (1525, 2570), (1036, 14384), (1143, 2056), (1079, 22600), (1078, 22600), (1076, 6219), (1111, 2088), (1206, 22600), (1332, 22600), (1588, 22600), (9268, 22600), (1111, 18472), (5175, 26696), (5174, 26696), (5172, 26696), (1111, 6184), (5302, 26696), (5428, 26696), (5684, 26696)],
  [(1111, 22568), (1143, 18440), (1109, 14506), (17494, 14377), (1365, 14506), (1621, 14506), (17493, 14506), (17494, 14505), (1237, 15146), (1111, 15144), (12588, 2769), (1111, 15272), (12588, 3793), (1111, 31528), (17621, 15146), (1036, 14515), (1036, 15155), (12717, 19026), (12717, 19538), (1036, 22642), (1036, 26738), (15, 18544), (14, 18544), (12, 18544), (13749, 18506), (17524, 2186), (17524, 2826), (1036, 18544), (17524, 14347), (17524, 10251), (1525, 18442), (15, 22640)],
  [(14, 22640), (12, 22640), (21620, 2186), (21620, 2826), (1036, 22640), (9271, 22600), (1493, 18474), (21620, 10251), (25684, 6187), (1493, 6186), (4140, 26704), (15, 26736), (14, 26736), (12, 26736), (25716, 2186), (25716, 2826), (1036, 6192), (1079, 30792), (1078, 30792), (1206, 30792), (1332, 30792), (1588, 30792), (9653, 22602), (25684, 6314), (25684, 6954), (1493, 6698), (5164, 26704), (1493, 22570), (17813, 2154), (1108, 14379), (17431, 2152), (1492, 14379)],
  [(1364, 14379), (17813, 2666), (17431, 6248), (17431, 10344), (17478, 15273), (17478, 15289), (1093, 14506), (17478, 14377), (1349, 14506), (1605, 14506), (12462, 3153), (12462, 18513), (17478, 14505), (1221, 15146), (17478, 14521), (12588, 2257), (1095, 15144), (1095, 15160), (1095, 15272), (12588, 19153), (12588, 3281), (12588, 18641), (1477, 2570), (1095, 2056), (1477, 18442), (1477, 2090), (1095, 2088), (1095, 2104), (428, 22610), (300, 22610), (1477, 2602), (1068, 22610)],
  [(1477, 18474), (1477, 6186), (1095, 6184), (1095, 6200), (4524, 26706), (4396, 26706), (1477, 6698), (5164, 26706), (1477, 22570), (17414, 15273), (17414, 15289), (17413, 14506), (17414, 14377), (17477, 14506), (17669, 14506), (17925, 14506), (17414, 14505), (17541, 15146), (17414, 14521), (17415, 15144), (17415, 15160), (17415, 15272), (17797, 2570), (17415, 2056), (17797, 2090), (17415, 2088), (17415, 2104), (17797, 2602), (17797, 6186), (17415, 6184), (17415, 6200), (17797, 6698)],
  [(14, 19441), (461, 30770), (396, 30770), (268, 30770), (1036, 19441), (46, 19409), (1068, 19409), (16428, 6227), (4142, 19409), (4140, 19409), (5164, 19409), (20524, 10323), (17797, 14378), (29732, 2139), (17415, 14376), (17415, 14392), (30116, 2139), (29988, 2139), (17797, 14890), (29700, 2139), (30084, 2139), (29956, 2139), (25604, 2139), (25988, 2139), (25860, 2139)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 62 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 62
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 10 1

private def g_s2 : Graph := extend g_s1 9 10

private def g_s3 : Graph := extend g_s2 2 11

private def g_s4 : Graph := extend g_s3 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 61 (extend g_s4 11 1) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 11 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 59 (extend g_s5 4 1) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 2

private def g_s7 : Graph := extend g_s6 6 1

private def g_s8 : Graph := extend g_s7 13 7

private def g_s9 : Graph := extend g_s8 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 58 (extend g_s9 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 57 (extend g_s9 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 56 (extend g_s9 1 13) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12716) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12333) (b := 2130) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_2
  · exact good_sound (a := 12333) (b := 2130) sub' (by decide)
  · exact good_sound (a := 12333) (b := 2258) sub' (by decide)
  · exact good_sound (a := 12333) (b := 2898) sub' (by decide)
  · exact good_sound (a := 12333) (b := 2642) sub' (by decide)
  · exact good_sound (a := 12333) (b := 3154) sub' (by decide)
  · exact good_sound (a := 12333) (b := 2130) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_3
  · exact sound deg 2 56 _ sub' cert_4
  · exact good_sound (a := 12333) (b := 18514) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14393) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12462) (b := 3921) sub' (by decide)
  · exact good_sound (a := 12462) (b := 3665) sub' (by decide)
  · exact good_sound (a := 12462) (b := 3153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6249) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10345) sub' (by decide)
  · exact good_sound (a := 1030) (b := 18537) sub' (by decide)

private def g_s10 : Graph := extend g_s7 13 8

private def g_s11 : Graph := extend g_s10 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 55 (extend g_s11 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 54 (extend g_s11 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 53 (extend g_s11 1 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12588) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12461) (b := 2130) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_5
  · exact good_sound (a := 12461) (b := 2130) sub' (by decide)
  · exact good_sound (a := 12588) (b := 2258) sub' (by decide)
  · exact good_sound (a := 12461) (b := 2898) sub' (by decide)
  · exact good_sound (a := 12461) (b := 2642) sub' (by decide)
  · exact good_sound (a := 12461) (b := 3154) sub' (by decide)
  · exact good_sound (a := 12461) (b := 2130) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_6
  · exact sound deg 2 53 _ sub' cert_7
  · exact good_sound (a := 12461) (b := 18514) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14521) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12588) (b := 3793) sub' (by decide)
  · exact good_sound (a := 12588) (b := 3281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6377) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10473) sub' (by decide)
  · exact good_sound (a := 1030) (b := 18665) sub' (by decide)

private def g_s12 : Graph := extend g_s7 13 9

private def g_s13 : Graph := extend g_s12 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 52 (extend g_s13 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 51 (extend g_s13 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 50 (extend g_s13 1 13) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12844) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 2130) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_8
  · exact good_sound (a := 12717) (b := 2130) sub' (by decide)
  · exact good_sound (a := 12844) (b := 2258) sub' (by decide)
  · exact good_sound (a := 12844) (b := 2386) sub' (by decide)
  · exact good_sound (a := 12717) (b := 2642) sub' (by decide)
  · exact good_sound (a := 12717) (b := 3154) sub' (by decide)
  · exact good_sound (a := 12717) (b := 2130) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_9
  · exact sound deg 2 50 _ sub' cert_10
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact node_13 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14777) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12844) (b := 3537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6633) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10729) sub' (by decide)
  · exact good_sound (a := 1030) (b := 18921) sub' (by decide)

private def g_s14 : Graph := extend g_s7 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 49 (extend g_s14 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 51 (extend g_s14 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 50 (extend g_s14 1 13) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13356) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 2130) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_11
  · exact good_sound (a := 12717) (b := 2130) sub' (by decide)
  · exact good_sound (a := 13356) (b := 2258) sub' (by decide)
  · exact good_sound (a := 13356) (b := 2898) sub' (by decide)
  · exact good_sound (a := 12717) (b := 2642) sub' (by decide)
  · exact good_sound (a := 12717) (b := 3154) sub' (by decide)
  · exact good_sound (a := 12717) (b := 2130) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_12
  · exact sound deg 2 50 _ sub' cert_13
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12334) (b := 4049) sub' (by decide)
  · exact good_sound (a := 12332) (b := 4049) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact node_10 deg sub'
  · exact node_12 deg sub'
  · exact node_14 deg sub'
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28716) (b := 4049) sub' (by decide)

private def g_s15 : Graph := extend g_s6 6 2

private def g_s16 : Graph := extend g_s15 13 7

private def g_s17 : Graph := extend g_s16 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 48 (extend g_s17 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 47 (extend g_s17 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 46 (extend g_s17 1 13) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12716) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12333) (b := 18514) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_14
  · exact good_sound (a := 12333) (b := 18514) sub' (by decide)
  · exact good_sound (a := 12333) (b := 18642) sub' (by decide)
  · exact good_sound (a := 12333) (b := 19282) sub' (by decide)
  · exact good_sound (a := 12333) (b := 19026) sub' (by decide)
  · exact good_sound (a := 12333) (b := 19538) sub' (by decide)
  · exact good_sound (a := 12333) (b := 18514) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_15
  · exact sound deg 2 46 _ sub' cert_16
  · exact good_sound (a := 12333) (b := 18514) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_17 deg sub'
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14393) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12462) (b := 3921) sub' (by decide)
  · exact good_sound (a := 12462) (b := 3665) sub' (by decide)
  · exact good_sound (a := 12462) (b := 3153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6249) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10345) sub' (by decide)
  · exact good_sound (a := 1030) (b := 18537) sub' (by decide)

private def g_s18 : Graph := extend g_s15 13 8

private def g_s19 : Graph := extend g_s18 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 45 (extend g_s19 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 44 (extend g_s19 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 43 (extend g_s19 1 13) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12588) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12461) (b := 18514) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_17
  · exact good_sound (a := 12461) (b := 18514) sub' (by decide)
  · exact good_sound (a := 12588) (b := 18642) sub' (by decide)
  · exact good_sound (a := 12461) (b := 19282) sub' (by decide)
  · exact good_sound (a := 12461) (b := 19026) sub' (by decide)
  · exact good_sound (a := 12461) (b := 19538) sub' (by decide)
  · exact good_sound (a := 12461) (b := 18514) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_18
  · exact sound deg 2 43 _ sub' cert_19
  · exact good_sound (a := 12461) (b := 18514) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14521) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12588) (b := 3793) sub' (by decide)
  · exact good_sound (a := 12588) (b := 3281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2281) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6377) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10473) sub' (by decide)
  · exact good_sound (a := 1030) (b := 18665) sub' (by decide)

private def g_s20 : Graph := extend g_s15 13 9

private def g_s21 : Graph := extend g_s20 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 42 (extend g_s21 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 41 (extend g_s21 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 40 (extend g_s21 1 13) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12844) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_20
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact good_sound (a := 12844) (b := 18642) sub' (by decide)
  · exact good_sound (a := 12844) (b := 18770) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19026) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19538) sub' (by decide)
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_21
  · exact sound deg 2 40 _ sub' cert_22
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact node_21 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14777) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12844) (b := 3537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2537) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6633) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10729) sub' (by decide)
  · exact good_sound (a := 1030) (b := 18921) sub' (by decide)

private def g_s22 : Graph := extend g_s15 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 39 (extend g_s22 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 41 (extend g_s22 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 40 (extend g_s22 1 13) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13356) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_23
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact good_sound (a := 13356) (b := 18642) sub' (by decide)
  · exact good_sound (a := 13356) (b := 19282) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19026) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19538) sub' (by decide)
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_24
  · exact sound deg 2 40 _ sub' cert_25
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12334) (b := 4049) sub' (by decide)
  · exact good_sound (a := 12332) (b := 4049) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact node_18 deg sub'
  · exact node_20 deg sub'
  · exact node_22 deg sub'
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14376) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28716) (b := 4049) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact node_15 deg sub'
  · exact good_sound (a := 1030) (b := 2152) sub' (by decide)
  · exact good_sound (a := 12335) (b := 2128) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2152) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12335) (b := 4048) sub' (by decide)
  · exact good_sound (a := 12335) (b := 3920) sub' (by decide)
  · exact good_sound (a := 12335) (b := 3664) sub' (by decide)
  · exact good_sound (a := 12335) (b := 3152) sub' (by decide)
  · exact good_sound (a := 1030) (b := 2152) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6248) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10344) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 38 (extend g_s5 4 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16492) (b := 3985) sub' (by decide)
  · exact sound deg 3 59 _ sub' cert_1
  · exact node_6 deg sub'
  · exact good_sound (a := 1030) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 111) (b := 3984) sub' (by decide)
  · exact good_sound (a := 111) (b := 3856) sub' (by decide)
  · exact good_sound (a := 111) (b := 3600) sub' (by decide)
  · exact good_sound (a := 111) (b := 3088) sub' (by decide)
  · exact good_sound (a := 111) (b := 2064) sub' (by decide)
  · exact good_sound (a := 16492) (b := 16273) sub' (by decide)
  · exact good_sound (a := 16492) (b := 12177) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_26

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 37 (extend g_s4 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 36 (extend g_s4 11 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16508) (b := 3969) sub' (by decide)
  · exact sound deg 2 61 _ sub' cert_0
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16476) (b := 16289) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_27
  · exact good_sound (a := 127) (b := 3968) sub' (by decide)
  · exact good_sound (a := 127) (b := 3840) sub' (by decide)
  · exact good_sound (a := 127) (b := 3584) sub' (by decide)
  · exact good_sound (a := 127) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16508) (b := 16257) sub' (by decide)
  · exact good_sound (a := 16508) (b := 12161) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_28

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 1030) (b := 18520) sub' (by decide)
  · exact good_sound (a := 12335) (b := 18512) sub' (by decide)
  · exact good_sound (a := 1030) (b := 18552) sub' (by decide)
  · exact good_sound (a := 12335) (b := 18512) sub' (by decide)
  · exact good_sound (a := 12335) (b := 20432) sub' (by decide)
  · exact good_sound (a := 12335) (b := 20304) sub' (by decide)
  · exact good_sound (a := 12335) (b := 20048) sub' (by decide)
  · exact good_sound (a := 12335) (b := 19536) sub' (by decide)
  · exact good_sound (a := 12335) (b := 18512) sub' (by decide)
  · exact good_sound (a := 1030) (b := 22648) sub' (by decide)
  · exact good_sound (a := 1030) (b := 26744) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 18554) sub' (by decide)
  · exact good_sound (a := 6) (b := 4089) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16470) (b := 16297) sub' (by decide)
  · exact good_sound (a := 12709) (b := 18522) sub' (by decide)
  · exact good_sound (a := 16454) (b := 16297) sub' (by decide)
  · exact good_sound (a := 388) (b := 18522) sub' (by decide)
  · exact good_sound (a := 260) (b := 18522) sub' (by decide)
  · exact good_sound (a := 516) (b := 18522) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 12677) (b := 18522) sub' (by decide)
  · exact good_sound (a := 8581) (b := 18522) sub' (by decide)
  · exact good_sound (a := 16390) (b := 16297) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact good_sound (a := 1030) (b := 15289) sub' (by decide)
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact good_sound (a := 1030) (b := 3065) sub' (by decide)
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact good_sound (a := 1030) (b := 15273) sub' (by decide)
  · exact good_sound (a := 1030) (b := 19449) sub' (by decide)

private def g_s23 : Graph := extend g_0 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 35 (extend g_s23 4 1) = true := by
  decide +kernel

private def g_s24 : Graph := extend g_s23 4 3

private def g_s25 : Graph := extend g_s24 14 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 34 (extend g_s25 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 31 (extend g_s25 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 30 (extend g_s25 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 3 28 (extend g_s25 13 8) = true := by
  decide +kernel

private def g_s26 : Graph := extend g_s25 13 10

private def g_s27 : Graph := extend g_s26 2 11

private def g_s28 : Graph := extend g_s27 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 27 (extend g_s28 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 33 (extend g_s28 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 32 (extend g_s28 3 13) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 15408) sub' (by decide)
  · exact good_sound (a := 14) (b := 4081) sub' (by decide)
  · exact good_sound (a := 12) (b := 4081) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13364) (b := 18504) sub' (by decide)
  · exact good_sound (a := 13364) (b := 2186) sub' (by decide)
  · exact good_sound (a := 13364) (b := 2826) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2570) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_34
  · exact good_sound (a := 1143) (b := 2056) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_35
  · exact sound deg 2 32 _ sub' cert_36
  · exact good_sound (a := 1143) (b := 18440) sub' (by decide)

private theorem node_27 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact good_sound (a := 13356) (b := 3025) sub' (by decide)
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact good_sound (a := 13356) (b := 3025) sub' (by decide)
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact absurd rfl hne
  · exact node_28 deg sub'
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17494) (b := 15273) sub' (by decide)
  · exact good_sound (a := 13356) (b := 19409) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 2072) sub' (by decide)
  · exact good_sound (a := 6) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 87) (b := 15400) sub' (by decide)
  · exact good_sound (a := 103) (b := 2072) sub' (by decide)
  · exact good_sound (a := 71) (b := 15400) sub' (by decide)
  · exact good_sound (a := 134) (b := 18536) sub' (by decide)
  · exact good_sound (a := 260) (b := 2155) sub' (by decide)
  · exact good_sound (a := 516) (b := 2155) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_27 deg sub'
  · exact good_sound (a := 12295) (b := 18536) sub' (by decide)
  · exact good_sound (a := 8199) (b := 18536) sub' (by decide)
  · exact good_sound (a := 16391) (b := 15400) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1493) (b := 14378) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_30
  · exact good_sound (a := 1111) (b := 14376) sub' (by decide)
  · exact sound deg 3 31 _ sub' cert_31
  · exact good_sound (a := 1111) (b := 14376) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 30 _ sub' cert_32
  · exact sound deg 3 28 _ sub' cert_33
  · exact good_sound (a := 1493) (b := 14890) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 1111) (b := 14376) sub' (by decide)
  · exact good_sound (a := 1111) (b := 14376) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1111) (b := 30760) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 26 (extend g_s24 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 3 24 (extend g_s24 14 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 4 21 (extend g_s24 14 13) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17492) (b := 14379) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 17492) (b := 14379) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_37
  · exact good_sound (a := 17492) (b := 14379) sub' (by decide)
  · exact good_sound (a := 17876) (b := 14379) sub' (by decide)
  · exact good_sound (a := 17748) (b := 14379) sub' (by decide)
  · exact good_sound (a := 18004) (b := 14379) sub' (by decide)
  · exact good_sound (a := 17492) (b := 14379) sub' (by decide)
  · exact good_sound (a := 12335) (b := 18512) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_38
  · exact sound deg 4 21 _ sub' cert_39
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 20 (extend g_s23 4 14) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1429) (b := 18538) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_29
  · exact good_sound (a := 1044) (b := 2155) sub' (by decide)
  · exact node_24 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1428) (b := 18538) sub' (by decide)
  · exact good_sound (a := 1300) (b := 18538) sub' (by decide)
  · exact good_sound (a := 1556) (b := 18538) sub' (by decide)
  · exact good_sound (a := 111) (b := 3088) sub' (by decide)
  · exact good_sound (a := 111) (b := 2064) sub' (by decide)
  · exact good_sound (a := 13717) (b := 18538) sub' (by decide)
  · exact good_sound (a := 9621) (b := 18538) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_40

private def g_s29 : Graph := extend g_0 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 19 (extend g_s29 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 18 (extend g_s29 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 3 16 (extend g_s29 13 8) = true := by
  decide +kernel

private def g_s30 : Graph := extend g_s29 13 10

private def g_s31 : Graph := extend g_s30 2 11

private def g_s32 : Graph := extend g_s31 9 10

private def g_s33 : Graph := extend g_s32 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 15 (extend g_s33 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 14 (extend g_s33 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 13 (extend g_s33 1 13) = true := by
  decide +kernel

private theorem node_33 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13356) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_44
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact good_sound (a := 13356) (b := 18642) sub' (by decide)
  · exact good_sound (a := 13356) (b := 19282) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19026) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19538) sub' (by decide)
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_45
  · exact sound deg 2 13 _ sub' cert_46
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)

private theorem node_32 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16494) (b := 3985) sub' (by decide)
  · exact good_sound (a := 1477) (b := 2074) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 1095) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 111) (b := 3984) sub' (by decide)
  · exact good_sound (a := 111) (b := 3856) sub' (by decide)
  · exact good_sound (a := 111) (b := 3600) sub' (by decide)
  · exact good_sound (a := 111) (b := 3088) sub' (by decide)
  · exact good_sound (a := 111) (b := 2064) sub' (by decide)
  · exact good_sound (a := 111) (b := 15376) sub' (by decide)
  · exact good_sound (a := 111) (b := 11280) sub' (by decide)
  · exact good_sound (a := 1477) (b := 18458) sub' (by decide)

private theorem node_31 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17478) (b := 15289) sub' (by decide)
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact good_sound (a := 13356) (b := 3025) sub' (by decide)
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact absurd rfl hne
  · exact node_32 deg sub'
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17478) (b := 15273) sub' (by decide)
  · exact good_sound (a := 13356) (b := 19409) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 15416) sub' (by decide)
  · exact good_sound (a := 6) (b := 15416) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 87) (b := 15400) sub' (by decide)
  · exact good_sound (a := 12709) (b := 18522) sub' (by decide)
  · exact good_sound (a := 71) (b := 15400) sub' (by decide)
  · exact good_sound (a := 134) (b := 15400) sub' (by decide)
  · exact good_sound (a := 260) (b := 15400) sub' (by decide)
  · exact good_sound (a := 516) (b := 15400) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_31 deg sub'
  · exact good_sound (a := 12677) (b := 18522) sub' (by decide)
  · exact good_sound (a := 8581) (b := 18522) sub' (by decide)
  · exact good_sound (a := 16391) (b := 15400) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1477) (b := 14378) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_41
  · exact good_sound (a := 1095) (b := 14376) sub' (by decide)
  · exact good_sound (a := 1095) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1095) (b := 14376) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 18 _ sub' cert_42
  · exact sound deg 3 16 _ sub' cert_43
  · exact good_sound (a := 1477) (b := 14890) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 1095) (b := 14376) sub' (by decide)
  · exact good_sound (a := 1095) (b := 14376) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1477) (b := 30762) sub' (by decide)

private def g_s34 : Graph := extend g_0 10 14

private def g_s35 : Graph := extend g_s34 14 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 12 (extend g_s35 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 11 (extend g_s35 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 3 9 (extend g_s35 13 8) = true := by
  decide +kernel

private def g_s36 : Graph := extend g_s35 13 10

private def g_s37 : Graph := extend g_s36 2 11

private def g_s38 : Graph := extend g_s37 9 10

private def g_s39 : Graph := extend g_s38 6 2

private def g_s40 : Graph := extend g_s39 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 8 (extend g_s40 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 2 7 (extend g_s40 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 6 (extend g_s40 1 13) = true := by
  decide +kernel

private theorem node_40 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13356) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_50
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact good_sound (a := 13356) (b := 18642) sub' (by decide)
  · exact good_sound (a := 13356) (b := 19282) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19026) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19538) sub' (by decide)
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_51
  · exact sound deg 2 6 _ sub' cert_52
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)

private theorem node_39 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 108) (b := 3985) sub' (by decide)
  · exact good_sound (a := 17797) (b := 2074) sub' (by decide)
  · exact node_40 deg sub'
  · exact good_sound (a := 17415) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 108) (b := 3984) sub' (by decide)
  · exact good_sound (a := 108) (b := 3856) sub' (by decide)
  · exact good_sound (a := 108) (b := 3600) sub' (by decide)
  · exact good_sound (a := 108) (b := 3088) sub' (by decide)
  · exact good_sound (a := 108) (b := 2064) sub' (by decide)
  · exact good_sound (a := 108) (b := 16273) sub' (by decide)
  · exact good_sound (a := 108) (b := 12177) sub' (by decide)
  · exact good_sound (a := 108) (b := 20369) sub' (by decide)

private theorem node_38 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 17797) (b := 2138) sub' (by decide)
  · exact node_39 deg sub'
  · exact good_sound (a := 17415) (b := 2136) sub' (by decide)
  · exact good_sound (a := 12335) (b := 2128) sub' (by decide)
  · exact good_sound (a := 17415) (b := 2168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12335) (b := 4048) sub' (by decide)
  · exact good_sound (a := 12335) (b := 3920) sub' (by decide)
  · exact good_sound (a := 12335) (b := 3664) sub' (by decide)
  · exact good_sound (a := 12335) (b := 3152) sub' (by decide)
  · exact good_sound (a := 12335) (b := 2128) sub' (by decide)
  · exact good_sound (a := 17415) (b := 6264) sub' (by decide)
  · exact good_sound (a := 17415) (b := 10360) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_37 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15289) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 13356) (b := 3025) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact absurd rfl hne
  · exact node_38 deg sub'
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 13356) (b := 19409) sub' (by decide)

private theorem node_36 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 18552) sub' (by decide)
  · exact good_sound (a := 6) (b := 18552) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 87) (b := 15400) sub' (by decide)
  · exact good_sound (a := 12327) (b := 18520) sub' (by decide)
  · exact good_sound (a := 71) (b := 15400) sub' (by decide)
  · exact good_sound (a := 134) (b := 15400) sub' (by decide)
  · exact good_sound (a := 260) (b := 15400) sub' (by decide)
  · exact good_sound (a := 516) (b := 15400) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_37 deg sub'
  · exact good_sound (a := 12295) (b := 18520) sub' (by decide)
  · exact good_sound (a := 8199) (b := 18520) sub' (by decide)
  · exact good_sound (a := 16391) (b := 15400) sub' (by decide)

private def g_s41 : Graph := extend g_s35 13 14

private def g_s42 : Graph := extend g_s41 9 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 5 (extend g_s42 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 2 4 (extend g_s42 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 2 3 (extend g_s42 1 13) = true := by
  decide +kernel

private theorem node_42 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 28716) (b := 2131) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_53
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact good_sound (a := 28716) (b := 2259) sub' (by decide)
  · exact good_sound (a := 28716) (b := 2899) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19026) sub' (by decide)
  · exact good_sound (a := 12717) (b := 19538) sub' (by decide)
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_54
  · exact sound deg 2 3 _ sub' cert_55
  · exact good_sound (a := 12717) (b := 18514) sub' (by decide)

private theorem node_41 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15289) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 28716) (b := 3025) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28716) (b := 4049) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact good_sound (a := 17414) (b := 15273) sub' (by decide)
  · exact node_42 deg sub'

private theorem node_35 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 17797) (b := 14378) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_47
  · exact good_sound (a := 17415) (b := 14376) sub' (by decide)
  · exact good_sound (a := 17415) (b := 14392) sub' (by decide)
  · exact good_sound (a := 17415) (b := 14376) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 11 _ sub' cert_48
  · exact sound deg 3 9 _ sub' cert_49
  · exact good_sound (a := 17797) (b := 14890) sub' (by decide)
  · exact node_36 deg sub'
  · exact good_sound (a := 17415) (b := 14376) sub' (by decide)
  · exact good_sound (a := 17415) (b := 14376) sub' (by decide)
  · exact absurd rfl hne
  · exact node_41 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 2 2 (extend g_s34 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_57 : check 2 1 (extend g_s34 14 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_58 : check 2 0 (extend g_s34 14 13) = true := by
  decide +kernel

private theorem node_34 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17412) (b := 14379) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 12335) (b := 18512) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_56
  · exact good_sound (a := 12335) (b := 18512) sub' (by decide)
  · exact good_sound (a := 17796) (b := 14379) sub' (by decide)
  · exact good_sound (a := 17668) (b := 14379) sub' (by decide)
  · exact good_sound (a := 17924) (b := 14379) sub' (by decide)
  · exact good_sound (a := 12335) (b := 19536) sub' (by decide)
  · exact good_sound (a := 12335) (b := 18512) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_57
  · exact sound deg 2 0 _ sub' cert_58
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1413) (b := 18522) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1028) (b := 18522) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_23 deg sub'
  · exact good_sound (a := 13733) (b := 18522) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 1412) (b := 18522) sub' (by decide)
  · exact good_sound (a := 1284) (b := 18522) sub' (by decide)
  · exact good_sound (a := 1540) (b := 18522) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13701) (b := 18522) sub' (by decide)
  · exact good_sound (a := 9605) (b := 18522) sub' (by decide)
  · exact node_34 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29133

theorem PEqualNP.Outside.L_lib_29133 :
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [6, 13], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29133.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
