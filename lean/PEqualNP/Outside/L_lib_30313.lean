import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30313

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 9 ∧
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
  a.testBit 2 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [45, 0, 0, 46, 1, 47, 24, 48, 49, 0, 50, 51, 52, 39]), (2, [53, 54, 0, 0, 0, 55, 56, 57, 58, 2, 59, 60, 61, 62]), (12, [0, 63, 64, 64, 3, 64, 0, 5, 19, 65, 66, 64, 0, 67]), (11, [68, 69, 70, 70, 0, 0, 71, 72, 73, 74, 75, 0, 4, 76]), (5, [77, 78, 79, 79, 80, 0, 0, 81, 82, 80, 83, 79, 0, 84]), (11, [85, 69, 70, 70, 0, 0, 86, 6, 15, 87, 75, 0, 18, 76]), (5, [7, 78, 79, 79, 88, 0, 0, 11, 89, 88, 83, 79, 0, 84]), (0, [0, 0, 90, 8, 91, 92, 91, 0, 93, 91, 9, 10, 92, 91]), (10, [94, 95, 0, 0, 96, 97, 98, 99, 100, 95, 0, 101, 102, 103]), (1, [104, 0, 0, 105, 106, 107, 108, 109, 110, 111, 0, 112, 113, 114]), (3, [115, 116, 117, 0, 0, 118, 119, 120, 121, 122, 123, 0, 124, 125]), (0, [0, 0, 126, 12, 127, 92, 127, 0, 128, 127, 13, 14, 129, 127]), (10, [130, 131, 0, 0, 132, 97, 133, 134, 135, 131, 0, 136, 137, 138]), (1, [139, 0, 0, 140, 141, 107, 142, 143, 144, 145, 0, 146, 147, 148]), (3, [115, 116, 117, 0, 0, 149, 119, 120, 121, 150, 123, 0, 151, 125]), (10, [94, 152, 0, 0, 153, 153, 154, 153, 16, 152, 0, 17, 153, 155]), (0, [0, 0, 135, 135, 135, 135, 135, 0, 93, 156, 157, 158, 159, 160]), (3, [115, 161, 162, 0, 0, 163, 119, 164, 165, 166, 167, 0, 168, 169]), (5, [77, 78, 79, 79, 80, 0, 0, 81, 82, 80, 83, 79, 0, 84]), (11, [170, 69, 70, 70, 0, 0, 171, 172, 20, 87, 75, 0, 23, 76]), (10, [173, 152, 0, 0, 153, 153, 174, 175, 21, 152, 0, 22, 153, 155]), (13, [0, 0, 176, 176, 176, 176, 176, 177, 178, 179, 180, 181, 182, 0]), (3, [183, 161, 162, 0, 0, 184, 185, 186, 165, 166, 167, 0, 187, 169]), (5, [77, 78, 79, 79, 188, 0, 0, 81, 82, 188, 83, 79, 0, 84]), (4, [189, 190, 191, 192, 0, 0, 0, 193, 194, 25, 195, 196, 197, 198]), (2, [53, 199, 0, 0, 0, 200, 201, 57, 58, 26, 202, 203, 61, 204]), (12, [0, 205, 206, 206, 206, 206, 0, 27, 36, 65, 207, 208, 0, 209]), (5, [28, 210, 211, 211, 211, 0, 0, 31, 34, 212, 213, 214, 0, 215]), (11, [216, 217, 218, 218, 0, 0, 219, 29, 30, 219, 220, 0, 221, 222]), (13, [0, 0, 223, 224, 225, 226, 227, 228, 229, 227, 230, 231, 232, 0]), (0, [0, 0, 233, 234, 156, 235, 236, 0, 237, 236, 238, 239, 240, 236]), (11, [241, 217, 218, 218, 0, 0, 241, 32, 33, 87, 220, 0, 242, 222])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 0, 223, 243, 244, 226, 245, 246, 247, 245, 248, 249, 250, 0]), (0, [0, 0, 251, 252, 156, 235, 253, 0, 254, 253, 255, 256, 257, 253]), (11, [258, 217, 218, 218, 0, 0, 258, 258, 35, 258, 220, 0, 259, 222]), (0, [0, 0, 251, 234, 156, 235, 260, 0, 237, 260, 238, 239, 261, 260]), (11, [262, 217, 218, 218, 0, 0, 262, 262, 37, 87, 220, 0, 38, 222]), (13, [0, 0, 263, 264, 179, 265, 266, 246, 267, 266, 268, 269, 270, 0]), (5, [221, 210, 211, 211, 211, 0, 0, 242, 259, 212, 213, 214, 0, 215]), (6, [0, 271, 272, 272, 272, 273, 0, 274, 275, 40, 276, 277, 278, 0]), (4, [189, 279, 191, 280, 0, 0, 0, 193, 194, 41, 281, 282, 197, 283]), (2, [53, 284, 0, 0, 0, 285, 286, 57, 58, 42, 287, 288, 61, 289]), (12, [0, 290, 291, 291, 291, 291, 0, 43, 44, 292, 293, 294, 0, 292]), (13, [0, 0, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 0]), (13, [0, 0, 295, 306, 297, 307, 266, 300, 301, 302, 308, 309, 310, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(8318, 897), (8278, 7081), (8286, 5025), (127, 896), (127, 768), (8278, 8105), (8286, 7073), (8318, 4993), (389, 15994), (6, 13297), (4517, 11866), (8262, 5041), (388, 15995), (260, 16123), (1028, 13297), (6565, 9818), (4485, 11898), (8198, 5105), (6190, 9169), (6188, 9169), (469, 7722), (7212, 9169), (14382, 977), (2063, 4656), (2062, 13297), (2060, 13297), (2127, 4656), (2190, 4656), (2316, 4656), (4148, 3594), (3084, 13297), (10254, 5105)]
private def lf_1 : List (Nat × Nat) := [(14414, 945), (2094, 9169), (2092, 9169), (6159, 560), (6159, 944), (6159, 816), (3116, 9169), (10286, 977), (2063, 5040), (2127, 5040), (501, 3594), (2190, 560), (2190, 816), (53, 3978), (6318, 8785), (2190, 12913), (6318, 9041), (4540, 1539), (61, 1538), (2093, 9810), (93, 6050), (61, 9794), (61, 1922), (61, 1794), (61, 3970), (61, 14274), (61, 9730), (4540, 515), (1077, 2954), (3117, 8786), (1117, 5026), (1085, 8770)]
private def lf_2 : List (Nat × Nat) := [(1085, 898), (1085, 770), (1085, 514), (1085, 2946), (1085, 13250), (1085, 8706), (15, 5040), (14, 15345), (12, 15345), (4270, 10833), (79, 5040), (142, 14961), (268, 14961), (2101, 1546), (1036, 15345), (12366, 2993), (8206, 7153), (117, 3978), (2222, 8785), (2222, 9041), (2222, 12881), (444, 1539), (125, 1538), (2476, 9811), (444, 9795), (125, 1922), (125, 1794), (125, 3970), (125, 6018), (125, 9730), (444, 515), (1141, 2954)]
private def lf_3 : List (Nat × Nat) := [(2476, 8787), (444, 8771), (1149, 898), (1149, 770), (1149, 514), (1149, 2946), (1149, 4994), (1149, 8706), (174, 10833), (2165, 1546), (4111, 944), (509, 1538), (2316, 14067), (4541, 9794), (509, 9730), (2316, 12913), (6318, 10065), (2173, 1794), (4221, 1794), (8317, 1794), (14, 13297), (12, 16371), (4525, 11858), (396, 15987), (268, 16115), (501, 1546), (1036, 13297), (4493, 11890), (8206, 5105), (2063, 4912), (2127, 4912), (2190, 4912)]
private def lf_4 : List (Nat × Nat) := [(4412, 1667), (4412, 9923), (4412, 1666), (8316, 1794), (6191, 9168), (6191, 9040), (2316, 12912), (6191, 10064), (10364, 1794), (12412, 1794), (15, 4912), (4396, 11987), (79, 4912), (142, 4912), (4364, 12019), (6412, 560), (405, 15978), (30, 9153), (20, 16363), (28, 9153), (404, 15979), (276, 16107), (1052, 9153), (2076, 9153), (4501, 11882), (8222, 961), (6, 9153), (485, 3610), (453, 3610), (1028, 9153), (2533, 1562), (8198, 961)]
private def lf_5 : List (Nat × Nat) := [(4158, 9153), (4156, 9153), (5180, 9153), (6204, 9153), (12350, 961), (62, 9153), (60, 9153), (469, 3626), (1084, 9153), (2108, 9153), (8254, 961), (4532, 11851), (2062, 9153), (2060, 9153), (437, 11850), (3084, 9153), (437, 15946), (10254, 961), (8308, 3978), (55, 11208), (2095, 8784), (2190, 12896), (63, 8768), (63, 9152), (63, 9024), (55, 12232), (63, 11200), (63, 13248), (53, 12106), (4278, 11081), (2316, 12897), (4286, 8769)]
private def lf_6 : List (Nat × Nat) := [(4286, 9025), (4278, 12105), (4286, 11073), (2316, 12865), (436, 11851), (436, 15947), (4151, 11208), (2222, 8784), (190, 8768), (4159, 9152), (190, 9024), (4151, 12232), (4159, 11200), (190, 12864), (117, 3850), (182, 11081), (190, 8769), (190, 9025), (182, 12105), (190, 11073), (190, 12865), (308, 11979), (308, 16075), (316, 8769), (316, 12865), (4404, 11979), (8308, 3850), (4151, 11080), (2316, 12896), (4412, 8768), (4159, 9024), (4151, 12104)]
private def lf_7 : List (Nat × Nat) := [(4159, 11072), (2316, 12864), (126, 9089), (92, 9089), (124, 9089), (468, 15915), (340, 16043), (1148, 9089), (2172, 9089), (4220, 9089), (30, 9089), (28, 9089), (1052, 9089), (2076, 9089), (8597, 7786), (6, 9089), (485, 11802), (453, 11802), (1028, 9089), (2533, 9754), (8581, 7802), (4158, 9089), (4156, 9089), (469, 15914), (5180, 9089), (6204, 9089), (8276, 8107), (87, 15272), (2159, 8720), (95, 13216), (4159, 8768), (127, 9088)]
private def lf_8 : List (Nat × Nat) := [(127, 8960), (127, 8704), (87, 16296), (95, 15264), (127, 13184), (87, 15144), (95, 13088), (87, 16168), (95, 15136), (127, 13056)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 45 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 45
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

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 2 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 15994) sub' (by decide)
  · exact good_sound (a := 6) (b := 13297) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4517) (b := 11866) sub' (by decide)
  · exact good_sound (a := 8262) (b := 5041) sub' (by decide)
  · exact good_sound (a := 388) (b := 15995) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 1028) (b := 13297) sub' (by decide)
  · exact good_sound (a := 6565) (b := 9818) sub' (by decide)
  · exact good_sound (a := 4485) (b := 11898) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)

private def g_s2 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 25 (extend g_s2 4 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 15978) sub' (by decide)
  · exact good_sound (a := 30) (b := 9153) sub' (by decide)
  · exact good_sound (a := 20) (b := 16363) sub' (by decide)
  · exact good_sound (a := 28) (b := 9153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 404) (b := 15979) sub' (by decide)
  · exact good_sound (a := 276) (b := 16107) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_1
  · exact good_sound (a := 1052) (b := 9153) sub' (by decide)
  · exact good_sound (a := 2076) (b := 9153) sub' (by decide)
  · exact good_sound (a := 4501) (b := 11882) sub' (by decide)
  · exact good_sound (a := 8222) (b := 961) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 39 (extend g_0 9 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8318) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8278) (b := 7081) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 8286) (b := 5025) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 127) (b := 896) sub' (by decide)
  · exact good_sound (a := 127) (b := 768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8278) (b := 8105) sub' (by decide)
  · exact good_sound (a := 8286) (b := 7073) sub' (by decide)
  · exact good_sound (a := 8318) (b := 4993) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_2

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30313

theorem PEqualNP.Outside.L_lib_30313 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30313.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
