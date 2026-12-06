import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30257

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 12], [3, 14], [4, 9], [5, 11], [0, 15], [1, 7], [8, 12], [1, 12], [4, 10], [4, 5], [5, 13], [2, 3], [0, 5], [3, 4], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 14 ∧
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
  a.testBit 12 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [59, 1, 2, 60, 0, 0, 61, 62, 63, 60, 0, 64, 60, 65, 20, 58]), (15, [0, 0, 66, 67, 68, 68, 69, 70, 71, 67, 67, 68, 67, 68, 68, 0]), (15, [0, 0, 3, 67, 72, 72, 69, 70, 71, 67, 67, 72, 67, 72, 72, 0]), (5, [0, 4, 12, 73, 74, 0, 75, 76, 77, 73, 73, 74, 73, 74, 74, 0]), (1, [78, 0, 0, 5, 78, 78, 78, 78, 78, 7, 9, 78, 0, 78, 78, 78]), (2, [79, 6, 0, 0, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 0, 90]), (8, [91, 0, 92, 91, 91, 91, 91, 91, 0, 91, 91, 91, 0, 91, 91, 91]), (3, [93, 94, 95, 0, 0, 96, 97, 98, 99, 0, 100, 101, 102, 103, 8, 104]), (2, [105, 106, 0, 0, 107, 108, 109, 83, 84, 110, 86, 111, 88, 112, 0, 90]), (9, [113, 114, 115, 115, 0, 116, 117, 118, 119, 0, 0, 120, 115, 121, 10, 122]), (2, [123, 124, 0, 0, 125, 126, 127, 83, 84, 11, 128, 129, 88, 130, 0, 90]), (3, [131, 132, 133, 0, 0, 134, 135, 136, 137, 0, 132, 138, 102, 139, 110, 140]), (1, [78, 0, 0, 13, 78, 78, 78, 78, 78, 15, 17, 78, 0, 78, 78, 78]), (2, [79, 14, 0, 0, 80, 141, 82, 83, 84, 85, 86, 87, 88, 89, 0, 90]), (8, [91, 0, 142, 91, 91, 91, 91, 91, 0, 91, 91, 91, 0, 91, 91, 91]), (3, [93, 94, 95, 0, 0, 143, 97, 98, 99, 0, 100, 101, 102, 103, 16, 104]), (2, [105, 106, 0, 0, 144, 141, 109, 83, 84, 110, 86, 145, 88, 146, 0, 90]), (9, [113, 114, 115, 115, 0, 147, 117, 118, 119, 0, 0, 120, 115, 121, 18, 122]), (2, [123, 124, 0, 0, 148, 141, 127, 83, 84, 19, 128, 149, 88, 150, 0, 90]), (3, [131, 132, 133, 0, 0, 151, 135, 136, 137, 0, 132, 138, 102, 139, 110, 140]), (2, [152, 153, 0, 0, 154, 155, 156, 157, 158, 21, 39, 159, 160, 161, 0, 162]), (12, [163, 164, 0, 0, 165, 166, 167, 168, 169, 22, 23, 170, 0, 171, 24, 172]), (3, [173, 174, 175, 0, 0, 176, 177, 178, 179, 0, 180, 181, 102, 182, 183, 184]), (3, [173, 185, 186, 0, 0, 187, 177, 178, 179, 0, 180, 181, 102, 182, 183, 188]), (3, [173, 25, 26, 0, 0, 27, 177, 178, 179, 0, 180, 181, 102, 182, 183, 38]), (8, [189, 0, 190, 191, 189, 189, 189, 189, 0, 192, 193, 189, 0, 189, 189, 189]), (8, [194, 0, 142, 191, 194, 194, 194, 194, 0, 195, 196, 194, 0, 194, 194, 194]), (8, [197, 0, 198, 191, 197, 28, 197, 197, 0, 199, 200, 197, 0, 197, 197, 35]), (9, [201, 202, 203, 204, 0, 29, 205, 206, 207, 0, 0, 208, 203, 209, 32, 210]), (13, [0, 211, 212, 213, 214, 0, 30, 31, 215, 216, 217, 214, 212, 0, 214, 218]), (0, [0, 0, 219, 220, 221, 220, 0, 222, 223, 224, 225, 221, 226, 221, 221, 220]), (6, [227, 0, 228, 229, 227, 229, 0, 0, 230, 231, 232, 227, 233, 227, 227, 229])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 211, 212, 234, 214, 0, 33, 34, 215, 216, 217, 214, 212, 0, 214, 218]), (0, [0, 0, 219, 220, 221, 220, 0, 222, 223, 224, 225, 221, 226, 221, 221, 220]), (6, [227, 0, 228, 229, 227, 229, 0, 0, 230, 231, 232, 227, 233, 227, 227, 229]), (13, [0, 211, 212, 234, 214, 0, 36, 37, 235, 216, 217, 214, 212, 0, 214, 236]), (0, [0, 0, 219, 220, 221, 220, 0, 222, 223, 224, 225, 221, 237, 221, 221, 220]), (6, [227, 0, 228, 229, 227, 229, 0, 0, 230, 231, 232, 227, 238, 227, 227, 229]), (5, [0, 239, 240, 73, 241, 0, 75, 76, 77, 242, 243, 241, 73, 241, 241, 0]), (8, [244, 0, 142, 245, 244, 40, 244, 244, 0, 245, 50, 244, 0, 244, 244, 51]), (9, [246, 202, 204, 204, 0, 41, 247, 248, 249, 0, 0, 250, 204, 251, 252, 210]), (3, [253, 189, 194, 0, 0, 42, 254, 255, 256, 0, 46, 257, 258, 259, 260, 261]), (12, [163, 262, 0, 0, 165, 166, 167, 168, 169, 263, 264, 170, 0, 171, 43, 265]), (13, [0, 266, 267, 268, 214, 0, 44, 45, 269, 216, 217, 214, 267, 0, 214, 270]), (0, [0, 0, 271, 272, 221, 272, 0, 273, 274, 224, 225, 221, 275, 221, 221, 272]), (6, [227, 0, 276, 277, 227, 277, 0, 0, 278, 231, 232, 227, 279, 227, 227, 277]), (12, [163, 262, 0, 0, 165, 166, 167, 168, 169, 280, 264, 170, 0, 171, 47, 265]), (13, [0, 266, 267, 268, 281, 0, 48, 49, 282, 283, 284, 281, 267, 0, 281, 270]), (0, [0, 0, 285, 272, 286, 272, 0, 273, 274, 287, 288, 286, 289, 286, 286, 272]), (6, [290, 0, 291, 277, 290, 277, 0, 0, 278, 292, 293, 290, 294, 290, 290, 277]), (9, [246, 295, 296, 296, 0, 297, 247, 248, 249, 0, 0, 250, 296, 251, 252, 298]), (9, [246, 202, 204, 204, 0, 52, 247, 248, 249, 0, 0, 250, 204, 251, 252, 57]), (12, [163, 262, 0, 0, 165, 166, 167, 168, 169, 53, 264, 170, 0, 171, 54, 172]), (3, [253, 189, 194, 0, 0, 263, 254, 255, 256, 0, 280, 257, 258, 259, 260, 299]), (13, [0, 266, 267, 268, 281, 0, 55, 56, 300, 268, 284, 281, 267, 0, 281, 301]), (0, [0, 0, 285, 272, 286, 272, 0, 273, 274, 272, 288, 286, 302, 286, 286, 272]), (6, [290, 0, 291, 277, 290, 277, 0, 0, 278, 277, 293, 290, 303, 290, 290, 277]), (5, [0, 304, 305, 305, 306, 0, 75, 76, 77, 305, 305, 306, 305, 306, 306, 0]), (5, [0, 307, 308, 73, 309, 0, 75, 76, 77, 73, 73, 309, 73, 309, 309, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(5833, 59446), (5640, 59895), (5832, 59447), (5768, 59511), (5896, 59511), (16073, 49206), (14025, 51254), (5642, 59444), (38440, 27095), (5646, 59440), (38632, 26647), (38568, 26711), (38696, 26711), (5644, 59440), (5672, 27095), (5644, 26672), (5864, 26647), (5800, 26711), (5928, 26711), (5644, 59891), (4293, 60986), (14549, 50730), (36900, 28635), (4292, 60987), (4228, 61051), (4356, 61051), (5636, 59899), (5124, 60411), (14533, 50746), (4100, 61435), (12485, 52794), (36868, 28667)]
private def lf_1 : List (Nat × Nat) := [(4102, 61433), (5674, 27093), (4301, 60978), (4106, 59444), (4108, 61427), (36908, 28627), (4300, 60979), (4236, 61043), (4364, 61043), (5132, 60403), (14541, 50738), (4104, 61431), (12493, 52786), (36876, 28659), (4103, 16392), (4102, 16392), (4150, 16392), (4134, 16392), (4166, 16392), (5636, 16392), (6182, 16392), (12295, 16392), (4813, 60466), (4618, 59444), (4620, 60915), (37420, 28115), (4812, 60467), (4748, 60531), (4876, 60531), (15053, 50226), (13005, 52274), (37388, 28147)]
private def lf_2 : List (Nat × Nat) := [(4103, 16904), (4102, 16904), (4150, 16904), (4134, 16904), (4166, 16904), (5124, 16904), (6182, 16904), (12295, 16904), (4301, 60466), (15061, 50218), (4108, 60915), (36908, 28115), (4300, 60467), (4236, 60531), (4364, 60531), (14541, 50226), (12493, 52274), (36876, 28147), (4132, 28635), (38442, 27093), (4140, 28627), (4148, 16392), (6180, 16392), (12324, 16392), (4652, 28115), (4148, 16904), (6180, 16904), (12324, 16904), (4140, 28115), (4103, 17928), (4102, 17928), (4151, 17928)]
private def lf_3 : List (Nat × Nat) := [(4135, 17928), (4166, 17928), (4228, 17928), (4356, 17928), (6183, 17928), (4100, 17928), (12295, 17928), (36870, 17928), (4099, 17928), (4098, 17928), (4147, 17928), (4131, 17928), (4162, 17928), (4224, 61055), (4352, 61055), (6179, 17928), (12291, 17928), (36866, 17928), (4297, 60982), (4849, 16398), (4659, 16396), (15057, 49198), (4296, 60983), (4232, 61047), (4360, 61047), (4663, 17416), (14537, 50742), (12489, 52790), (4663, 16392), (4849, 49166), (5361, 16398), (5171, 16396)]
private def lf_4 : List (Nat × Nat) := [(15569, 49198), (5361, 49166), (4110, 59889), (4106, 61429), (38438, 27097), (4110, 61425), (4110, 60913), (4108, 59889), (4108, 61425), (4108, 60913), (36910, 27089), (36906, 28629), (36910, 28625), (36910, 28113), (4809, 59446), (4622, 59889), (4612, 59897), (4620, 59889), (4808, 59447), (4744, 59511), (4872, 59511), (15049, 49206), (13001, 51254), (37390, 27121), (14870, 49641), (14868, 49641), (4647, 26648), (4143, 26640), (4329, 28438), (4143, 28176), (4143, 27664), (47638, 16873)]
private def lf_5 : List (Nat × Nat) := [(36906, 28181), (14934, 49193), (36910, 26641), (14934, 49577), (14934, 49449), (36910, 28177), (36910, 27665), (4137, 28630), (36910, 26705), (36906, 28245), (14996, 49257), (14996, 49513), (36910, 28241), (36910, 27729), (4201, 28566), (5671, 26648), (4329, 61206), (4329, 60950), (4137, 61398), (4201, 61334), (37065, 28214), (36874, 28212), (36878, 26672), (36878, 28208), (36878, 27696), (38446, 27089), (37926, 27609), (4809, 60470), (4808, 60471), (4744, 60535), (4872, 60535), (15049, 50230)]
private def lf_6 : List (Nat × Nat) := [(13001, 52278), (5175, 16904), (4297, 60470), (4296, 60471), (4232, 60535), (4360, 60535), (14537, 50230), (4104, 60919), (12489, 52278), (5175, 16392), (36878, 27121), (4098, 61433), (15057, 50222), (15569, 49710), (36866, 28665), (15382, 50153), (15380, 50153), (5159, 27160), (4329, 27926), (48150, 17385), (36906, 27669), (15446, 49705), (15446, 50089), (15446, 49961), (4137, 28118), (36906, 27733), (15508, 49769), (15508, 50025), (4201, 28054), (4659, 17416), (4655, 26640), (4841, 27926)]
private def lf_7 : List (Nat × Nat) := [(5167, 27152), (4655, 27664), (37418, 27669), (37422, 26641), (37934, 27153), (37422, 27665), (4649, 28118), (37422, 26705), (37418, 27733), (37934, 27217), (37422, 27729), (4713, 28054), (4622, 60913), (4620, 60913), (37422, 28113), (37390, 28145), (4849, 50190), (4841, 60694), (4841, 60438), (4649, 60886), (4713, 60822), (5678, 59857), (5676, 59857), (37390, 26672), (38601, 26678), (38410, 26676), (38414, 26672)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 59 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 59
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 10 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 15 2) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 38440) (b := 27095) sub' (by decide)
  · exact good_sound (a := 5644) (b := 59440) sub' (by decide)
  · exact good_sound (a := 5644) (b := 59440) sub' (by decide)
  · exact good_sound (a := 38632) (b := 26647) sub' (by decide)
  · exact good_sound (a := 38568) (b := 26711) sub' (by decide)
  · exact good_sound (a := 38696) (b := 26711) sub' (by decide)
  · exact good_sound (a := 38440) (b := 27095) sub' (by decide)
  · exact good_sound (a := 38440) (b := 27095) sub' (by decide)
  · exact good_sound (a := 5644) (b := 59440) sub' (by decide)
  · exact good_sound (a := 38440) (b := 27095) sub' (by decide)
  · exact good_sound (a := 5644) (b := 59440) sub' (by decide)
  · exact good_sound (a := 5644) (b := 59440) sub' (by decide)
  · exact absurd rfl hne

private def g_s2 : Graph := extend g_0 10 14

private def g_s3 : Graph := extend g_s2 2 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 22 (extend g_s3 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_s3 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 24 (extend g_s3 12 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4099) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4098) (b := 17928) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4147) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4131) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4162) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4224) (b := 61055) sub' (by decide)
  · exact good_sound (a := 4352) (b := 61055) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_2
  · exact sound deg 2 23 _ sub' cert_3
  · exact good_sound (a := 6179) (b := 17928) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12291) (b := 17928) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_4
  · exact good_sound (a := 36866) (b := 17928) sub' (by decide)

private def g_s4 : Graph := extend g_s2 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 40 (extend g_s4 8 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 50 (extend g_s4 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 51 (extend g_s4 8 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 38446) (b := 27089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 38442) (b := 27093) sub' (by decide)
  · exact good_sound (a := 37926) (b := 27609) sub' (by decide)
  · exact good_sound (a := 38446) (b := 27089) sub' (by decide)
  · exact sound deg 6 40 _ sub' cert_5
  · exact good_sound (a := 38446) (b := 27089) sub' (by decide)
  · exact good_sound (a := 38446) (b := 27089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 37926) (b := 27609) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_6
  · exact good_sound (a := 38446) (b := 27089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 38446) (b := 27089) sub' (by decide)
  · exact good_sound (a := 38446) (b := 27089) sub' (by decide)
  · exact sound deg 5 51 _ sub' cert_7

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4103) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4102) (b := 17928) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4151) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4135) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4166) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4228) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4356) (b := 17928) sub' (by decide)
  · exact node_3 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 6183) (b := 17928) sub' (by decide)
  · exact good_sound (a := 4100) (b := 17928) sub' (by decide)
  · exact good_sound (a := 12295) (b := 17928) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 36870) (b := 17928) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 58 (extend g_0 10 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5833) (b := 59446) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 5640) (b := 59895) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5832) (b := 59447) sub' (by decide)
  · exact good_sound (a := 5768) (b := 59511) sub' (by decide)
  · exact good_sound (a := 5896) (b := 59511) sub' (by decide)
  · exact good_sound (a := 5640) (b := 59895) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16073) (b := 49206) sub' (by decide)
  · exact good_sound (a := 5640) (b := 59895) sub' (by decide)
  · exact good_sound (a := 14025) (b := 51254) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 2 58 _ sub' cert_8

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30257

theorem PEqualNP.Outside.L_lib_30257 : let N : List (List ℕ) := [[1, 6], [2, 12], [3, 14], [4, 9], [5, 11], [0, 15], [1, 7], [8, 12], [1, 12], [4, 10], [4, 5], [5, 13], [2, 3], [0, 5], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30257.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
