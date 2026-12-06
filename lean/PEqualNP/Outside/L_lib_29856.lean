import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29856

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 5], [2, 9], [3, 4], [4, 13], [0, 2], [2, 6], [4, 7], [2, 8], [1, 4], [4, 10], [2, 11], [4, 12], [2, 4], [0, 14], [0, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [47, 48, 0, 1, 0, 49, 50, 51, 52, 48, 48, 48, 0, 53, 54]), (8, [55, 0, 2, 55, 0, 55, 55, 55, 0, 56, 57, 58, 59, 55, 55]), (4, [0, 60, 0, 3, 0, 61, 62, 63, 64, 60, 65, 66, 67, 4, 68]), (2, [69, 70, 0, 0, 0, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]), (3, [81, 5, 82, 0, 0, 83, 84, 85, 86, 87, 88, 89, 90, 0, 46]), (7, [91, 6, 0, 91, 26, 91, 91, 0, 0, 92, 93, 94, 95, 91, 91]), (2, [69, 70, 0, 0, 0, 71, 72, 73, 74, 75, 76, 77, 78, 7, 16]), (11, [96, 97, 8, 12, 0, 98, 99, 100, 101, 97, 97, 0, 0, 102, 103]), (14, [0, 104, 104, 105, 0, 9, 10, 106, 107, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 114, 0, 115, 116, 117, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 124, 0, 0, 11, 125, 126, 127, 128, 129, 122, 122]), (6, [130, 131, 131, 130, 0, 130, 0, 0, 132, 133, 134, 135, 136, 130, 130]), (14, [0, 104, 104, 105, 0, 13, 14, 106, 107, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 114, 0, 115, 116, 117, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 124, 0, 0, 15, 125, 126, 127, 128, 129, 122, 122]), (6, [130, 131, 131, 130, 0, 130, 0, 0, 132, 133, 134, 135, 136, 130, 130]), (13, [0, 17, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 0, 0]), (11, [96, 97, 18, 22, 0, 98, 99, 100, 101, 97, 97, 0, 0, 148, 103]), (14, [0, 149, 149, 105, 0, 19, 20, 150, 151, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 152, 0, 153, 154, 155, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 156, 0, 0, 21, 157, 126, 127, 128, 129, 122, 122]), (6, [130, 158, 158, 130, 0, 130, 0, 0, 132, 133, 134, 135, 136, 130, 130]), (14, [0, 149, 149, 105, 0, 23, 24, 150, 151, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 152, 0, 153, 154, 155, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 156, 0, 0, 25, 157, 126, 127, 128, 129, 122, 122]), (6, [130, 158, 158, 130, 0, 130, 0, 0, 132, 133, 134, 135, 136, 130, 130]), (2, [69, 70, 0, 0, 0, 71, 72, 73, 159, 75, 76, 77, 78, 27, 36]), (11, [160, 97, 28, 32, 0, 161, 162, 163, 101, 97, 97, 0, 0, 164, 165]), (14, [0, 104, 104, 105, 0, 29, 30, 106, 166, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 114, 0, 115, 116, 117, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 124, 0, 0, 31, 125, 126, 127, 128, 129, 122, 122]), (6, [130, 131, 131, 130, 0, 130, 0, 0, 167, 133, 134, 135, 136, 130, 130])]
private def br_1 : List (Nat × List Nat) := [(14, [0, 104, 104, 105, 0, 33, 34, 106, 166, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 114, 0, 115, 116, 117, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 124, 0, 0, 35, 125, 126, 127, 128, 129, 122, 122]), (6, [130, 131, 131, 130, 0, 130, 0, 0, 167, 133, 134, 135, 136, 130, 130]), (13, [0, 37, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 0, 0]), (11, [160, 97, 38, 42, 0, 161, 162, 163, 101, 97, 97, 0, 0, 148, 165]), (14, [0, 149, 149, 105, 0, 39, 40, 150, 168, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 152, 0, 153, 154, 155, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 156, 0, 0, 41, 157, 126, 127, 128, 129, 122, 122]), (6, [130, 158, 158, 130, 0, 130, 0, 0, 169, 133, 134, 135, 136, 130, 130]), (14, [0, 149, 149, 105, 0, 43, 44, 150, 168, 108, 109, 110, 111, 105, 0]), (0, [0, 112, 0, 113, 152, 0, 153, 154, 155, 118, 119, 120, 121, 113, 113]), (5, [122, 123, 0, 122, 156, 0, 0, 45, 157, 126, 127, 128, 129, 122, 122]), (6, [130, 158, 158, 130, 0, 130, 0, 0, 169, 133, 134, 135, 136, 130, 130]), (13, [0, 170, 137, 138, 170, 171, 172, 173, 174, 144, 145, 146, 147, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(8163, 24604), (7682, 25085), (8162, 24605), (8130, 24637), (8066, 24701), (7938, 24829), (16355, 28), (24547, 28), (22, 25065), (22, 32745), (22, 32233), (22, 31209), (22, 29161), (530, 25069), (626, 24589), (594, 24621), (914, 24621), (786, 24813), (3602, 25069), (2578, 25069), (4626, 25069), (16914, 8685), (7, 24600), (6, 25081), (38, 24600), (198, 24600), (134, 24697), (262, 24697), (1542, 25081), (1030, 25081), (6150, 25081), (4102, 25081)]
private def lf_1 : List (Nat × Nat) := [(8199, 24), (16391, 24), (25106, 493), (627, 12), (25106, 492), (25106, 460), (627, 396), (627, 268), (22, 7688), (22, 7176), (22, 6152), (22, 4104), (22, 24809), (22, 32489), (22, 31977), (22, 30953), (22, 28905), (3811, 24604), (3586, 25085), (3810, 24605), (3778, 24637), (3714, 24701), (3842, 24829), (12003, 28), (20195, 28), (24582, 505), (22, 24584), (24710, 121), (24838, 121), (22, 32264), (22, 31752), (22, 30728)]
private def lf_2 : List (Nat × Nat) := [(22, 28680), (531, 25068), (22, 24585), (24614, 25), (24614, 473), (24614, 409), (24614, 281), (22, 32265), (22, 31753), (22, 30729), (22, 28681), (22, 24617), (563, 25036), (24774, 57), (24774, 313), (22, 32297), (22, 31785), (22, 30761), (22, 28713), (22, 24681), (24646, 441), (691, 24908), (22, 32361), (22, 31849), (22, 30825), (22, 28777), (627, 8204), (22, 8200), (16391, 8216), (16391, 8696), (16391, 8664), (16391, 8600)]
private def lf_3 : List (Nat × Nat) := [(16391, 8472), (22, 15880), (22, 15368), (22, 14344), (22, 12296), (11778, 16893), (16390, 8697), (16518, 8313), (16646, 8313), (16422, 8217), (16422, 8665), (16422, 8601), (16422, 8473), (16582, 8249), (16582, 8505), (16454, 8633), (262, 24825), (4067, 24604), (4066, 24605), (4034, 24637), (3970, 24701), (12259, 28), (20451, 28), (24838, 249), (24902, 185), (16646, 8441), (16710, 8377), (8722, 16877), (8818, 16397), (8786, 16429), (627, 8588), (627, 8460)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 47 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 47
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

private def g_s1 : Graph := extend g_0 12 3

private def g_s2 : Graph := extend g_s1 8 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 4 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 13

private def g_s4 : Graph := extend g_s3 3 1

private def g_s5 : Graph := extend g_s4 7 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 7 (extend g_s5 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 16 (extend g_s5 2 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6) (b := 25081) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 38) (b := 24600) sub' (by decide)
  · exact good_sound (a := 198) (b := 24600) sub' (by decide)
  · exact good_sound (a := 134) (b := 24697) sub' (by decide)
  · exact good_sound (a := 262) (b := 24697) sub' (by decide)
  · exact good_sound (a := 1542) (b := 25081) sub' (by decide)
  · exact good_sound (a := 1030) (b := 25081) sub' (by decide)
  · exact good_sound (a := 6150) (b := 25081) sub' (by decide)
  · exact good_sound (a := 4102) (b := 25081) sub' (by decide)
  · exact sound deg 5 7 _ sub' cert_1
  · exact sound deg 6 16 _ sub' cert_2

private def g_s6 : Graph := extend g_s4 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 27 (extend g_s6 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 36 (extend g_s6 2 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6) (b := 25081) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 38) (b := 24600) sub' (by decide)
  · exact good_sound (a := 198) (b := 24600) sub' (by decide)
  · exact good_sound (a := 134) (b := 24697) sub' (by decide)
  · exact good_sound (a := 262) (b := 24825) sub' (by decide)
  · exact good_sound (a := 1542) (b := 25081) sub' (by decide)
  · exact good_sound (a := 1030) (b := 25081) sub' (by decide)
  · exact good_sound (a := 6150) (b := 25081) sub' (by decide)
  · exact good_sound (a := 4102) (b := 25081) sub' (by decide)
  · exact sound deg 5 27 _ sub' cert_3
  · exact sound deg 6 36 _ sub' cert_4

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 22) (b := 24809) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 24809) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 22) (b := 24809) sub' (by decide)
  · exact good_sound (a := 22) (b := 24809) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 32489) sub' (by decide)
  · exact good_sound (a := 22) (b := 31977) sub' (by decide)
  · exact good_sound (a := 22) (b := 30953) sub' (by decide)
  · exact good_sound (a := 22) (b := 28905) sub' (by decide)
  · exact good_sound (a := 22) (b := 24809) sub' (by decide)
  · exact good_sound (a := 22) (b := 24809) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 46 (extend g_s3 3 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25106) (b := 493) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 627) (b := 12) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 25106) (b := 492) sub' (by decide)
  · exact good_sound (a := 25106) (b := 460) sub' (by decide)
  · exact good_sound (a := 627) (b := 396) sub' (by decide)
  · exact good_sound (a := 627) (b := 268) sub' (by decide)
  · exact good_sound (a := 22) (b := 7688) sub' (by decide)
  · exact good_sound (a := 22) (b := 7176) sub' (by decide)
  · exact good_sound (a := 22) (b := 6152) sub' (by decide)
  · exact good_sound (a := 22) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 46 _ sub' cert_5

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 530) (b := 25069) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact good_sound (a := 626) (b := 24589) sub' (by decide)
  · exact good_sound (a := 594) (b := 24621) sub' (by decide)
  · exact good_sound (a := 914) (b := 24621) sub' (by decide)
  · exact good_sound (a := 786) (b := 24813) sub' (by decide)
  · exact good_sound (a := 530) (b := 25069) sub' (by decide)
  · exact good_sound (a := 3602) (b := 25069) sub' (by decide)
  · exact good_sound (a := 2578) (b := 25069) sub' (by decide)
  · exact good_sound (a := 4626) (b := 25069) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 16914) (b := 8685) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 22) (b := 25065) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 22) (b := 25065) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 25065) sub' (by decide)
  · exact good_sound (a := 22) (b := 25065) sub' (by decide)
  · exact good_sound (a := 22) (b := 25065) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 22) (b := 32745) sub' (by decide)
  · exact good_sound (a := 22) (b := 32233) sub' (by decide)
  · exact good_sound (a := 22) (b := 31209) sub' (by decide)
  · exact good_sound (a := 22) (b := 29161) sub' (by decide)
  · exact good_sound (a := 22) (b := 25065) sub' (by decide)
  · exact good_sound (a := 22) (b := 25065) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8163) (b := 24604) sub' (by decide)
  · exact good_sound (a := 7682) (b := 25085) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 8162) (b := 24605) sub' (by decide)
  · exact good_sound (a := 8130) (b := 24637) sub' (by decide)
  · exact good_sound (a := 8066) (b := 24701) sub' (by decide)
  · exact good_sound (a := 7938) (b := 24829) sub' (by decide)
  · exact good_sound (a := 7682) (b := 25085) sub' (by decide)
  · exact good_sound (a := 7682) (b := 25085) sub' (by decide)
  · exact good_sound (a := 7682) (b := 25085) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16355) (b := 28) sub' (by decide)
  · exact good_sound (a := 24547) (b := 28) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29856

theorem PEqualNP.Outside.L_lib_29856 : let N : List (List ℕ) := [[2, 5], [2, 9], [3, 4], [4, 13], [0, 2], [2, 6], [4, 7], [2, 8], [1, 4], [4, 10], [2, 11], [4, 12], [2, 4], [0, 14], [0, 4]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29856.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
