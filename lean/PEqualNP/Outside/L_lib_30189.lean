import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30189

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 5], [5, 10], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [5, 11], [5, 6], [6, 13], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 13 ∧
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
  a.testBit 3 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [49, 1, 49, 21, 49, 0, 0, 49, 49, 49, 49, 0, 50, 49, 24]), (2, [51, 2, 0, 0, 0, 52, 53, 51, 51, 51, 19, 20, 54, 51, 53]), (10, [55, 3, 55, 56, 56, 0, 9, 55, 55, 55, 0, 0, 57, 55, 15]), (9, [58, 0, 0, 4, 7, 59, 60, 58, 58, 0, 8, 61, 62, 58, 60]), (12, [63, 64, 5, 65, 65, 65, 0, 66, 67, 68, 69, 70, 0, 0, 71]), (14, [0, 0, 6, 72, 72, 72, 72, 73, 74, 75, 76, 77, 78, 79, 0]), (1, [80, 0, 0, 0, 81, 82, 83, 80, 80, 80, 84, 85, 86, 80, 83]), (12, [63, 64, 87, 65, 65, 65, 0, 66, 67, 68, 69, 70, 0, 0, 71]), (4, [88, 89, 90, 91, 0, 0, 92, 88, 88, 88, 0, 93, 94, 88, 95]), (9, [58, 0, 0, 10, 13, 96, 97, 58, 58, 0, 14, 98, 62, 58, 97]), (12, [63, 64, 11, 65, 65, 65, 0, 66, 67, 68, 69, 70, 0, 0, 71]), (14, [0, 0, 12, 72, 72, 72, 72, 73, 74, 75, 76, 77, 78, 79, 0]), (1, [80, 0, 0, 0, 81, 99, 83, 80, 80, 80, 84, 85, 86, 80, 83]), (12, [63, 64, 87, 65, 65, 65, 0, 66, 67, 68, 69, 70, 0, 0, 71]), (4, [88, 89, 90, 91, 0, 0, 92, 88, 88, 88, 0, 93, 94, 88, 95]), (6, [0, 100, 16, 101, 101, 101, 0, 17, 18, 102, 103, 104, 105, 106, 0]), (9, [107, 0, 0, 108, 108, 109, 97, 107, 107, 0, 110, 111, 112, 107, 113]), (0, [0, 0, 114, 115, 115, 116, 117, 0, 118, 119, 120, 121, 122, 123, 124]), (9, [58, 0, 0, 125, 125, 125, 125, 126, 125, 0, 127, 128, 129, 58, 97]), (4, [88, 130, 88, 91, 0, 0, 131, 88, 88, 132, 0, 133, 94, 88, 134]), (10, [55, 135, 55, 136, 136, 0, 137, 55, 55, 138, 0, 0, 57, 55, 139]), (2, [51, 140, 0, 0, 0, 141, 140, 51, 51, 51, 22, 23, 54, 51, 140]), (4, [88, 130, 88, 91, 0, 0, 131, 88, 88, 132, 0, 142, 94, 88, 134]), (10, [55, 135, 55, 136, 136, 0, 137, 55, 55, 138, 0, 0, 57, 55, 139]), (2, [51, 25, 0, 0, 0, 143, 144, 51, 51, 51, 30, 31, 54, 51, 32]), (6, [0, 145, 26, 101, 101, 101, 0, 27, 28, 146, 103, 104, 105, 147, 0]), (9, [107, 0, 0, 148, 148, 149, 150, 107, 107, 0, 151, 152, 112, 107, 113]), (0, [0, 0, 153, 154, 154, 155, 156, 0, 157, 158, 159, 160, 122, 123, 124]), (7, [161, 0, 162, 163, 163, 164, 165, 0, 0, 29, 166, 167, 168, 161, 169]), (9, [170, 0, 0, 125, 125, 125, 125, 170, 125, 0, 171, 172, 173, 170, 174]), (4, [88, 130, 88, 91, 0, 0, 131, 88, 88, 132, 0, 175, 94, 88, 134]), (10, [55, 135, 55, 136, 136, 0, 137, 55, 55, 138, 0, 0, 57, 55, 139])]
private def br_1 : List (Nat × List Nat) := [(10, [55, 176, 55, 56, 56, 0, 33, 55, 55, 177, 0, 0, 57, 55, 41]), (6, [0, 178, 34, 179, 179, 179, 0, 36, 38, 180, 181, 182, 183, 147, 0]), (1, [184, 0, 0, 0, 185, 186, 35, 184, 184, 184, 187, 188, 189, 184, 190]), (12, [191, 192, 83, 65, 65, 65, 0, 193, 194, 195, 69, 70, 0, 0, 71]), (0, [0, 0, 196, 37, 197, 198, 156, 0, 199, 200, 159, 160, 122, 123, 124]), (1, [201, 0, 0, 0, 202, 203, 204, 204, 204, 205, 206, 207, 208, 201, 209]), (9, [58, 0, 0, 210, 210, 210, 210, 211, 210, 0, 212, 213, 214, 58, 39]), (7, [161, 0, 215, 40, 216, 217, 165, 0, 0, 174, 166, 167, 168, 161, 169]), (1, [218, 0, 0, 0, 219, 220, 221, 218, 221, 222, 223, 224, 225, 218, 226]), (6, [0, 178, 42, 179, 179, 179, 0, 44, 46, 180, 181, 182, 183, 147, 0]), (1, [184, 0, 0, 0, 185, 227, 43, 184, 184, 184, 187, 188, 189, 184, 190]), (12, [191, 192, 83, 65, 65, 65, 0, 193, 194, 195, 69, 70, 0, 0, 71]), (0, [0, 0, 196, 45, 197, 155, 156, 0, 199, 200, 159, 160, 122, 123, 124]), (1, [201, 0, 0, 0, 202, 228, 204, 204, 204, 205, 206, 207, 208, 201, 209]), (9, [58, 0, 0, 210, 210, 210, 210, 211, 210, 0, 212, 213, 214, 58, 47]), (7, [161, 0, 215, 48, 216, 164, 165, 0, 0, 174, 166, 167, 168, 161, 169]), (1, [218, 0, 0, 0, 219, 229, 221, 218, 221, 222, 223, 224, 225, 218, 226])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(16490, 12181), (16490, 16277), (16506, 9093), (3098, 29669), (3098, 25541), (16506, 13189), (16490, 10133), (1048, 25543), (16490, 14229), (16506, 9089), (1050, 29665), (1050, 25537), (1050, 31713), (16506, 13185), (5049, 24646), (4138, 28629), (4152, 25543), (5048, 24647), (4920, 24775), (4664, 25031), (5176, 25543), (6200, 25543), (20522, 12245), (16504, 9095), (17400, 8199), (17272, 8327), (17016, 8583), (17528, 9095), (18552, 9095), (20600, 9095), (4156, 24640), (16508, 9091)]
private def lf_1 : List (Nat × Nat) := [(16492, 12179), (19548, 13219), (4156, 25539), (16508, 12163), (16508, 11139), (16508, 13187), (4140, 28625), (16490, 9109), (26, 32737), (28, 32737), (24, 32743), (16474, 16289), (2074, 30689), (16490, 13205), (16410, 16353), (17498, 13217), (3098, 25537), (17498, 15265), (17500, 13219), (106, 26517), (120, 9095), (618, 26005), (1144, 9095), (2168, 9095), (4216, 9095), (3098, 8256), (124, 9089), (18329, 8262), (3098, 29665), (124, 26497), (17434, 15329), (124, 13185)]
private def lf_2 : List (Nat × Nat) := [(124, 25473), (234, 25621), (17433, 9158), (3098, 28769), (3098, 24641), (234, 26389), (234, 26133), (250, 25601), (17434, 14433), (250, 12289), (250, 8193), (250, 24577), (888, 8327), (1016, 8199), (1912, 8327), (2936, 8327), (4984, 8327), (26, 32741), (16474, 16293), (538, 32229), (2074, 30693), (16410, 16357), (1050, 31717), (1048, 31719), (17498, 15269), (1562, 31205), (17434, 15333), (3096, 25543), (3096, 29671), (2072, 30695), (19546, 13221), (19482, 9157)]
private def lf_3 : List (Nat × Nat) := [(106, 28565), (618, 28053), (19482, 8256), (20377, 8262), (3164, 13217), (19482, 9153), (124, 28545), (124, 27521), (234, 27669), (19481, 9158), (3290, 12321), (19482, 8257), (234, 28437), (234, 28181), (250, 27649), (250, 26625), (380, 8321), (874, 27797), (19609, 9030), (3420, 12449), (19482, 8385), (380, 27777), (380, 26753), (380, 12417), (380, 24705), (380, 8833), (380, 28289), (380, 27265), (380, 12929), (380, 25217), (18522, 14245), (1050, 25541)]
private def lf_4 : List (Nat × Nat) := [(1562, 25029), (122, 25477), (120, 25479), (634, 24965), (1144, 25479), (2168, 25479), (4216, 25479), (124, 9091), (108, 28563), (1116, 13219), (124, 28547), (124, 27523), (124, 13187), (124, 25475), (4541, 24642), (4154, 25541), (4540, 24643), (4412, 24771), (4666, 25029), (250, 24581), (234, 27665), (1242, 12321), (250, 25349), (250, 25093), (508, 8195), (492, 27667), (1500, 12323), (19481, 9154), (508, 8707), (508, 27651), (508, 26627), (508, 12291)]
private def lf_5 : List (Nat × Nat) := [(508, 24579), (888, 24711), (1016, 24583), (1912, 24711), (2936, 24711), (4984, 24711), (890, 24709), (364, 27793), (1372, 12449), (380, 8323), (364, 27795), (1372, 12451), (19609, 9026), (380, 25219), (380, 27779), (380, 26755), (380, 12419), (380, 24707), (3164, 13219), (3548, 12323), (3420, 12451)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 49 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 49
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

private def g_s1 : Graph := extend g_0 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 19 (extend g_s1 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s1 2 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3098) (b := 29669) sub' (by decide)
  · exact good_sound (a := 3098) (b := 25541) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_1
  · exact sound deg 2 20 _ sub' cert_2
  · exact good_sound (a := 16506) (b := 13189) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact good_sound (a := 3098) (b := 25541) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 21 (extend g_0 11 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 25 (extend g_s2 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 30 (extend g_s2 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 31 (extend g_s2 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 32 (extend g_s2 2 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact sound deg 4 25 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19546) (b := 13221) sub' (by decide)
  · exact good_sound (a := 19482) (b := 9157) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_5
  · exact sound deg 2 31 _ sub' cert_6
  · exact good_sound (a := 16506) (b := 13189) sub' (by decide)
  · exact good_sound (a := 16506) (b := 9093) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_7

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_3
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16490) (b := 16277) sub' (by decide)
  · exact good_sound (a := 16490) (b := 12181) sub' (by decide)
  · exact node_2 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30189

theorem PEqualNP.Outside.L_lib_30189 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 5], [5, 10], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [5, 11], [5, 6], [6, 13], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30189.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
