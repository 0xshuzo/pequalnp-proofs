import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29731

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 7 ∧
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
  a.testBit 5 && b.testBit 7 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [63, 1, 64, 2, 64, 0, 0, 64, 64, 64, 64, 34, 64, 0, 65, 62]), (15, [0, 0, 66, 67, 66, 68, 68, 66, 66, 66, 66, 69, 66, 66, 70, 0]), (15, [0, 0, 66, 3, 66, 68, 68, 66, 66, 66, 66, 69, 66, 66, 70, 0]), (6, [0, 4, 71, 26, 71, 72, 0, 71, 71, 71, 71, 73, 71, 71, 74, 0]), (12, [75, 76, 77, 5, 77, 0, 11, 77, 77, 77, 77, 17, 0, 0, 78, 79]), (1, [80, 0, 0, 0, 6, 81, 81, 82, 82, 83, 8, 84, 10, 85, 86, 87]), (11, [88, 7, 89, 89, 0, 0, 90, 89, 89, 89, 89, 0, 91, 92, 93, 94]), (0, [0, 0, 95, 96, 97, 98, 98, 0, 99, 100, 101, 102, 103, 104, 105, 106]), (10, [107, 107, 108, 0, 0, 107, 107, 108, 108, 108, 0, 109, 9, 110, 111, 112]), (4, [113, 114, 115, 116, 0, 0, 117, 115, 115, 115, 115, 116, 0, 118, 119, 120]), (4, [121, 114, 122, 122, 0, 0, 123, 122, 122, 122, 122, 122, 0, 124, 125, 126]), (1, [80, 0, 0, 0, 12, 81, 81, 82, 82, 83, 14, 84, 16, 127, 86, 87]), (11, [88, 13, 89, 89, 0, 0, 90, 89, 89, 89, 89, 0, 91, 92, 93, 94]), (0, [0, 0, 95, 96, 97, 98, 98, 0, 99, 100, 101, 102, 103, 128, 105, 106]), (10, [107, 107, 108, 0, 0, 107, 107, 108, 108, 108, 0, 109, 15, 129, 111, 112]), (4, [113, 114, 115, 116, 0, 0, 117, 115, 115, 115, 115, 116, 0, 118, 119, 120]), (4, [121, 114, 122, 122, 0, 0, 123, 122, 122, 122, 122, 122, 0, 124, 125, 126]), (1, [80, 0, 0, 0, 18, 81, 81, 82, 82, 83, 19, 84, 25, 85, 86, 87]), (3, [130, 130, 131, 0, 0, 130, 130, 131, 131, 131, 131, 0, 132, 133, 134, 135]), (3, [130, 130, 136, 0, 0, 130, 130, 136, 136, 137, 20, 0, 138, 139, 134, 140]), (0, [0, 0, 141, 96, 142, 98, 98, 0, 143, 144, 21, 102, 145, 104, 105, 106]), (2, [146, 147, 0, 0, 148, 22, 149, 150, 150, 150, 0, 148, 148, 151, 152, 153]), (9, [154, 0, 0, 155, 155, 23, 156, 157, 157, 0, 155, 155, 155, 155, 158, 159]), (10, [160, 107, 108, 0, 0, 160, 160, 108, 108, 108, 0, 109, 24, 110, 111, 112]), (4, [113, 161, 115, 116, 0, 0, 117, 115, 115, 115, 115, 116, 0, 118, 119, 120]), (4, [121, 114, 122, 122, 0, 0, 123, 122, 122, 122, 122, 122, 0, 124, 125, 126]), (1, [80, 0, 0, 0, 27, 80, 80, 162, 162, 83, 29, 84, 32, 33, 86, 87]), (11, [163, 28, 89, 89, 0, 0, 90, 89, 89, 89, 89, 0, 91, 92, 164, 94]), (0, [0, 0, 95, 96, 97, 98, 98, 0, 99, 100, 101, 102, 103, 128, 105, 106]), (10, [107, 107, 108, 0, 0, 107, 107, 108, 108, 108, 0, 109, 30, 31, 111, 112]), (4, [165, 166, 115, 116, 0, 0, 117, 115, 115, 115, 115, 116, 0, 118, 167, 120]), (12, [168, 169, 77, 110, 77, 0, 129, 77, 77, 77, 77, 110, 0, 0, 170, 171])]
private def br_1 : List (Nat × List Nat) := [(4, [165, 166, 122, 122, 0, 0, 123, 122, 122, 122, 122, 122, 0, 124, 167, 126]), (12, [168, 169, 85, 85, 85, 0, 127, 85, 85, 85, 85, 85, 0, 0, 170, 172]), (15, [0, 0, 66, 35, 66, 68, 68, 66, 66, 66, 66, 59, 66, 66, 70, 0]), (6, [0, 36, 71, 46, 71, 72, 0, 71, 71, 71, 71, 56, 71, 71, 74, 0]), (1, [80, 0, 0, 0, 37, 81, 81, 82, 82, 83, 38, 173, 44, 45, 86, 87]), (3, [174, 174, 131, 0, 0, 174, 174, 131, 131, 131, 131, 0, 175, 176, 177, 135]), (3, [174, 174, 136, 0, 0, 174, 174, 136, 136, 178, 39, 0, 179, 180, 177, 181]), (0, [0, 0, 141, 96, 142, 98, 98, 0, 143, 144, 40, 182, 145, 183, 105, 106]), (2, [146, 147, 0, 0, 184, 41, 149, 150, 150, 150, 0, 184, 184, 184, 152, 153]), (9, [154, 0, 0, 155, 185, 42, 156, 157, 157, 0, 155, 185, 185, 185, 158, 159]), (11, [186, 101, 187, 187, 0, 0, 188, 187, 187, 187, 43, 0, 189, 190, 191, 192]), (10, [160, 107, 108, 0, 0, 160, 160, 108, 108, 108, 0, 193, 194, 195, 111, 112]), (4, [121, 114, 122, 122, 0, 0, 123, 122, 122, 122, 122, 122, 0, 124, 125, 126]), (11, [196, 197, 198, 198, 0, 0, 199, 198, 198, 198, 198, 0, 200, 197, 201, 202]), (1, [80, 0, 0, 0, 47, 80, 80, 162, 162, 83, 48, 173, 54, 55, 86, 87]), (3, [174, 174, 131, 0, 0, 203, 203, 131, 131, 131, 131, 0, 175, 176, 177, 135]), (3, [174, 174, 136, 0, 0, 203, 203, 136, 136, 178, 49, 0, 179, 180, 177, 181]), (0, [0, 0, 141, 96, 142, 98, 98, 0, 143, 144, 50, 182, 145, 183, 105, 106]), (2, [204, 147, 0, 0, 184, 51, 149, 150, 150, 150, 0, 184, 184, 184, 205, 153]), (9, [206, 0, 0, 155, 185, 52, 156, 157, 157, 0, 155, 185, 185, 185, 207, 159]), (11, [208, 101, 187, 187, 0, 0, 188, 187, 187, 187, 53, 0, 189, 190, 209, 192]), (10, [160, 107, 108, 0, 0, 160, 160, 108, 108, 108, 0, 193, 194, 195, 111, 112]), (4, [165, 166, 122, 122, 0, 0, 123, 122, 122, 122, 122, 122, 0, 124, 167, 126]), (11, [210, 211, 198, 198, 0, 0, 199, 198, 198, 198, 198, 0, 212, 211, 213, 202]), (3, [214, 215, 215, 0, 0, 174, 174, 215, 215, 215, 215, 0, 57, 58, 216, 217]), (4, [218, 219, 219, 219, 0, 0, 220, 219, 219, 219, 219, 221, 0, 222, 223, 224]), (12, [225, 226, 226, 226, 226, 0, 227, 226, 226, 226, 226, 139, 0, 0, 228, 229]), (3, [174, 174, 230, 0, 0, 174, 174, 230, 230, 178, 230, 0, 60, 61, 177, 181]), (4, [231, 232, 115, 232, 0, 0, 233, 115, 115, 115, 115, 221, 0, 222, 234, 235]), (12, [236, 237, 77, 237, 77, 0, 238, 77, 77, 77, 77, 139, 0, 0, 239, 240]), (6, [0, 241, 71, 242, 71, 243, 0, 71, 71, 244, 71, 245, 71, 71, 246, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(34922, 14229), (2155, 14228), (34922, 30613), (18475, 47060), (34920, 14230), (32864, 16286), (34912, 14238), (49248, 16286), (18475, 14292), (96, 16286), (2144, 14238), (16480, 16286), (2154, 6037), (34920, 6038), (2155, 6036), (2154, 22421), (2154, 38805), (99, 16284), (98, 16284), (32888, 898), (611, 15772), (2147, 14236), (8291, 8092), (16483, 16284), (32867, 16284), (114, 3981), (115, 3980), (16435, 36812), (115, 16268), (115, 12172), (114, 20365), (115, 36748)]
private def lf_1 : List (Nat × Nat) := [(1141, 2954), (18473, 47062), (113, 3982), (97, 16286), (1397, 2186), (1653, 2186), (1137, 2958), (2145, 14238), (4193, 3982), (8289, 8094), (16481, 16286), (32865, 16286), (1123, 15260), (123, 1924), (3171, 13212), (9315, 7068), (17507, 15260), (33891, 15260), (2154, 1941), (34920, 1942), (2155, 1940), (5219, 2972), (21539, 35804), (5219, 11164), (2154, 18325), (5219, 35740), (4194, 3997), (4195, 3996), (20515, 36828), (4195, 12188), (4194, 20381), (4195, 36764)]
private def lf_2 : List (Nat × Nat) := [(24611, 40924), (8289, 3982), (25635, 39900), (107, 8084), (115, 1932), (115, 14220), (115, 10124), (16491, 8084), (115, 34700), (1139, 908), (619, 7572), (1139, 13196), (8299, 8084), (32875, 8084), (18477, 47058), (113, 1934), (18733, 46290), (18989, 46290), (4193, 1934), (122, 901), (1129, 902), (1131, 7060), (17449, 33734), (123, 900), (17449, 41926), (122, 17285), (1129, 33670), (102, 16281), (103, 16280), (16423, 49112), (103, 896), (102, 32665)]
private def lf_3 : List (Nat × Nat) := [(103, 49048), (1121, 15262), (5217, 2974), (120, 898), (32882, 3981), (32882, 20365), (2152, 1943), (2152, 1942), (2152, 18327), (2152, 6039), (2152, 6038), (2152, 22423), (9315, 39836), (8291, 40860), (18467, 47068), (107, 16276), (16435, 47052), (16435, 42956), (16491, 16276), (619, 15764), (17459, 46028), (17459, 41932), (32875, 16276), (2145, 1934), (8289, 1934), (1131, 15252), (103, 15248), (1138, 2957), (1139, 2956), (17459, 35788), (1139, 15244), (1139, 11148)]
private def lf_4 : List (Nat × Nat) := [(1138, 19341), (1139, 35724), (123, 3972), (123, 16260), (123, 12164), (8290, 3981), (32888, 11138), (8291, 3980), (24611, 36812), (32888, 15234), (8290, 20365), (8291, 36748), (104, 16278), (120, 903), (120, 17287), (120, 897), (120, 17281), (33906, 2957), (33906, 19341), (120, 11139), (120, 11138), (120, 15234), (120, 27523), (2144, 1935), (2144, 1934), (2144, 18319), (2144, 34703), (2144, 1951), (2144, 1950), (20523, 4052), (4203, 3988), (4203, 12180)]
private def lf_5 : List (Nat × Nat) := [(2144, 18335), (2144, 34719), (2144, 6047), (2144, 6046), (24619, 8148), (2144, 22431), (2144, 38815), (34912, 1934), (34912, 1951), (34912, 1950), (20523, 36820), (34912, 18335), (4203, 36756), (34912, 6047), (34912, 6046), (24619, 40916), (34912, 22431), (8299, 40852), (2154, 46997), (2152, 46999), (96, 49055), (2666, 46485), (2144, 47007), (16480, 49055)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 63 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 63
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
private theorem cert_0 : check 2 1 (extend g_0 13 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 3

private def g_s2 : Graph := extend g_s1 15 3

private def g_s3 : Graph := extend g_s2 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 5 (extend g_s3 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 11 (extend g_s3 12 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 18 (extend g_s4 1 4) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_s5 3 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 107) (b := 8084) sub' (by decide)
  · exact good_sound (a := 107) (b := 8084) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 107) (b := 8084) sub' (by decide)
  · exact good_sound (a := 107) (b := 8084) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact good_sound (a := 619) (b := 7572) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 1139) (b := 13196) sub' (by decide)
  · exact good_sound (a := 8299) (b := 8084) sub' (by decide)
  · exact good_sound (a := 16491) (b := 8084) sub' (by decide)
  · exact good_sound (a := 32875) (b := 8084) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_s4 1 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 18 _ sub' cert_3
  · exact good_sound (a := 98) (b := 16284) sub' (by decide)
  · exact good_sound (a := 98) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32888) (b := 898) sub' (by decide)
  · exact good_sound (a := 32888) (b := 898) sub' (by decide)
  · exact good_sound (a := 611) (b := 15772) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2147) (b := 14236) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_5
  · exact good_sound (a := 8291) (b := 8092) sub' (by decide)
  · exact good_sound (a := 16483) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32867) (b := 16284) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2154) (b := 6037) sub' (by decide)
  · exact good_sound (a := 34920) (b := 6038) sub' (by decide)
  · exact good_sound (a := 2155) (b := 6036) sub' (by decide)
  · exact sound deg 4 5 _ sub' cert_1
  · exact good_sound (a := 2155) (b := 6036) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 11 _ sub' cert_2
  · exact good_sound (a := 2155) (b := 6036) sub' (by decide)
  · exact good_sound (a := 2155) (b := 6036) sub' (by decide)
  · exact good_sound (a := 2155) (b := 6036) sub' (by decide)
  · exact good_sound (a := 2155) (b := 6036) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2154) (b := 22421) sub' (by decide)
  · exact good_sound (a := 2154) (b := 38805) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 26 (extend g_s2 6 3) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact sound deg 4 26 _ sub' cert_6
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 96) (b := 16286) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 2144) (b := 14238) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 16480) (b := 16286) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 32864) (b := 16286) sub' (by decide)
  · exact good_sound (a := 32864) (b := 16286) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 34912) (b := 14238) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 49248) (b := 16286) sub' (by decide)
  · exact absurd rfl hne

private def g_s6 : Graph := extend g_0 13 11

private def g_s7 : Graph := extend g_s6 15 3

private def g_s8 : Graph := extend g_s7 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 37 (extend g_s8 1 4) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 39 (extend g_s9 3 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 107) (b := 16276) sub' (by decide)
  · exact good_sound (a := 107) (b := 16276) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 107) (b := 16276) sub' (by decide)
  · exact good_sound (a := 107) (b := 16276) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact good_sound (a := 619) (b := 15764) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_8
  · exact absurd (by decide) hn
  · exact good_sound (a := 17459) (b := 46028) sub' (by decide)
  · exact good_sound (a := 17459) (b := 41932) sub' (by decide)
  · exact good_sound (a := 16491) (b := 16276) sub' (by decide)
  · exact good_sound (a := 32875) (b := 16276) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 44 (extend g_s8 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 45 (extend g_s8 1 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 37 _ sub' cert_7
  · exact good_sound (a := 98) (b := 16284) sub' (by decide)
  · exact good_sound (a := 98) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32888) (b := 898) sub' (by decide)
  · exact good_sound (a := 32888) (b := 898) sub' (by decide)
  · exact good_sound (a := 611) (b := 15772) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 18467) (b := 47068) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_9
  · exact sound deg 2 45 _ sub' cert_10
  · exact good_sound (a := 16483) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32867) (b := 16284) sub' (by decide)

private def g_s10 : Graph := extend g_s7 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 47 (extend g_s10 1 4) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 49 (extend g_s11 3 10) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 107) (b := 16276) sub' (by decide)
  · exact good_sound (a := 107) (b := 16276) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 104) (b := 16278) sub' (by decide)
  · exact good_sound (a := 104) (b := 16278) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact good_sound (a := 1139) (b := 908) sub' (by decide)
  · exact good_sound (a := 619) (b := 15764) sub' (by decide)
  · exact sound deg 6 49 _ sub' cert_12
  · exact absurd (by decide) hn
  · exact good_sound (a := 17459) (b := 46028) sub' (by decide)
  · exact good_sound (a := 17459) (b := 41932) sub' (by decide)
  · exact good_sound (a := 16491) (b := 16276) sub' (by decide)
  · exact good_sound (a := 32875) (b := 16276) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 54 (extend g_s10 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 55 (extend g_s10 1 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 47 _ sub' cert_11
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact good_sound (a := 99) (b := 16284) sub' (by decide)
  · exact good_sound (a := 120) (b := 898) sub' (by decide)
  · exact good_sound (a := 120) (b := 898) sub' (by decide)
  · exact good_sound (a := 611) (b := 15772) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 18467) (b := 47068) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_13
  · exact sound deg 2 55 _ sub' cert_14
  · exact good_sound (a := 16483) (b := 16284) sub' (by decide)
  · exact good_sound (a := 32867) (b := 16284) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 56 (extend g_s7 6 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 96) (b := 16286) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact sound deg 3 56 _ sub' cert_15
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 18475) (b := 14292) sub' (by decide)
  · exact good_sound (a := 16480) (b := 16286) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 59 (extend g_s6 15 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 32864) (b := 16286) sub' (by decide)
  · exact good_sound (a := 32864) (b := 16286) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact sound deg 3 59 _ sub' cert_16
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 18475) (b := 47060) sub' (by decide)
  · exact good_sound (a := 49248) (b := 16286) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 62 (extend g_0 13 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34922) (b := 14229) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2155) (b := 14228) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2155) (b := 14228) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2155) (b := 14228) sub' (by decide)
  · exact good_sound (a := 2155) (b := 14228) sub' (by decide)
  · exact good_sound (a := 2155) (b := 14228) sub' (by decide)
  · exact good_sound (a := 2155) (b := 14228) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2155) (b := 14228) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34922) (b := 30613) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_17

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29731

theorem PEqualNP.Outside.L_lib_29731 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29731.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
