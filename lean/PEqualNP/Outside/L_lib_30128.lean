import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30128

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 8 ∧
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
  a.testBit 5 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [31, 1, 32, 2, 32, 0, 0, 33, 32, 32, 14, 21, 0, 34]), (6, [0, 0, 35, 36, 35, 37, 0, 38, 35, 35, 39, 40, 35, 41]), (6, [0, 0, 35, 3, 35, 37, 0, 38, 35, 35, 11, 40, 35, 41]), (10, [42, 42, 0, 0, 4, 42, 42, 43, 44, 45, 0, 46, 10, 47]), (11, [48, 5, 49, 49, 0, 0, 50, 51, 49, 49, 7, 0, 52, 53]), (7, [54, 0, 55, 56, 57, 54, 54, 0, 0, 6, 58, 59, 60, 61]), (9, [62, 0, 0, 63, 64, 62, 62, 65, 66, 0, 67, 68, 69, 70]), (1, [71, 0, 0, 8, 72, 73, 73, 74, 75, 76, 0, 77, 78, 79]), (7, [54, 0, 55, 56, 57, 54, 54, 0, 0, 9, 80, 59, 60, 61]), (9, [81, 0, 0, 82, 83, 81, 81, 65, 66, 0, 82, 82, 84, 85]), (4, [86, 87, 88, 88, 0, 0, 89, 90, 88, 88, 87, 88, 0, 91]), (1, [92, 0, 0, 93, 12, 94, 94, 95, 96, 97, 0, 77, 13, 98]), (2, [99, 100, 0, 0, 0, 101, 101, 102, 103, 103, 104, 105, 106, 107]), (4, [108, 109, 110, 110, 0, 0, 111, 112, 110, 110, 113, 110, 0, 114]), (6, [0, 0, 35, 36, 35, 37, 0, 38, 35, 35, 15, 40, 35, 41]), (1, [71, 0, 0, 115, 16, 73, 73, 74, 96, 76, 0, 116, 20, 79]), (11, [117, 17, 118, 118, 0, 0, 119, 120, 118, 118, 72, 0, 121, 122]), (2, [99, 100, 0, 0, 0, 18, 123, 102, 103, 103, 104, 124, 125, 107]), (7, [54, 0, 126, 127, 57, 54, 54, 0, 0, 19, 128, 59, 60, 61]), (9, [62, 0, 0, 129, 129, 62, 62, 130, 131, 0, 129, 129, 129, 70]), (4, [108, 109, 110, 110, 0, 0, 111, 112, 110, 110, 113, 110, 0, 114]), (3, [132, 132, 22, 0, 0, 132, 132, 133, 25, 134, 132, 0, 27, 135]), (10, [42, 42, 0, 0, 136, 42, 42, 43, 23, 45, 0, 137, 138, 47]), (6, [0, 0, 139, 139, 140, 37, 0, 38, 35, 35, 24, 141, 142, 41]), (1, [92, 0, 0, 93, 143, 94, 94, 95, 144, 97, 0, 145, 146, 98]), (7, [54, 0, 147, 56, 148, 54, 54, 0, 0, 26, 80, 149, 150, 61]), (9, [151, 0, 0, 152, 153, 151, 151, 65, 66, 0, 154, 155, 156, 157]), (7, [54, 0, 158, 56, 159, 54, 54, 0, 0, 28, 80, 160, 30, 61]), (9, [151, 0, 0, 63, 161, 151, 151, 65, 66, 0, 162, 163, 29, 157]), (4, [164, 165, 166, 167, 0, 0, 168, 169, 166, 166, 170, 171, 0, 172]), (4, [164, 173, 166, 173, 0, 0, 174, 169, 166, 166, 173, 171, 0, 172])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3178, 5013), (3179, 4884), (3179, 5012), (3178, 13205), (11307, 4948), (2152, 5910), (96, 7966), (11307, 5076), (3176, 4886), (2144, 5918), (8288, 7966), (1123, 6940), (1251, 6940), (120, 1794), (1635, 6428), (3171, 4892), (9315, 6940), (1138, 2957), (1139, 2828), (9267, 2892), (1139, 2956), (1139, 6924), (1138, 11149), (225, 7966), (245, 3850), (10409, 5974), (241, 3854), (1265, 2830), (2273, 5918), (4321, 3854), (8417, 7966), (737, 7454)]
private def lf_1 : List (Nat × Nat) := [(10921, 5462), (753, 3342), (119, 896), (119, 768), (1777, 2318), (2785, 4380), (4833, 3342), (8929, 7454), (99, 7964), (115, 3852), (98, 7964), (227, 7964), (120, 770), (611, 7452), (2147, 4892), (4195, 3852), (8291, 7964), (11433, 4950), (737, 7452), (119, 3848), (753, 3340), (119, 7944), (8929, 7452), (5218, 2973), (2152, 1814), (5219, 2844), (13347, 2908), (5219, 2972), (5218, 11165), (99, 6940), (10283, 5972), (98, 6940)]
private def lf_2 : List (Nat × Nat) := [(227, 6940), (1140, 770), (611, 6428), (8291, 6940), (114, 901), (1144, 774), (1124, 6938), (115, 900), (115, 772), (115, 1796), (3172, 4890), (8243, 5956), (114, 9093), (4194, 2973), (3176, 790), (4195, 2844), (12323, 3932), (4195, 2972), (4195, 3868), (4194, 11165), (2155, 5908), (2147, 5916), (114, 2957), (115, 2828), (8243, 3916), (115, 2956), (115, 7948), (114, 11149), (8243, 1860), (1144, 2822), (115, 5892), (229, 7962)]
private def lf_3 : List (Nat × Nat) := [(2281, 5910), (9381, 4946), (103, 7960), (103, 896), (103, 768), (1131, 6932), (1259, 6932), (1643, 6420), (9323, 6932), (1139, 780), (3171, 780), (5219, 780), (108, 1794), (112, 1806), (2144, 1806), (4192, 1806), (115, 780), (1132, 770), (2147, 780), (4195, 780), (245, 1802), (241, 1806), (2273, 1806), (4321, 1806), (737, 6428), (119, 776), (753, 268), (119, 1800), (2785, 268), (4833, 268), (8929, 6428), (8373, 5962)]
private def lf_4 : List (Nat × Nat) := [(8369, 5966), (10401, 5982), (8881, 5454), (11945, 4438), (10913, 5470), (3178, 917), (4833, 3358), (3179, 788), (4833, 2332), (12961, 3422), (3179, 916), (4833, 3356), (5227, 2836), (3178, 9109), (4321, 3870), (12449, 3934)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 31 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 31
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 12 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 11 (extend g_s1 6 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact good_sound (a := 96) (b := 7966) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 11307) (b := 5076) sub' (by decide)
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_2
  · exact good_sound (a := 2144) (b := 5918) sub' (by decide)
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact good_sound (a := 8288) (b := 7966) sub' (by decide)

private def g_s2 : Graph := extend g_0 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 15 (extend g_s2 6 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact good_sound (a := 2152) (b := 5910) sub' (by decide)
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact good_sound (a := 96) (b := 7966) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 11307) (b := 5076) sub' (by decide)
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_3
  · exact good_sound (a := 2144) (b := 5918) sub' (by decide)
  · exact good_sound (a := 11307) (b := 4948) sub' (by decide)
  · exact good_sound (a := 8288) (b := 7966) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 21 (extend g_0 12 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3178) (b := 5013) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 3179) (b := 4884) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 3179) (b := 4884) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3179) (b := 5012) sub' (by decide)
  · exact good_sound (a := 3179) (b := 4884) sub' (by decide)
  · exact good_sound (a := 3179) (b := 4884) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 5 21 _ sub' cert_4
  · exact absurd rfl hne
  · exact good_sound (a := 3178) (b := 13205) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30128

theorem PEqualNP.Outside.L_lib_30128 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30128.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
