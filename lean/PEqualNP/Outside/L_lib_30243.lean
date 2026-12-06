import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30243

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 37, 1, 38, 4, 0, 0, 5, 25, 39, 40, 41, 42]), (11, [43, 44, 2, 44, 0, 0, 45, 44, 44, 44, 44, 0, 46]), (10, [47, 47, 0, 0, 48, 47, 49, 50, 50, 51, 0, 3, 52]), (3, [53, 54, 55, 0, 0, 56, 57, 55, 55, 55, 54, 0, 58]), (11, [59, 60, 60, 60, 0, 0, 61, 60, 60, 60, 60, 0, 62]), (12, [0, 0, 63, 6, 63, 13, 63, 63, 63, 63, 15, 21, 0]), (4, [64, 65, 66, 7, 0, 0, 0, 66, 66, 66, 65, 10, 12]), (10, [67, 67, 0, 0, 8, 67, 68, 69, 69, 70, 0, 71, 72]), (0, [0, 0, 73, 74, 9, 75, 76, 0, 77, 78, 79, 80, 81]), (11, [82, 83, 83, 83, 0, 0, 84, 83, 83, 83, 83, 0, 85]), (10, [67, 67, 0, 0, 11, 67, 68, 69, 69, 70, 0, 71, 72]), (3, [86, 86, 87, 0, 0, 86, 88, 87, 87, 87, 86, 0, 89]), (6, [0, 90, 91, 92, 91, 93, 0, 91, 91, 91, 94, 95, 0]), (4, [96, 97, 66, 97, 0, 0, 0, 66, 66, 66, 97, 97, 14]), (6, [0, 90, 91, 92, 91, 93, 0, 91, 91, 91, 94, 95, 0]), (1, [98, 0, 0, 99, 16, 98, 18, 100, 100, 101, 0, 102, 19]), (11, [103, 17, 104, 104, 0, 0, 105, 104, 104, 104, 106, 0, 107]), (0, [0, 0, 108, 74, 83, 75, 109, 0, 110, 111, 112, 80, 113]), (4, [114, 115, 116, 116, 0, 0, 0, 116, 116, 116, 117, 116, 118]), (0, [0, 0, 119, 120, 121, 75, 122, 0, 123, 124, 125, 80, 20]), (6, [0, 126, 126, 126, 126, 127, 0, 126, 126, 126, 126, 126, 0]), (3, [128, 128, 129, 0, 0, 128, 22, 129, 129, 130, 128, 0, 23]), (4, [131, 132, 133, 132, 0, 0, 0, 133, 133, 133, 132, 134, 135]), (0, [0, 0, 136, 74, 137, 75, 138, 0, 139, 140, 79, 80, 24]), (6, [0, 126, 126, 126, 126, 141, 0, 126, 126, 126, 126, 126, 0]), (11, [142, 143, 26, 143, 0, 0, 144, 143, 31, 145, 143, 0, 146]), (9, [147, 0, 0, 148, 149, 150, 27, 151, 151, 0, 152, 153, 30]), (0, [0, 0, 28, 74, 84, 75, 109, 0, 154, 155, 79, 80, 113]), (10, [47, 47, 0, 0, 48, 47, 49, 156, 156, 51, 0, 29, 52]), (3, [157, 158, 55, 0, 0, 157, 158, 55, 55, 55, 158, 0, 158]), (6, [0, 159, 91, 160, 91, 161, 0, 91, 91, 91, 162, 163, 0]), (0, [0, 0, 108, 74, 83, 75, 109, 0, 32, 36, 79, 80, 113])]
private def br_1 : List (Nat × List Nat) := [(10, [47, 47, 0, 0, 48, 47, 49, 164, 33, 51, 0, 35, 52]), (12, [0, 0, 63, 69, 63, 165, 63, 63, 63, 63, 34, 166, 0]), (1, [98, 0, 0, 99, 104, 98, 167, 168, 100, 101, 0, 102, 169]), (3, [170, 171, 55, 0, 0, 170, 172, 55, 55, 55, 171, 0, 139]), (9, [173, 0, 0, 174, 175, 173, 155, 151, 151, 0, 176, 177, 178])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(3114, 5077), (2088, 6103), (3626, 4565), (3112, 5079), (2080, 6111), (7210, 981), (52, 3979), (52, 3978), (52, 8139), (52, 8075), (1059, 2956), (1075, 2956), (1123, 2956), (52, 1922), (1571, 2444), (5155, 2956), (52, 1931), (52, 1930), (3107, 908), (44, 8147), (52, 6091), (52, 6027), (48, 3983), (48, 3982), (48, 8143), (48, 8079), (3115, 5076), (7274, 917), (6248, 1942), (3115, 916), (1059, 7132), (1123, 2972)]
private def lf_1 : List (Nat × Nat) := [(4216, 1922), (1571, 6620), (3107, 5084), (5155, 2972), (2093, 6098), (2089, 6102), (33, 8158), (97, 3998), (2349, 5330), (2605, 5330), (3113, 5078), (2081, 6110), (4129, 3998), (5234, 2957), (49, 3982), (49, 8142), (49, 8078), (1067, 2964), (1075, 908), (1075, 5068), (1075, 5004), (3178, 5013), (3115, 980), (2152, 6039), (96, 8095), (3176, 5015), (2144, 6047), (4192, 3999), (4192, 3998), (35, 8156), (2091, 6100), (5236, 898)]
private def lf_2 : List (Nat × Nat) := [(547, 7644), (2083, 6108), (4210, 2957), (51, 2956), (51, 8140), (51, 3980), (51, 8076), (53, 3978), (97, 3982), (309, 3210), (565, 3210), (3117, 5074), (4129, 3982), (4194, 2973), (7272, 918), (99, 2972), (99, 3996), (99, 8092), (53, 4994), (57, 4994), (49, 4994), (97, 4994), (309, 4226), (565, 4226), (1077, 4994), (4129, 4062), (96, 4995), (1067, 7124), (6240, 1934), (1579, 6612), (6240, 1951), (6240, 1950)]
private def lf_3 : List (Nat × Nat) := [(1131, 916), (1131, 2964), (1131, 7060), (53, 6026), (49, 6030), (97, 6030), (309, 5258), (565, 5258), (96, 6031), (308, 3211), (308, 3210), (308, 7371), (308, 3722), (308, 7307), (4214, 897), (2856, 5335), (816, 3214), (800, 7391), (55, 896), (3880, 4311), (2848, 5343), (865, 3214), (609, 3470), (53, 6082), (45, 8146), (53, 6090), (118, 4993), (120, 4993), (96, 8079), (1140, 4993), (2144, 4993), (309, 1154)]
private def lf_4 : List (Nat × Nat) := [(4192, 3982), (6240, 1922), (99, 2956), (309, 130), (4131, 2956), (301, 7378), (309, 1162), (309, 5322), (545, 7646), (55, 2952), (561, 3470), (55, 3976), (55, 2944), (4641, 3470)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 37 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 37
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 4 1 (extend g_0 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 5 (extend g_0 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 25 (extend g_0 5 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3114) (b := 5077) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 2088) (b := 6103) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_2
  · exact sound deg 6 25 _ sub' cert_3
  · exact good_sound (a := 3626) (b := 4565) sub' (by decide)
  · exact good_sound (a := 3112) (b := 5079) sub' (by decide)
  · exact good_sound (a := 2080) (b := 6111) sub' (by decide)
  · exact good_sound (a := 7210) (b := 981) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30243

theorem PEqualNP.Outside.L_lib_30243 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30243.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
