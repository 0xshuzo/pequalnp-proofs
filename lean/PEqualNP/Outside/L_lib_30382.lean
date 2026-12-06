import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30382

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [4, 14], [5, 6], [15, 16], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [6, 7, 16], [6, 7], [7, 8], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 12 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 12, 2, 13, 0, 0, 14, 9, 15, 16, 17, 18, 13, 10, 0, 19, 20, 21, 11]), (18, [0, 22, 23, 24, 25, 26, 27, 27, 0, 28, 29, 30, 24, 31, 24, 32, 33, 34, 0]), (10, [35, 0, 0, 36, 37, 38, 35, 35, 35, 39, 0, 3, 36, 40, 36, 41, 42, 43, 44]), (18, [0, 22, 4, 24, 45, 46, 47, 47, 0, 48, 49, 50, 24, 51, 24, 52, 53, 54, 0]), (1, [55, 0, 56, 5, 57, 58, 59, 59, 59, 55, 60, 0, 0, 61, 8, 62, 63, 64, 65]), (12, [66, 67, 0, 0, 68, 69, 6, 70, 71, 72, 73, 74, 0, 75, 76, 77, 78, 79, 80]), (13, [81, 82, 83, 0, 0, 84, 7, 85, 86, 87, 88, 89, 83, 0, 90, 91, 92, 93, 94]), (4, [95, 96, 97, 98, 0, 0, 0, 99, 100, 101, 102, 103, 97, 97, 98, 104, 105, 106, 107]), (3, [108, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 117, 118, 110, 0, 119, 120, 121, 122]), (16, [123, 124, 125, 126, 125, 126, 0, 0, 127, 128, 129, 130, 126, 125, 126, 126, 0, 131, 132]), (2, [133, 134, 0, 0, 135, 136, 133, 133, 133, 133, 137, 134, 138, 0, 139, 140, 141, 142, 143]), (7, [144, 145, 146, 147, 148, 149, 150, 0, 0, 151, 152, 153, 147, 154, 147, 155, 156, 157, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(9173, 22538), (11223, 20488), (149834, 374453), (271061, 22794), (9685, 23050), (9173, 23562), (9173, 22536), (182602, 341685), (215370, 308917), (271061, 153866), (140117, 383146), (270548, 24075), (142167, 381096), (262352, 32271), (295136, 32271), (262336, 32271), (271060, 23563), (271572, 23051), (272596, 22027), (270544, 24079), (295104, 32271), (327872, 32271), (393408, 32271), (1473, 28684), (141654, 382633), (2001, 28684), (34785, 28684), (1985, 28684), (10193, 20492), (34753, 28684), (67521, 28684), (133057, 28684)]
private def lf_1 : List (Nat × Nat) := [(264129, 28684), (262352, 28684), (295136, 28684), (262336, 28684), (140629, 383658), (140117, 384170), (140117, 383144), (270544, 20492), (295104, 28684), (327872, 28684), (393408, 28684), (963, 28684), (139606, 384681), (979, 28684), (33763, 28684), (450, 28684), (1987, 28684), (9171, 20492), (33731, 28684), (66499, 28684), (132035, 28684), (263107, 28684), (474, 7681), (989, 6146), (147790, 368305), (131418, 368289), (131418, 269953), (262877, 6402), (1501, 6658), (987, 7168), (987, 6144), (147790, 376497)]
private def lf_2 : List (Nat × Nat) := [(131418, 384673), (131418, 368257), (131418, 335489), (262877, 137474), (474, 269825), (474, 15877), (4057, 12294), (987, 12292), (131931, 372900), (131931, 274564), (265945, 12550), (1499, 12804), (987, 15364), (987, 14340), (987, 28676), (131931, 372868), (131931, 340100), (265945, 143622), (987, 274436), (49642, 15893), (9157, 22554), (50155, 12308), (11207, 20504), (181099, 274580), (271045, 22810), (50667, 12820), (50155, 15380), (50155, 14356), (213867, 307348), (181099, 340116), (271045, 153882), (50155, 274452)]
private def lf_3 : List (Nat × Nat) := [(16850, 15885), (9173, 6154), (17363, 12300), (148307, 372908), (133963, 372916), (148307, 274572), (271061, 6410), (17875, 12812), (17363, 15372), (17363, 14348), (11223, 4104), (166731, 340148), (199499, 307380), (271061, 137482), (17363, 274444), (18890, 112181), (9173, 120874), (19403, 110644), (11223, 118824), (271061, 121130), (19915, 111156), (19403, 111668), (9173, 120872), (271061, 252202), (18890, 374325), (965, 28680), (3015, 28680), (3031, 28680), (35815, 28680), (4039, 28680), (3035, 4100), (133466, 382629)]
private def lf_4 : List (Nat × Nat) := [(35783, 28680), (68551, 28680), (134087, 28680), (265159, 28680), (8917, 284938), (140117, 121002), (8404, 286475), (142167, 118952), (208, 294671), (32992, 294671), (192, 294671), (8916, 285963), (9428, 285451), (10452, 284427), (8400, 286479), (32960, 294671), (65728, 294671), (131264, 294671)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 14 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 10 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1473) (b := 28684) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141654) (b := 382633) sub' (by decide)
  · exact good_sound (a := 2001) (b := 28684) sub' (by decide)
  · exact good_sound (a := 34785) (b := 28684) sub' (by decide)
  · exact good_sound (a := 1473) (b := 28684) sub' (by decide)
  · exact good_sound (a := 1473) (b := 28684) sub' (by decide)
  · exact good_sound (a := 1473) (b := 28684) sub' (by decide)
  · exact good_sound (a := 1985) (b := 28684) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 141654) (b := 382633) sub' (by decide)
  · exact good_sound (a := 10193) (b := 20492) sub' (by decide)
  · exact good_sound (a := 141654) (b := 382633) sub' (by decide)
  · exact good_sound (a := 34753) (b := 28684) sub' (by decide)
  · exact good_sound (a := 67521) (b := 28684) sub' (by decide)
  · exact good_sound (a := 133057) (b := 28684) sub' (by decide)
  · exact good_sound (a := 264129) (b := 28684) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_0 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 10 (extend g_0 14 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 11 (extend g_0 14 18) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 9173) (b := 22538) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 11223) (b := 20488) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 149834) (b := 374453) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 271061) (b := 22794) sub' (by decide)
  · exact good_sound (a := 9685) (b := 23050) sub' (by decide)
  · exact good_sound (a := 9173) (b := 23562) sub' (by decide)
  · exact good_sound (a := 9173) (b := 22536) sub' (by decide)
  · exact good_sound (a := 11223) (b := 20488) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 182602) (b := 341685) sub' (by decide)
  · exact good_sound (a := 215370) (b := 308917) sub' (by decide)
  · exact good_sound (a := 271061) (b := 153866) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30382

theorem PEqualNP.Outside.L_lib_30382 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 14], [5, 6], [15, 16], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [6, 7, 16], [6, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30382.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
