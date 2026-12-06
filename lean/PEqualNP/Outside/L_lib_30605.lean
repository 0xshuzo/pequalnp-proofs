import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30605

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [6, 7], [7, 18], [19, 20], [9, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [7, 8], [8, 9, 20], [8, 9], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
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
  a.testBit 0 && b.testBit 18 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [0, 0, 11, 1, 12, 2, 13, 3, 14, 4, 0, 15, 16, 17, 18, 19, 20, 21, 14, 22, 23, 14]), (14, [24, 24, 0, 0, 25, 26, 27, 28, 29, 30, 29, 24, 31, 32, 0, 33, 34, 35, 29, 36, 37, 29]), (16, [38, 38, 38, 38, 0, 0, 39, 40, 41, 42, 41, 38, 43, 38, 44, 45, 0, 46, 41, 47, 48, 41]), (5, [49, 49, 49, 49, 50, 0, 0, 0, 51, 52, 51, 49, 53, 49, 54, 49, 55, 56, 51, 57, 58, 51]), (5, [49, 49, 49, 49, 50, 0, 0, 0, 59, 5, 59, 49, 53, 49, 54, 49, 55, 56, 59, 60, 61, 59]), (16, [62, 62, 62, 62, 0, 0, 63, 64, 64, 6, 64, 62, 65, 62, 66, 67, 0, 68, 64, 64, 69, 64]), (14, [70, 70, 0, 0, 71, 72, 73, 74, 74, 7, 74, 70, 75, 76, 0, 77, 78, 79, 74, 74, 80, 74]), (20, [81, 81, 81, 81, 81, 81, 82, 83, 0, 0, 8, 81, 84, 81, 85, 81, 86, 87, 83, 83, 0, 10]), (6, [88, 88, 88, 88, 88, 88, 0, 0, 89, 90, 9, 88, 91, 88, 92, 88, 93, 94, 0, 95, 96, 97]), (9, [0, 98, 99, 100, 101, 102, 103, 104, 104, 0, 0, 105, 106, 107, 108, 109, 110, 111, 104, 104, 104, 104]), (21, [112, 112, 112, 112, 112, 112, 113, 114, 114, 0, 0, 112, 115, 112, 116, 112, 117, 118, 114, 114, 114, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(567979, 2491732), (567983, 2491728), (567999, 2360640), (568063, 2360576), (570027, 2493780), (567979, 2495828), (576171, 2499924), (567979, 2508116), (600751, 2524496), (567983, 2557264), (567999, 2491712), (1092351, 2884864), (568063, 3409152), (18435, 4163576), (559789, 2516306), (551587, 2590040), (559805, 2385218), (551555, 2590072), (559869, 2385154), (27139, 4163064), (30723, 4163576), (26627, 4163576), (584355, 2557272), (617123, 2524504), (559805, 2516290), (551427, 3638776), (1075715, 3114488), (75791, 3934176), (527029, 2483530), (633487, 2360672), (527093, 2483466), (109071, 3933664)]
private def lf_1 : List (Nat × Nat) := [(112655, 3934176), (124943, 3934176), (108559, 3934176), (527029, 2614602), (633359, 3409376), (1157647, 2885088), (43055, 3934080), (43071, 3934080), (658133, 2483498), (43583, 3933568), (47167, 3934080), (59455, 3934080), (108607, 3934080), (174143, 3934080), (567871, 3409280), (1092159, 2884992), (1710805, 2401578), (1186517, 2925866), (662229, 3450154), (75791, 3934080), (137781, 2991562), (137781, 2958730), (112655, 3934080), (124943, 3934080), (108559, 3934080), (6709, 3122634), (137781, 4040074), (18435, 3934080), (104973, 2909618), (104973, 2909602), (236093, 2909634), (236093, 2901378)]
private def lf_2 : List (Nat × Nat) := [(30723, 3934080), (26627, 3934080), (72205, 2942370), (39469, 3106258), (104973, 3040674), (236093, 3958146), (1091839, 2361088), (43583, 1835200), (43583, 1835136), (1620223, 2361088), (1632511, 2361088), (1681663, 2361088), (43583, 1966272), (43135, 3934080), (2235221, 1877162), (137813, 2925994), (47231, 3934080), (59519, 3934080), (108671, 3934080), (174207, 3934080), (662101, 3450282), (1186389, 2925994), (2234965, 1877162), (236669, 803714), (1617067, 2491220), (11383, 4031368), (1617071, 2491216), (175199, 3933088), (1617087, 2360128), (44159, 3933056), (234621, 805762), (1617067, 2495316)]
private def lf_3 : List (Nat × Nat) := [(236669, 811904), (44159, 3949440), (207967, 3965856), (44159, 3998592), (1617087, 2491200), (3713279, 263936), (43583, 3932608), (43583, 3932544), (3717375, 263936), (3729663, 263936), (3778815, 263936), (43583, 4063680)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 10 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 5 (extend g_s1 5 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 43055) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 43055) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 43055) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 43055) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 43071) (b := 3934080) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1710805) (b := 2401578) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_3
  · exact good_sound (a := 1710805) (b := 2401578) sub' (by decide)
  · exact good_sound (a := 43055) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 47167) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 43055) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 59455) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 43055) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 108607) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 174143) (b := 3934080) sub' (by decide)
  · exact good_sound (a := 1710805) (b := 2401578) sub' (by decide)
  · exact good_sound (a := 1186517) (b := 2925866) sub' (by decide)
  · exact good_sound (a := 662229) (b := 3450154) sub' (by decide)
  · exact good_sound (a := 1710805) (b := 2401578) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 567979) (b := 2491732) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 567983) (b := 2491728) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 567999) (b := 2360640) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 568063) (b := 2360576) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 570027) (b := 2493780) sub' (by decide)
  · exact good_sound (a := 567979) (b := 2495828) sub' (by decide)
  · exact good_sound (a := 576171) (b := 2499924) sub' (by decide)
  · exact good_sound (a := 567979) (b := 2508116) sub' (by decide)
  · exact good_sound (a := 600751) (b := 2524496) sub' (by decide)
  · exact good_sound (a := 567983) (b := 2557264) sub' (by decide)
  · exact good_sound (a := 567999) (b := 2491712) sub' (by decide)
  · exact good_sound (a := 568063) (b := 2360576) sub' (by decide)
  · exact good_sound (a := 1092351) (b := 2884864) sub' (by decide)
  · exact good_sound (a := 568063) (b := 3409152) sub' (by decide)
  · exact good_sound (a := 568063) (b := 2360576) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30605

theorem PEqualNP.Outside.L_lib_30605 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [6, 7], [7, 18], [19, 20], [9, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [7, 8], [8, 9, 20], [8, 9], [9, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30605.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
