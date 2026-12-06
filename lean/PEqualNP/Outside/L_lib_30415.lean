import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30415

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 7], [0, 11], [3, 4], [4, 10], [5, 6], [6, 12], [1, 13], [2, 8], [3, 9], [2, 3], [4, 5], [0, 14], [1, 6], [0, 1], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 11 ∧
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
  a.testBit 1 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [0, 0, 1, 34, 10, 35, 13, 36, 37, 38, 39, 0, 40, 14, 15]), (12, [41, 0, 2, 41, 6, 41, 0, 41, 41, 41, 41, 41, 0, 42, 41]), (10, [43, 43, 3, 43, 0, 0, 44, 43, 43, 45, 0, 46, 5, 47, 46]), (9, [48, 48, 0, 0, 49, 50, 51, 48, 48, 0, 4, 52, 53, 54, 52]), (3, [55, 55, 56, 0, 0, 57, 58, 55, 55, 59, 0, 56, 60, 61, 56]), (5, [62, 63, 64, 62, 64, 0, 0, 62, 62, 65, 62, 64, 0, 66, 64]), (10, [43, 43, 7, 43, 0, 0, 44, 43, 43, 45, 0, 46, 9, 47, 46]), (9, [48, 48, 0, 0, 67, 50, 51, 48, 48, 0, 8, 52, 53, 54, 52]), (3, [55, 55, 56, 0, 0, 68, 58, 55, 55, 59, 0, 56, 69, 61, 56]), (5, [62, 63, 64, 62, 64, 0, 0, 62, 62, 65, 62, 64, 0, 66, 64]), (12, [70, 0, 70, 70, 11, 70, 0, 70, 70, 70, 70, 70, 0, 71, 70]), (10, [43, 43, 72, 43, 0, 0, 44, 43, 43, 45, 0, 72, 12, 47, 72]), (5, [73, 74, 64, 73, 64, 0, 0, 73, 73, 65, 73, 64, 0, 75, 64]), (12, [76, 0, 76, 76, 76, 76, 0, 76, 76, 76, 76, 76, 0, 77, 76]), (6, [78, 0, 78, 78, 78, 78, 0, 78, 78, 78, 78, 78, 78, 0, 78]), (12, [79, 0, 16, 79, 17, 79, 0, 79, 79, 79, 79, 79, 0, 80, 19]), (14, [0, 81, 0, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 0]), (14, [0, 81, 0, 82, 18, 84, 85, 86, 87, 88, 89, 90, 91, 92, 0]), (2, [93, 93, 0, 0, 0, 94, 95, 96, 97, 98, 99, 100, 101, 102, 100]), (10, [43, 43, 20, 43, 0, 0, 44, 43, 43, 45, 0, 103, 21, 47, 22]), (14, [0, 81, 0, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 0]), (5, [115, 116, 64, 115, 64, 0, 0, 115, 115, 65, 115, 64, 0, 117, 64]), (9, [48, 48, 0, 0, 49, 50, 51, 48, 48, 0, 23, 118, 53, 54, 24]), (3, [55, 55, 56, 0, 0, 57, 58, 55, 55, 59, 0, 56, 60, 61, 56]), (8, [119, 119, 25, 0, 120, 121, 122, 119, 0, 0, 29, 123, 124, 125, 30]), (14, [0, 81, 0, 104, 26, 126, 27, 127, 128, 129, 111, 90, 130, 28, 0]), (2, [93, 93, 0, 0, 0, 131, 95, 96, 132, 98, 133, 100, 134, 102, 100]), (4, [135, 136, 137, 135, 0, 0, 0, 135, 135, 138, 135, 137, 139, 140, 137]), (6, [141, 0, 142, 141, 142, 141, 0, 141, 141, 143, 141, 142, 141, 0, 142]), (3, [55, 55, 144, 0, 0, 145, 58, 55, 55, 59, 0, 144, 146, 61, 144]), (14, [0, 81, 0, 104, 31, 126, 32, 127, 128, 129, 111, 90, 130, 33, 0]), (2, [93, 93, 0, 0, 0, 131, 95, 96, 97, 98, 133, 100, 134, 102, 100])]
private def br_1 : List (Nat × List Nat) := [(4, [135, 136, 137, 135, 0, 0, 0, 135, 135, 138, 135, 137, 139, 140, 137]), (6, [141, 0, 142, 141, 142, 141, 0, 141, 141, 143, 141, 142, 141, 0, 142])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(5162, 27605), (4130, 28637), (5546, 26709), (5418, 26837), (5674, 26837), (5154, 27613), (4098, 28669), (86, 24489), (86, 32681), (1419, 22580), (1483, 22580), (1931, 22580), (86, 20361), (9611, 22580), (899, 23612), (979, 23596), (995, 19468), (963, 23612), (1038, 19329), (4995, 19468), (9091, 23612), (395, 22580), (2003, 18444), (2003, 22572), (459, 22580), (907, 22580), (2003, 22540), (8587, 22580), (86, 20393), (54, 32713), (5515, 18484), (5515, 18996)]
private def lf_1 : List (Nat × Nat) := [(86, 28585), (979, 19468), (4142, 28625), (4110, 28657), (82, 24493), (82, 32685), (82, 20365), (82, 20397), (50, 32717), (82, 28589), (66, 24509), (66, 32701), (8194, 24573), (16470, 8105), (16470, 16297), (16386, 16381), (21546, 11221), (16466, 8109), (20514, 12253), (16450, 8125), (21930, 10325), (21802, 10453), (22058, 10453), (21538, 11229), (95, 18432), (20482, 12285), (24578, 8125), (7, 22576), (20518, 12249), (71, 22576), (135, 22576), (775, 22576)]
private def lf_2 : List (Nat × Nat) := [(519, 22576), (21542, 11225), (475, 18436), (20486, 12281), (8199, 22576), (16470, 3977), (87, 23592), (1039, 22576), (1039, 22560), (16450, 3981), (87, 24488), (87, 24360), (87, 24104), (95, 23584), (1039, 18432), (1039, 22528), (24578, 3981), (16470, 4009), (16438, 16329), (16470, 12201), (17422, 2945), (387, 23612), (467, 23596), (483, 19468), (451, 23612), (17422, 2433), (4483, 19468), (8579, 23612), (95, 22560), (95, 19328), (95, 19200), (95, 18944)]
private def lf_3 : List (Nat × Nat) := [(95, 22528), (475, 22564), (263, 22576), (475, 23588), (475, 22532), (16450, 3997), (16406, 16361), (1515, 18452), (1515, 18964), (1515, 22548), (16450, 12189), (24578, 8189), (5547, 18516), (5547, 19028), (1491, 18444), (1491, 22572), (1491, 22540)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 34 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 34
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 1 (extend g_0 1 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 10 (extend g_0 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_0 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 14 (extend g_0 1 13) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_s1 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 17 (extend g_s1 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 19 (extend g_s1 12 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 16 _ sub' cert_4
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact sound deg 3 17 _ sub' cert_5
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16470) (b := 16297) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_6

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 5162) (b := 27605) sub' (by decide)
  · exact sound deg 4 10 _ sub' cert_1
  · exact good_sound (a := 4130) (b := 28637) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 5546) (b := 26709) sub' (by decide)
  · exact good_sound (a := 5418) (b := 26837) sub' (by decide)
  · exact good_sound (a := 5674) (b := 26837) sub' (by decide)
  · exact good_sound (a := 5154) (b := 27613) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4098) (b := 28669) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_3
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30415

theorem PEqualNP.Outside.L_lib_30415 : let N : List (List ℕ) := [[2, 7], [0, 11], [3, 4], [4, 10], [5, 6], [6, 12], [1, 13], [2, 8], [3, 9], [2, 3], [4, 5], [0, 14], [1, 6], [0, 1], [0, 2]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30415.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
