import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29791

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 5], [11, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6, 12], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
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
  a.testBit 1 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 15, 1, 15, 8, 15, 0, 16, 17, 15, 11, 18, 19, 0]), (3, [20, 21, 2, 0, 0, 0, 22, 23, 24, 21, 6, 25, 26, 7]), (9, [27, 28, 0, 0, 29, 30, 31, 32, 33, 0, 3, 34, 35, 36]), (6, [0, 0, 37, 4, 38, 38, 0, 39, 40, 41, 38, 38, 38, 38]), (8, [42, 0, 0, 5, 42, 42, 42, 42, 0, 43, 42, 42, 42, 42]), (2, [44, 45, 0, 0, 46, 47, 48, 49, 50, 51, 0, 52, 53, 54]), (2, [55, 56, 0, 0, 57, 58, 59, 60, 61, 62, 0, 63, 64, 65]), (5, [66, 67, 68, 67, 69, 0, 0, 70, 71, 67, 69, 69, 69, 0]), (3, [72, 73, 73, 0, 0, 0, 74, 75, 76, 77, 9, 78, 79, 10]), (2, [80, 81, 0, 0, 57, 58, 82, 83, 84, 85, 0, 86, 87, 88]), (5, [66, 67, 68, 67, 89, 0, 0, 70, 71, 67, 89, 89, 89, 0]), (2, [80, 81, 0, 0, 90, 12, 82, 83, 84, 85, 0, 86, 87, 13]), (3, [72, 73, 73, 0, 0, 0, 74, 75, 76, 77, 58, 78, 79, 91]), (3, [72, 73, 73, 0, 0, 0, 74, 75, 76, 77, 88, 78, 79, 14]), (5, [66, 92, 68, 93, 89, 0, 0, 94, 95, 96, 89, 89, 89, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8746, 7637), (8874, 7509), (9002, 7381), (10794, 5589), (12842, 3541), (651, 15412), (522, 15861), (586, 15797), (650, 15733), (778, 15605), (2634, 13749), (4682, 11701), (643, 15420), (514, 15869), (2642, 9645), (610, 1036), (578, 15805), (642, 15741), (770, 15613), (2626, 13757), (4674, 11709), (8770, 1036), (8875, 7252), (14, 15472), (9003, 7380), (8875, 7508), (14, 15984), (14, 15857), (14, 16369), (135, 15480), (6, 15865), (2134, 9641)]
private def lf_1 : List (Nat × Nat) := [(8230, 7641), (70, 15801), (134, 15737), (262, 15480), (518, 15865), (2118, 13753), (4166, 11705), (8198, 7673), (135, 1032), (6, 1032), (2134, 1032), (102, 1032), (70, 1032), (134, 1032), (262, 1032), (518, 1032), (2118, 1032), (4166, 1032), (8198, 1032), (8778, 7605), (554, 7637), (8778, 7220), (8206, 7216), (682, 7509), (810, 7381), (143, 15408), (14, 15408), (78, 15408), (142, 15408), (270, 15408), (526, 15408), (2126, 13360)]
private def lf_2 : List (Nat × Nat) := [(4174, 11312), (135, 15416), (6, 15416), (70, 15416), (134, 15416), (262, 15416), (518, 15416), (2118, 13368), (4166, 11320), (8262, 1032), (8270, 7216), (2134, 9256), (102, 9224), (554, 15829), (8262, 7224), (682, 15701), (810, 15573), (8262, 7736)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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
private theorem cert_0 : check 6 1 (extend g_0 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 8 (extend g_0 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 11 (extend g_0 13 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8746) (b := 7637) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 8746) (b := 7637) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_1
  · exact good_sound (a := 8746) (b := 7637) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8874) (b := 7509) sub' (by decide)
  · exact good_sound (a := 9002) (b := 7381) sub' (by decide)
  · exact good_sound (a := 8746) (b := 7637) sub' (by decide)
  · exact sound deg 4 11 _ sub' cert_2
  · exact good_sound (a := 10794) (b := 5589) sub' (by decide)
  · exact good_sound (a := 12842) (b := 3541) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29791

theorem PEqualNP.Outside.L_lib_29791 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 5], [11, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6, 12], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29791.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
