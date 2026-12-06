import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30279

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[4, 12], [2, 8], [3, 10], [0, 4], [5, 6], [1, 7], [5, 7], [1, 14], [2, 9], [2, 3], [3, 11], [0, 3], [4, 13], [4, 5], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 6 ∧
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
  a.testBit 0 && b.testBit 6 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [10, 0, 11, 1, 2, 0, 7, 0, 8, 9, 12, 13, 10, 10, 14]), (9, [15, 16, 0, 0, 17, 15, 16, 16, 16, 0, 18, 19, 15, 15, 16]), (9, [15, 20, 0, 0, 3, 15, 20, 20, 20, 0, 18, 19, 15, 15, 20]), (13, [21, 22, 23, 24, 0, 0, 4, 25, 26, 27, 28, 29, 21, 0, 30]), (3, [0, 31, 31, 0, 0, 5, 31, 31, 31, 31, 31, 31, 32, 33, 31]), (4, [34, 35, 36, 6, 0, 0, 0, 37, 38, 39, 40, 41, 42, 43, 44]), (11, [0, 45, 45, 0, 46, 45, 45, 45, 45, 45, 45, 0, 47, 48, 45]), (4, [49, 50, 51, 52, 0, 0, 0, 53, 54, 55, 56, 57, 58, 59, 60]), (1, [61, 0, 0, 62, 63, 61, 64, 64, 0, 65, 66, 67, 61, 61, 64]), (8, [68, 69, 0, 70, 71, 68, 69, 69, 0, 0, 72, 73, 68, 68, 69])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(12321, 20446), (15397, 17370), (15393, 17374), (14369, 18398), (31781, 986), (13091, 19676), (57, 17346), (12329, 17362), (16163, 16604), (15139, 17628), (49, 17346), (12289, 20478), (12303, 112), (12301, 17394), (12297, 17394), (12431, 112), (12557, 112), (12809, 112), (13321, 17394), (14337, 18430), (28687, 112), (49, 20430), (49, 32718), (49, 28622), (17, 20462), (787, 19692), (3093, 17386), (19605, 874), (785, 19694), (529, 19950), (3089, 17390), (2065, 18414)]
private def lf_1 : List (Nat × Nat) := [(4113, 20462), (8209, 20462), (19477, 1002), (25, 20454), (13099, 19668), (25, 32742), (25, 28646), (17, 96), (31, 96), (29, 96), (25, 96), (159, 96), (285, 96), (537, 96), (1049, 96), (2065, 96), (4113, 96), (8209, 96), (16415, 96), (12323, 19676), (15653, 16602), (12589, 16594), (317, 16578), (15653, 17114), (15395, 16604), (14371, 17628), (12579, 19676), (569, 16834), (15909, 16858), (12841, 16850), (15651, 16604), (14627, 17628)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 2 1 (extend g_0 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 5 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_0 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 9 (extend g_0 5 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12321) (b := 20446) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 15397) (b := 17370) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact sound deg 6 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact sound deg 2 7 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact sound deg 2 8 _ sub' cert_3
  · exact sound deg 2 9 _ sub' cert_4
  · exact good_sound (a := 15393) (b := 17374) sub' (by decide)
  · exact good_sound (a := 14369) (b := 18398) sub' (by decide)
  · exact good_sound (a := 12321) (b := 20446) sub' (by decide)
  · exact good_sound (a := 12321) (b := 20446) sub' (by decide)
  · exact good_sound (a := 31781) (b := 986) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30279

theorem PEqualNP.Outside.L_lib_30279 : let N : List (List ℕ) := [[4, 12], [2, 8], [3, 10], [0, 4], [5, 6], [1, 7], [5, 7], [1, 14], [2, 9], [2, 3], [3, 11], [0, 3], [4, 13], [4, 5], [1, 2]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30279.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
