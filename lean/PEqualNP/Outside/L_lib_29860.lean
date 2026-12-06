import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29860

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 2], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 12 ∧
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
  a.testBit 1 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [16, 0, 0, 16, 16, 16, 16, 16, 16, 16, 0, 17, 16, 1]), (9, [18, 0, 2, 18, 18, 18, 18, 18, 18, 0, 0, 19, 18, 9]), (11, [3, 20, 0, 4, 5, 21, 22, 23, 24, 25, 26, 0, 0, 27]), (2, [0, 28, 0, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 0]), (0, [0, 0, 39, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48, 39]), (3, [49, 0, 50, 0, 0, 6, 51, 52, 53, 54, 55, 56, 49, 50]), (4, [57, 58, 0, 57, 0, 0, 7, 59, 60, 61, 62, 63, 57, 64]), (2, [0, 28, 0, 8, 65, 66, 67, 68, 69, 70, 71, 37, 72, 0]), (0, [0, 0, 73, 0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]), (11, [10, 20, 0, 11, 12, 21, 22, 23, 24, 25, 26, 0, 0, 27]), (2, [0, 28, 0, 29, 30, 31, 32, 33, 34, 35, 84, 37, 38, 0]), (0, [0, 0, 39, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48, 39]), (3, [49, 0, 50, 0, 0, 13, 51, 52, 53, 54, 55, 56, 49, 50]), (4, [57, 58, 0, 57, 0, 0, 14, 59, 60, 61, 62, 63, 57, 64]), (2, [0, 28, 0, 15, 65, 66, 67, 68, 69, 70, 84, 37, 72, 0]), (0, [0, 0, 73, 0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8198, 6137), (8198, 8185), (8198, 5113), (8198, 7161), (2050, 14333), (2082, 12317), (2242, 12317), (2178, 12413), (2818, 12413), (2562, 12797), (3074, 13309), (10242, 6141), (6, 14329), (2051, 6140), (2051, 6132), (2051, 6116), (2051, 6084), (2051, 6020), (2051, 5892), (2051, 5636), (2051, 5124), (2054, 14329), (2051, 4100), (2058, 12293), (2058, 14325), (2058, 14309), (2058, 14277), (2058, 14213), (2058, 14085), (2058, 13829), (2058, 13317), (8198, 6145)]
private def lf_1 : List (Nat × Nat) := [(8198, 4097), (8198, 4105), (2098, 12301), (2098, 14285), (2098, 14221), (2098, 14093), (2098, 13837), (2098, 13325), (8198, 6153), (8198, 4121), (2066, 14317), (2194, 12397), (2834, 12397), (2578, 12781), (3090, 13293), (8198, 6169), (10258, 6125), (22, 14313), (38, 14297), (2098, 6084), (2098, 6020), (2098, 5892), (2098, 5636), (2098, 5124), (2098, 4100), (2098, 12293), (14, 14321), (14, 14305), (14, 14273), (14, 14209), (14, 14081), (14, 13825)]
private def lf_2 : List (Nat × Nat) := [(14, 13313), (14, 16369), (14, 4097), (14, 12289), (1030, 13305)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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

private def g_s1 : Graph := extend g_0 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 9 (extend g_s1 9 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 7161) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5113) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_1

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8198) (b := 8185) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6137) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29860

theorem PEqualNP.Outside.L_lib_29860 : let N : List (List ℕ) := [[1, 3], [2, 11], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29860.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
