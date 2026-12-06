import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30312

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 6], [6, 11], [0, 13], [5, 12], [1, 8], [2, 9], [1, 2], [2, 3], [5, 6], [0, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 6 ∧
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
  a.testBit 2 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [16, 0, 0, 17, 1, 12, 16, 16, 16, 0, 18, 13, 16, 14]), (2, [19, 20, 0, 0, 0, 21, 2, 22, 23, 24, 25, 26, 27, 28]), (11, [29, 3, 30, 4, 30, 0, 0, 31, 32, 33, 7, 0, 34, 11]), (13, [0, 0, 35, 36, 35, 37, 37, 38, 39, 40, 41, 35, 37, 0]), (10, [42, 42, 0, 0, 5, 42, 42, 42, 42, 42, 0, 6, 42, 42]), (3, [43, 44, 45, 0, 0, 46, 0, 47, 48, 49, 50, 51, 52, 53]), (3, [54, 44, 45, 0, 0, 46, 0, 55, 56, 57, 50, 58, 59, 53]), (13, [0, 0, 35, 60, 35, 61, 61, 38, 39, 40, 8, 35, 61, 0]), (1, [62, 0, 0, 63, 9, 62, 62, 62, 62, 62, 0, 10, 62, 62]), (3, [64, 44, 65, 0, 0, 46, 0, 66, 67, 68, 69, 70, 71, 53]), (3, [72, 44, 65, 0, 0, 46, 0, 73, 74, 75, 69, 76, 77, 53]), (5, [0, 78, 79, 80, 79, 0, 81, 82, 83, 84, 85, 79, 81, 0]), (11, [29, 86, 87, 87, 87, 0, 0, 31, 32, 33, 88, 0, 34, 89]), (4, [90, 91, 92, 93, 0, 94, 0, 95, 96, 97, 98, 0, 99, 100]), (11, [29, 86, 87, 87, 87, 0, 0, 31, 32, 33, 88, 0, 34, 15]), (5, [0, 101, 102, 102, 102, 0, 81, 82, 83, 84, 103, 102, 81, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(10302, 5057), (10294, 5065), (10294, 6089), (389, 15482), (6, 15345), (8230, 7121), (388, 15483), (260, 15611), (516, 15611), (1028, 15345), (10278, 5073), (4485, 11386), (8198, 7153), (2453, 13418), (2068, 14315), (2452, 13419), (2324, 13547), (2580, 13547), (6549, 9322), (10292, 6091), (2070, 12392), (2078, 12384), (10676, 5195), (10548, 5323), (10804, 5323), (2070, 13416), (2076, 14307), (397, 15474), (14, 15345), (12, 16371), (8238, 7121), (396, 15475)]
private def lf_1 : List (Nat × Nat) := [(268, 15603), (524, 15603), (1036, 15345), (2060, 14323), (4493, 11378), (8206, 7153), (397, 15458), (396, 15459), (268, 15587), (524, 15587), (2060, 13297), (4493, 11362), (3092, 12392), (3100, 12384), (3100, 13283), (3092, 13291), (397, 14450), (12, 15347), (396, 14451), (268, 14579), (524, 14579), (1036, 15347), (3084, 13299), (4493, 10354), (397, 14434), (396, 14435), (268, 14563), (524, 14563), (3084, 13297), (4493, 10338), (10645, 5226), (2100, 6091)]
private def lf_2 : List (Nat × Nat) := [(10262, 4200), (10270, 4192), (2484, 5195), (2356, 5323), (2612, 5323), (10262, 5224), (2078, 13281), (2076, 13281), (3100, 13281), (10270, 5089), (405, 13418), (30, 15329), (20, 16363), (28, 15329), (8254, 7105), (404, 13419), (276, 13547), (532, 13547), (1052, 15329), (4501, 9322), (8222, 7137), (2110, 13249), (2108, 13249), (3132, 13249)]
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 1 (extend g_0 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 12 (extend g_0 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_0 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 14 (extend g_0 9 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10302) (b := 5057) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10294) (b := 5065) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact sound deg 2 12 _ sub' cert_1
  · exact good_sound (a := 10302) (b := 5057) sub' (by decide)
  · exact good_sound (a := 10302) (b := 5057) sub' (by decide)
  · exact good_sound (a := 10302) (b := 5057) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10294) (b := 6089) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 10302) (b := 5057) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_3

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30312

theorem PEqualNP.Outside.L_lib_30312 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 6], [6, 11], [0, 13], [5, 12], [1, 8], [2, 9], [1, 2], [2, 3], [5, 6], [0, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30312.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
