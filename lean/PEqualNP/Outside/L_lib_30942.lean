import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30942

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 3], [3, 12], [4, 5], [13, 14], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2], [3, 4], [5, 6, 14, 15], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 14 ∧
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
  a.testBit 0 && b.testBit 14 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [6, 1, 7, 2, 8, 0, 0, 9, 3, 10, 4, 11, 12, 13, 14, 14, 0, 15, 5]), (18, [0, 0, 16, 17, 18, 19, 20, 19, 20, 19, 20, 21, 22, 23, 20, 20, 20, 19, 0]), (1, [24, 0, 0, 0, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 35, 37, 38]), (6, [39, 40, 41, 42, 43, 44, 0, 0, 0, 45, 46, 47, 48, 49, 50, 50, 50, 44, 51]), (8, [52, 53, 54, 55, 56, 57, 58, 57, 0, 0, 0, 59, 60, 61, 58, 58, 58, 57, 62]), (10, [0, 63, 64, 65, 66, 67, 68, 67, 68, 67, 0, 69, 70, 71, 68, 68, 68, 67, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(112661, 411626), (747, 126996), (751, 122896), (113301, 410986), (113173, 411114), (747, 129044), (751, 126992), (751, 122880), (8959, 114688), (244373, 279914), (131755, 390484), (110615, 411624), (131759, 386384), (106527, 411616), (139967, 378176), (131755, 392532), (131759, 390480), (131759, 386368), (3, 122904), (133805, 386386), (739, 122904), (707, 122904), (643, 122904), (771, 122904), (515, 122904), (1027, 122904), (2051, 122904), (133805, 390482), (8931, 114712), (142013, 378178), (33507, 90136), (131779, 122904)]
private def lf_1 : List (Nat × Nat) := [(262147, 122904), (14421, 509866), (113429, 147562), (131755, 127060), (111383, 147560), (131759, 122960), (107295, 147552), (14933, 509354), (113429, 410730), (131755, 129108), (131759, 127056), (131759, 122944), (139967, 114752), (113429, 409706), (14677, 509610), (113685, 147946), (131755, 127316), (111639, 147944), (131759, 123216), (107551, 147936), (139967, 115008), (131755, 129364), (131759, 127312), (131759, 123200), (113685, 410090), (374805, 149482), (131755, 128340), (372759, 149480), (131759, 124240), (368671, 149472), (139967, 116032), (131755, 130388)]
private def lf_2 : List (Nat × Nat) := [(131759, 128336), (131759, 124224)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30942

theorem PEqualNP.Outside.L_lib_30942 : let N : List (List ℕ) := [[1, 11], [2, 3], [3, 12], [4, 5], [13, 14], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2], [3, 4], [5, 6, 14, 15], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30942.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
