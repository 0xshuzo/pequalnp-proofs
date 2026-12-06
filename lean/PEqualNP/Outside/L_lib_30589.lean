import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30589

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [7, 8], [9, 10, 17], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 14 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 13, 2, 14, 3, 0, 0, 0, 15, 4, 16, 5, 17, 18, 19, 20, 21, 22]), (9, [0, 23, 24, 25, 24, 26, 24, 26, 27, 0, 0, 24, 28, 29, 26, 30, 31, 32]), (12, [33, 0, 0, 34, 35, 33, 36, 33, 37, 33, 38, 39, 0, 40, 33, 41, 42, 43]), (2, [44, 45, 0, 0, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 46, 55, 56, 57]), (7, [58, 59, 60, 61, 60, 62, 60, 0, 0, 0, 63, 60, 64, 65, 62, 66, 67, 68]), (14, [69, 70, 6, 71, 0, 0, 72, 73, 74, 75, 76, 7, 77, 78, 0, 79, 80, 81]), (12, [33, 0, 0, 34, 82, 33, 83, 33, 84, 33, 85, 39, 0, 40, 33, 86, 42, 43]), (12, [33, 0, 0, 34, 8, 33, 9, 33, 10, 33, 11, 39, 0, 40, 33, 12, 42, 43]), (2, [46, 87, 0, 0, 0, 88, 89, 46, 90, 46, 91, 52, 46, 92, 46, 93, 94, 95]), (4, [96, 97, 97, 98, 0, 0, 0, 99, 100, 101, 102, 97, 103, 104, 105, 106, 107, 108]), (15, [109, 110, 110, 110, 110, 111, 110, 0, 0, 112, 113, 110, 114, 115, 111, 0, 116, 117]), (17, [118, 119, 119, 119, 119, 120, 119, 120, 119, 0, 0, 119, 121, 122, 120, 119, 123, 0]), (6, [124, 125, 125, 125, 125, 126, 0, 0, 127, 128, 129, 125, 130, 131, 126, 0, 132, 133])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(68565, 24618), (69078, 16424), (2773, 222506), (68565, 25642), (68565, 28714), (69078, 24616), (69086, 16416), (2773, 255274), (134101, 91178), (68565, 156714), (101717, 25258), (2772, 28715), (101718, 17064), (101726, 17056), (68564, 28715), (101717, 29354), (101718, 25256), (101332, 28715), (167262, 82592), (101726, 148128), (101726, 21153), (101718, 21161), (72657, 16428), (72641, 16444), (72449, 16444), (7169, 16444), (6144, 255998), (101718, 29353), (105345, 16444), (167262, 86689), (101726, 152225), (2055, 16432)]
private def lf_1 : List (Nat × Nat) := [(2054, 16432), (109914, 21157), (69062, 16432), (68998, 16432), (68870, 16432), (2567, 16432), (3078, 16432), (2052, 260091), (6150, 16432), (10246, 16432), (101766, 16432), (68614, 16432), (134150, 16432), (2261, 26154), (101205, 24746), (2260, 30251), (101718, 16552), (101726, 16544), (101205, 25770), (6356, 26154), (101718, 24744), (35028, 30251), (166741, 91306), (101205, 156842), (2100, 28683), (2100, 24586), (2102, 16392), (2100, 260043), (2100, 227211), (2100, 227083), (2100, 30219), (2100, 29707)]
private def lf_2 : List (Nat × Nat) := [(2100, 28682), (2102, 24584), (2100, 259979), (2100, 226827), (2100, 161291), (6192, 16396), (72641, 16396), (72449, 16396), (7169, 16396), (105345, 16396), (2054, 251889), (2086, 251857), (101702, 21169), (68870, 54001), (3078, 250865), (10246, 251889), (101638, 21233), (68614, 185329), (134150, 119793), (2069, 255978), (2070, 251873), (2078, 251873), (2709, 255338), (68894, 53985), (2581, 255466), (3102, 250849), (6164, 255978), (10270, 251873), (72641, 16400), (101662, 21217), (68638, 185313), (134174, 119777)]
private def lf_3 : List (Nat × Nat) := [(34901, 223146), (34910, 219041), (72449, 49264), (35413, 222634), (35934, 218017), (38996, 223146), (43102, 219041), (101470, 152481), (167006, 86945), (231765, 26282), (166238, 22177), (7169, 246256), (235860, 26282), (239966, 22177), (231774, 22177), (2133, 223146), (2142, 251809), (105345, 16496), (68958, 53921), (2645, 222634), (3166, 250785), (6228, 223146), (10334, 251809), (68702, 185249), (134238, 119713)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30589

theorem PEqualNP.Outside.L_lib_30589 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [7, 8], [9, 10, 17], [9, 10]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30589.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
