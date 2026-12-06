import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30478

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [19, 20], [7, 8], [8, 9], [9, 21], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [6, 7, 20], [6, 7], [9, 10], [0, 10, 23], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 15 && b.testBit 17 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 15 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(21, [10, 1, 11, 2, 12, 3, 12, 7, 12, 0, 0, 13, 14, 15, 16, 17, 18, 12, 12, 19, 20, 0, 21, 22]), (10, [0, 0, 23, 24, 25, 26, 25, 26, 25, 26, 0, 27, 28, 29, 30, 31, 32, 26, 25, 26, 26, 25, 26, 26]), (14, [33, 33, 0, 0, 34, 33, 34, 33, 34, 33, 33, 33, 33, 33, 0, 35, 36, 33, 34, 33, 33, 34, 33, 33]), (17, [37, 38, 39, 40, 0, 0, 41, 42, 43, 44, 45, 46, 47, 48, 49, 4, 50, 0, 51, 52, 53, 54, 55, 56]), (6, [57, 58, 59, 60, 60, 5, 0, 0, 0, 61, 62, 63, 64, 65, 66, 60, 60, 67, 60, 68, 69, 6, 70, 71]), (18, [72, 73, 74, 75, 75, 0, 0, 76, 77, 78, 79, 80, 81, 82, 83, 75, 75, 84, 0, 85, 86, 87, 88, 89]), (8, [90, 91, 92, 93, 94, 95, 94, 95, 0, 0, 96, 97, 98, 99, 100, 101, 102, 95, 94, 95, 95, 0, 103, 104]), (6, [57, 58, 59, 60, 60, 8, 0, 0, 0, 61, 62, 63, 64, 65, 66, 60, 60, 67, 60, 68, 69, 9, 70, 71]), (18, [72, 73, 74, 75, 75, 0, 0, 105, 77, 78, 79, 80, 81, 82, 83, 75, 75, 84, 0, 106, 107, 105, 88, 89]), (8, [90, 91, 92, 93, 94, 95, 94, 95, 0, 0, 96, 97, 98, 99, 100, 101, 102, 95, 94, 95, 95, 0, 103, 104])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2394453, 14378666), (2392404, 14384811), (4819629, 2490704), (2394452, 14382763), (2396500, 14380715), (2400596, 14376619), (2408788, 14368427), (2392400, 14384815), (2457936, 14319279), (5343917, 3014992), (4819629, 3539280), (6588757, 10184362), (10783061, 5990058), (2393428, 14383787), (2400598, 14354088), (4819629, 2491728), (2466138, 14288544), (2395476, 14381739), (2397524, 14379691), (2408790, 14362280), (2400598, 14370472), (2393424, 14383791), (2400598, 14354080), (2457944, 14319267), (4819629, 2516306), (2409810, 14359213), (2483538, 14293677), (2654704, 227343), (2654704, 221198), (2654704, 196620), (2654704, 196616), (4754101, 2319690)]
private def lf_1 : List (Nat × Nat) := [(2654576, 12811919), (4754165, 2319626), (2654704, 12811791), (2654704, 228367), (2654704, 227342), (2654704, 225294), (2654704, 221196), (2654704, 213004), (2654704, 196608), (4754101, 2581834), (3178864, 13336207), (2654576, 13860495), (4754421, 2319370), (2654704, 12811279), (2654704, 8616975), (362589, 3801504), (368730, 3801504), (360540, 3801504), (360536, 3801504), (4557405, 3801504), (363613, 3801504), (362588, 3801504), (364636, 3801504), (368728, 3801504), (376920, 3801504), (2720168, 393296), (884824, 3277216), (1409112, 2752928), (4556893, 3801504), (8751197, 3801504), (362525, 3801568), (368666, 3801568)]
private def lf_2 : List (Nat × Nat) := [(360476, 3801568), (360472, 3801568), (4557725, 1704032), (4557597, 1704032), (4557341, 3801568), (363549, 3801568), (362524, 3801568), (364572, 3801568), (368664, 3801568), (376856, 3801568), (622696, 393232), (5082013, 1179744), (5606301, 655456), (6654493, 1704032), (4556829, 3801568), (8751133, 3801568), (297301, 14378666), (6589013, 1794474), (295252, 14384811), (6589013, 1769896), (4819629, 393552), (6654557, 1704352), (6589013, 1795498), (297300, 14382763), (299348, 14380715), (303444, 14376619), (311636, 14368427), (295248, 14384815), (360784, 14319279), (4491605, 10184362), (8685909, 5990058), (2458008, 1704032)]
private def lf_3 : List (Nat × Nat) := [(2982296, 1179744), (3506584, 655456)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30478

theorem PEqualNP.Outside.L_lib_30478 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [19, 20], [7, 8], [8, 9], [9, 21], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [6, 7, 20], [6, 7], [9, 10], [0, 10, 23], [0, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30478.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
