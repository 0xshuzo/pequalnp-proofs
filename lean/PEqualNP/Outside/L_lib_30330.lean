import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30330

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [13, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 6, 14], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 10, 2, 10, 0, 0, 11, 12, 3, 10, 13, 0, 14, 15, 16, 17]), (14, [0, 18, 19, 18, 19, 19, 0, 20, 19, 18, 21, 18, 19, 19, 0, 22]), (8, [23, 0, 0, 24, 25, 26, 27, 28, 0, 29, 30, 31, 32, 33, 34, 35]), (10, [36, 37, 0, 0, 38, 39, 40, 41, 4, 42, 0, 9, 43, 44, 45, 46]), (2, [47, 5, 0, 0, 0, 48, 6, 49, 50, 51, 52, 53, 7, 54, 55, 8]), (8, [56, 0, 0, 57, 58, 59, 60, 61, 0, 62, 63, 64, 65, 66, 67, 68]), (12, [69, 70, 71, 70, 70, 0, 0, 72, 71, 70, 73, 74, 0, 75, 76, 77]), (4, [78, 79, 80, 79, 0, 0, 81, 82, 80, 79, 83, 84, 0, 85, 86, 87]), (6, [0, 88, 89, 88, 88, 88, 0, 90, 89, 88, 91, 92, 93, 88, 94, 0]), (3, [95, 96, 97, 0, 0, 98, 99, 100, 97, 96, 101, 0, 102, 103, 104, 105])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2570, 61941), (35402, 29109), (2698, 61813), (3594, 61941), (39498, 25013), (43594, 20917), (51786, 12725), (35338, 29173), (18986, 37333), (2699, 28980), (27306, 37205), (2699, 30004), (59946, 4565), (2574, 385), (37462, 27049), (2574, 61937), (2574, 57825), (2574, 33217), (2574, 384), (37974, 27561), (37462, 28073), (37470, 27041), (2574, 61921), (2574, 57793), (2574, 49601), (2574, 33153), (1667, 2316), (1026, 63997), (9907, 2316), (9891, 2316), (34370, 31165), (1666, 63869)]
private def lf_1 : List (Nat × Nat) := [(1538, 63997), (13987, 2316), (9859, 2316), (18051, 2316), (34306, 31229), (41594, 389), (37466, 24997), (41594, 388), (8891, 260), (9403, 772), (8891, 1284), (8891, 2308), (49786, 8581), (41594, 16773), (518, 385), (518, 63993), (518, 61937), (518, 57825), (518, 33217), (518, 384), (1030, 64505), (518, 65017), (518, 63985), (518, 61921), (518, 57793), (518, 49601), (518, 33153), (43626, 4501), (4634, 33221), (10923, 4372), (4762, 33093), (5658, 33221)]
private def lf_2 : List (Nat × Nat) := [(6682, 33221), (51818, 12693), (43626, 20885), (37402, 453), (43626, 405), (538, 61925), (10923, 276), (33370, 29093), (666, 61797), (1562, 61925), (2586, 61925), (41562, 20901), (49754, 12709), (33306, 29157), (8826, 33157), (10923, 4436), (8954, 33029), (9850, 33157), (10874, 33157), (12922, 33157), (25210, 33157), (44658, 397), (522, 61941), (11955, 268), (40530, 25005), (33354, 29109), (650, 61813), (1546, 61941), (37450, 25013), (41546, 20917), (49738, 12725), (33290, 29173)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30330

theorem PEqualNP.Outside.L_lib_30330 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [13, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30330.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
