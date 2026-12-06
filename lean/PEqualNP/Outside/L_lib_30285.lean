import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30285

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 6], [0, 1, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 13 ∧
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
  a.testBit 0 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [10, 1, 10, 0, 0, 11, 2, 10, 12, 13, 0, 14, 15, 3, 16]), (14, [0, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0]), (4, [29, 30, 29, 30, 0, 0, 0, 29, 31, 32, 29, 30, 33, 30, 34]), (9, [35, 0, 0, 36, 37, 38, 39, 35, 40, 0, 4, 41, 42, 5, 43]), (2, [44, 45, 0, 0, 46, 47, 48, 44, 49, 50, 0, 51, 52, 45, 53]), (1, [6, 0, 0, 0, 54, 7, 55, 56, 57, 58, 59, 8, 9, 60, 60]), (14, [0, 0, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 0]), (11, [73, 74, 73, 73, 0, 0, 75, 73, 76, 77, 78, 0, 79, 74, 80]), (3, [81, 82, 81, 0, 0, 83, 84, 81, 85, 86, 87, 0, 88, 82, 89]), (5, [90, 91, 90, 90, 90, 0, 0, 90, 92, 93, 94, 95, 0, 91, 96])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1157, 30842), (5285, 26714), (1413, 30842), (1669, 30842), (7333, 24666), (5253, 26746), (17541, 14458), (6315, 25684), (1159, 30840), (1159, 28784), (1159, 28768), (1159, 24640), (6443, 26324), (6315, 26452), (6315, 26196), (6319, 25680), (1159, 30832), (1159, 28736), (1159, 24576), (1173, 30826), (17605, 10266), (1429, 30826), (1685, 30826), (5269, 26730), (17557, 14442), (641, 31870), (5049, 25606), (5041, 25606), (5025, 27742), (17345, 9222), (897, 31870), (7089, 25606)]
private def lf_1 : List (Nat × Nat) := [(4993, 27774), (17281, 15486), (133, 30842), (6073, 24582), (8105, 24662), (4261, 26714), (6073, 24646), (389, 30842), (645, 30842), (6309, 24666), (4229, 26746), (16517, 14458), (6317, 24658), (4285, 24642), (4413, 25218), (4285, 25346), (4285, 25090), (4285, 25602), (4285, 24578), (131, 31868), (131, 30840), (131, 28784), (131, 28768), (131, 24640), (259, 32508), (131, 32636), (131, 32380), (131, 31864), (131, 30832), (131, 28736), (131, 24576), (2189, 28770)]
private def lf_2 : List (Nat × Nat) := [(5301, 26634), (5301, 26698), (2445, 28770), (2701, 28770), (3213, 28770), (6285, 24674), (18573, 12386), (141, 30834), (5301, 24586), (4269, 26706), (5301, 24650), (397, 30834), (653, 30834), (1165, 30834), (4237, 26738), (16525, 14450), (189, 28738), (17621, 10282), (445, 28738), (701, 28738), (1213, 28738), (2237, 28738), (16573, 12354)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30285

theorem PEqualNP.Outside.L_lib_30285 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 6], [0, 1, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30285.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
