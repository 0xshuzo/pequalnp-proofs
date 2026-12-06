import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30573

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [18, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7, 19], [6, 7], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 14 && b.testBit 20 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [5, 1, 6, 2, 0, 0, 0, 7, 3, 8, 4, 9, 10, 11, 6, 6, 12, 13, 14, 15, 16]), (10, [0, 0, 17, 18, 17, 19, 20, 21, 22, 23, 0, 24, 25, 26, 17, 17, 27, 28, 29, 30, 31]), (15, [32, 33, 34, 0, 0, 35, 36, 37, 38, 39, 33, 40, 41, 33, 34, 0, 42, 43, 44, 45, 33]), (6, [46, 47, 48, 49, 48, 49, 0, 0, 0, 50, 51, 52, 53, 54, 48, 48, 55, 56, 57, 58, 59]), (8, [60, 61, 62, 63, 62, 63, 62, 64, 0, 0, 0, 65, 66, 67, 62, 62, 68, 69, 70, 71, 72])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(51221, 2041834), (49172, 2047979), (345450, 1088149), (345578, 1088021), (51220, 2045931), (53268, 2043883), (346090, 1095701), (114708, 1982443), (180244, 1916907), (607594, 1350293), (345450, 1612437), (346090, 1087509), (50516, 2046635), (49174, 2033640), (81950, 1837024), (81950, 1050560), (81950, 1050496), (81950, 1050368), (81950, 1050112), (52564, 2044587), (54612, 2042539), (49174, 2041832), (147486, 1902560), (81950, 1968096), (81950, 1836992), (81950, 1574848), (81950, 1049600), (51205, 2041850), (81944, 1096711), (49156, 2047995), (81944, 1884135), (81944, 1097671)]
private def lf_1 : List (Nat × Nat) := [(81944, 1097607), (81944, 1097479), (81944, 1097223), (51204, 2045947), (53252, 2043899), (147480, 1949671), (81944, 2015207), (81944, 1884103), (81944, 1621959), (51285, 2041770), (344170, 1089301), (49236, 2047915), (344168, 1097495), (345514, 1088085), (345194, 1088277), (51284, 2045867), (53332, 2043819), (352360, 1089301), (114772, 1982379), (180308, 1916843), (311380, 1785771), (573524, 1523627), (346026, 1087573), (51541, 2041514), (344554, 1088533), (49492, 2047659), (344424, 1096727), (344552, 1096727), (51540, 2045611), (53588, 2043563), (352744, 1088533), (115028, 1982123)]
private def lf_2 : List (Nat × Nat) := [(180564, 1916587), (311636, 1785515), (573780, 1523371), (345770, 1087829)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30573

theorem PEqualNP.Outside.L_lib_30573 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [18, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7, 19], [6, 7], [0, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30573.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
