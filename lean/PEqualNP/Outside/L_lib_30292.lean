import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30292

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 13], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 9 ∧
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
  a.testBit 3 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [14, 1, 15, 2, 15, 0, 0, 16, 17, 15, 3, 4, 15, 0, 13]), (14, [0, 0, 18, 19, 18, 19, 18, 20, 21, 18, 22, 19, 18, 18, 0]), (10, [23, 24, 0, 0, 25, 26, 27, 28, 29, 24, 0, 30, 31, 32, 33]), (1, [34, 0, 0, 35, 36, 37, 38, 39, 40, 41, 0, 42, 43, 44, 45]), (10, [46, 24, 0, 0, 25, 47, 27, 48, 49, 24, 0, 5, 31, 32, 33]), (3, [50, 51, 52, 0, 0, 53, 54, 55, 56, 6, 57, 0, 58, 59, 60]), (1, [61, 0, 0, 7, 36, 62, 38, 63, 64, 41, 0, 10, 43, 44, 45]), (2, [65, 66, 0, 0, 0, 67, 68, 69, 70, 71, 72, 73, 8, 9, 74]), (4, [75, 76, 77, 78, 0, 0, 79, 80, 81, 82, 83, 84, 0, 85, 86]), (11, [87, 88, 89, 90, 0, 0, 91, 92, 93, 89, 94, 0, 95, 89, 96]), (2, [97, 66, 0, 0, 0, 67, 68, 98, 99, 100, 101, 102, 11, 12, 74]), (4, [75, 103, 77, 78, 0, 0, 104, 80, 81, 82, 83, 84, 0, 85, 105]), (11, [106, 88, 107, 90, 0, 0, 91, 108, 109, 107, 88, 0, 110, 107, 96]), (6, [0, 111, 112, 113, 112, 113, 0, 114, 115, 112, 116, 113, 112, 112, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(19562, 13205), (3115, 12820), (3115, 13204), (3115, 13076), (3115, 29268), (18536, 13846), (3115, 29652), (3115, 29524), (19560, 12822), (12312, 1923), (445, 1538), (2477, 30290), (12312, 18403), (445, 17986), (12312, 1922), (12312, 1794), (12312, 20451), (445, 30274), (445, 26178), (445, 17922), (13336, 899), (2091, 13844), (2477, 29266), (13336, 17379), (445, 16962), (13336, 898), (13336, 770), (445, 514), (13336, 19427), (445, 29250), (445, 25154), (445, 16898)]
private def lf_1 : List (Nat × Nat) := [(14360, 1923), (14360, 18403), (14360, 1922), (14360, 1794), (1035, 14868), (1034, 31733), (12, 32755), (1067, 14868), (1099, 14868), (1162, 14868), (268, 32499), (1032, 31735), (29770, 949), (25674, 5045), (17419, 14868), (14360, 899), (14360, 17379), (14360, 898), (14360, 770), (16506, 901), (14360, 1542), (14360, 18407), (14360, 18375), (59, 900), (59, 772), (59, 516), (59, 1540), (28762, 2981), (14360, 18311), (413, 20066), (26, 31717), (28, 20451)]
private def lf_2 : List (Nat × Nat) := [(24, 32743), (16474, 15269), (412, 20067), (284, 20195), (2091, 532), (1048, 31719), (2072, 30695), (10264, 22503), (16410, 15333), (16506, 11141), (445, 3586), (59, 10756), (2056, 30711), (445, 20034), (59, 11140), (59, 11012), (59, 11780), (59, 14852), (445, 19970), (17530, 901), (1083, 900), (1083, 772), (1083, 516), (2107, 1540), (29786, 2981), (1050, 31717), (17498, 15269), (17434, 15333), (17530, 11141), (1083, 10756), (1083, 11140), (1083, 11012)]
private def lf_3 : List (Nat × Nat) := [(1083, 14852), (3178, 29589), (3115, 12884), (2152, 30615), (3115, 13268), (3115, 13140), (3176, 29591)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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
private theorem cert_0 : check 2 1 (extend g_0 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 4 (extend g_0 13 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 13 (extend g_0 13 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19562) (b := 13205) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 3115) (b := 12820) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 3115) (b := 12820) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13076) sub' (by decide)
  · exact good_sound (a := 3115) (b := 12820) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact sound deg 6 4 _ sub' cert_3
  · exact good_sound (a := 3115) (b := 12820) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 13 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30292

theorem PEqualNP.Outside.L_lib_30292 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 13], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30292.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
