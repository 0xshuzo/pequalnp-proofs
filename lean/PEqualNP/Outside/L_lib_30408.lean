import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30408

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [6, 14], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 13 ∧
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
  a.testBit 6 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [12, 0, 0, 13, 1, 14, 2, 12, 12, 0, 15, 5, 6, 12, 12, 7]), (2, [16, 17, 0, 0, 0, 18, 17, 16, 16, 16, 19, 20, 21, 16, 16, 17]), (14, [0, 22, 23, 24, 25, 26, 0, 3, 4, 27, 28, 29, 30, 31, 0, 32]), (0, [0, 0, 33, 34, 35, 36, 37, 0, 38, 39, 40, 41, 42, 43, 43, 44]), (7, [45, 0, 46, 47, 48, 49, 45, 0, 0, 50, 51, 52, 53, 54, 54, 55]), (4, [56, 57, 57, 58, 0, 0, 57, 56, 56, 56, 59, 0, 60, 56, 56, 57]), (11, [61, 62, 62, 62, 62, 0, 62, 61, 61, 61, 63, 0, 0, 61, 61, 62]), (6, [0, 64, 65, 66, 67, 68, 0, 69, 70, 71, 72, 73, 74, 8, 11, 0]), (14, [0, 75, 76, 24, 77, 26, 0, 9, 10, 78, 28, 79, 80, 31, 0, 81]), (0, [0, 0, 82, 34, 83, 36, 84, 0, 85, 86, 40, 87, 88, 43, 43, 44]), (7, [89, 0, 90, 47, 91, 49, 89, 0, 0, 92, 51, 93, 94, 54, 54, 55]), (13, [95, 96, 97, 98, 99, 100, 0, 95, 95, 95, 101, 102, 103, 0, 0, 95])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(32878, 25473), (38998, 25513), (39006, 25505), (38998, 26537), (33898, 25477), (32838, 31665), (40026, 25509), (33862, 31665), (38982, 25521), (36934, 27569), (961, 31806), (961, 30780), (6231, 24616), (961, 30768), (6239, 24608), (6613, 26154), (6231, 25640), (961, 30752), (961, 28704), (111, 24576), (961, 64574), (6229, 26538), (38998, 24617), (6225, 26542), (39006, 24609), (65, 32702), (833, 31934), (577, 32190), (38998, 25641), (6209, 26558), (4161, 28606), (32878, 24577)]
private def lf_1 : List (Nat × Nat) := [(32833, 32702), (193, 32574), (6357, 26410), (38998, 24745), (6353, 26414), (39006, 24737), (705, 31036), (38998, 25769), (6337, 26430), (4289, 28478), (32878, 24705), (32961, 32574), (33898, 25493), (32854, 31649), (32862, 31649), (33886, 31649), (36958, 27553), (33898, 27541), (34910, 29601), (35934, 29601), (110, 58241), (108, 58241), (104, 58241), (112, 58241), (96, 58241), (6612, 25643), (6484, 25771), (6740, 25771), (1132, 58241), (2144, 58241), (4160, 61375), (6613, 25642)]
private def lf_2 : List (Nat × Nat) := [(33729, 30780), (33729, 30768), (6613, 58922), (33729, 30752), (33729, 28704), (6613, 58410), (6229, 59306), (6225, 59310), (65, 65470), (6485, 25770), (33345, 32190), (6209, 59326), (4161, 61374), (193, 65342), (6357, 59178), (6353, 59182), (33473, 31036), (6337, 59198), (4289, 61246), (16448, 49087), (16448, 15422), (16448, 14396), (16448, 14392), (16448, 14384), (16448, 8224), (16448, 15420), (16448, 14368), (16448, 12320)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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

end PEqualNP.Outside.L_lib_30408

theorem PEqualNP.Outside.L_lib_30408 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30408.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
