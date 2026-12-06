import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30215

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 6], [2, 7], [0, 9], [4, 11], [1, 5], [1, 13], [3, 4], [2, 8], [0, 2], [0, 10], [0, 6], [4, 12], [4, 5], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 6 ∧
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
  a.testBit 0 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [0, 16, 0, 1, 16, 2, 16, 16, 0, 17, 18, 6, 8, 11]), (0, [0, 19, 20, 0, 21, 22, 0, 23, 24, 25, 26, 27, 28, 29]), (12, [30, 31, 32, 30, 0, 0, 3, 33, 34, 35, 36, 30, 0, 37]), (0, [0, 38, 20, 0, 39, 40, 0, 41, 24, 25, 26, 4, 5, 29]), (3, [42, 43, 44, 0, 0, 45, 46, 47, 48, 49, 50, 0, 51, 52]), (11, [53, 54, 55, 53, 0, 56, 57, 58, 59, 60, 61, 0, 0, 62]), (0, [0, 19, 20, 0, 21, 22, 0, 23, 24, 25, 26, 7, 28, 29]), (3, [63, 43, 64, 0, 0, 65, 46, 47, 48, 66, 67, 0, 68, 69]), (11, [70, 54, 71, 70, 0, 72, 9, 58, 59, 73, 74, 0, 0, 75]), (0, [0, 76, 20, 0, 77, 78, 0, 79, 24, 25, 26, 10, 57, 29]), (3, [80, 43, 81, 0, 0, 82, 46, 47, 48, 83, 84, 0, 85, 86]), (12, [30, 31, 32, 30, 0, 0, 12, 33, 34, 35, 36, 30, 0, 15]), (0, [0, 38, 20, 0, 39, 40, 0, 41, 24, 25, 26, 13, 14, 87]), (3, [42, 43, 44, 0, 0, 45, 46, 47, 48, 49, 50, 0, 51, 88]), (11, [53, 54, 55, 53, 0, 56, 57, 58, 59, 60, 61, 0, 0, 89]), (5, [90, 0, 91, 90, 92, 0, 92, 93, 94, 95, 96, 90, 90, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(14381, 466), (14381, 2002), (14381, 1490), (387, 15996), (5, 14842), (403, 15980), (8229, 6618), (385, 15998), (257, 16126), (513, 14842), (1025, 14842), (14373, 474), (12325, 2522), (8197, 6650), (6153, 10230), (6539, 9844), (6157, 8690), (6537, 9846), (6409, 9974), (6665, 8690), (7177, 8690), (14349, 498), (7, 6216), (23, 6216), (39, 6216), (133, 6216), (9, 10230), (395, 9844), (13, 8690), (2451, 9836), (2071, 72), (393, 9846)]
private def lf_1 : List (Nat × Nat) := [(265, 9974), (521, 8690), (1033, 8690), (2071, 4168), (8205, 498), (2057, 10230), (2443, 9844), (2061, 8690), (4499, 11884), (4119, 2120), (2441, 9846), (2313, 9974), (2569, 8690), (3081, 8690), (10253, 498), (9, 16374), (13, 14834), (8237, 6610), (521, 14834), (1033, 14834), (12333, 2514), (8205, 6642), (2057, 14326), (2061, 12786), (10285, 4562), (2569, 12786), (3081, 12786), (10253, 4594), (7, 2120), (23, 2120), (39, 2120), (133, 2120)]
private def lf_2 : List (Nat × Nat) := [(9, 14326), (13, 12786), (8237, 4562), (521, 12786), (1033, 12786), (2451, 13932), (8205, 4594), (8197, 6216), (2451, 9804), (4499, 11852), (6185, 10198), (6189, 8658), (14349, 112), (6569, 1622), (6441, 1750), (6697, 8658), (7209, 8658)]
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30215

theorem PEqualNP.Outside.L_lib_30215 : let N : List (List ℕ) := [[3, 6], [2, 7], [0, 9], [4, 11], [1, 5], [1, 13], [3, 4], [2, 8], [0, 2], [0, 10], [0, 6], [4, 12], [4, 5], [1, 2]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30215.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
