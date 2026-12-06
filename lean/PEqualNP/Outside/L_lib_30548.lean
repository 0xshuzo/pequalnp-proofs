import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30548

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 4], [4, 13], [5, 14], [6, 15], [7, 8], [8, 9], [9, 10], [0, 10], [0, 16], [1, 2, 12], [1, 2], [4, 5], [5, 6], [6, 7], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 17).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 17) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 17) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 17 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 15 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 6, 2, 7, 3, 8, 4, 0, 0, 0, 9, 10, 11, 12, 5, 13, 14]), (9, [0, 15, 16, 17, 18, 19, 20, 21, 22, 0, 0, 23, 24, 25, 26, 21, 27]), (12, [28, 0, 0, 29, 30, 31, 32, 33, 28, 28, 34, 35, 0, 36, 37, 33, 38]), (2, [39, 40, 0, 0, 0, 41, 42, 43, 39, 39, 44, 39, 45, 46, 47, 43, 48]), (14, [49, 49, 49, 49, 49, 0, 0, 50, 49, 49, 51, 49, 52, 53, 0, 50, 54]), (4, [55, 55, 55, 56, 0, 0, 57, 58, 55, 55, 59, 55, 60, 61, 0, 58, 62])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(19285, 41130), (19287, 41128), (19295, 32928), (19285, 107690), (21333, 43178), (19285, 45226), (19295, 41120), (2943, 32896), (19285, 106666), (19797, 41642), (17236, 47275), (19799, 41640), (17232, 47279), (19807, 33440), (832, 63679), (3455, 33408), (768, 63743), (19284, 45227), (21332, 43179), (19807, 41632), (17216, 47295), (19797, 107178), (4865, 57596), (83286, 47785), (23377, 41132), (83294, 39585), (6977, 57532), (66942, 39553), (7937, 57596), (6913, 57596), (83294, 47777), (23361, 41148)]
private def lf_1 : List (Nat × Nat) := [(72449, 57596), (2821, 49392), (2823, 49392), (83290, 39589), (2887, 49328), (66938, 39557), (3847, 49392), (6919, 49392), (83290, 47781), (19271, 32944), (68359, 49392), (19231, 32960), (75114, 51861), (20255, 32960), (23327, 32960), (27423, 32960), (84767, 32960), (2839, 49376), (2847, 49376), (2911, 49312), (75114, 39573), (3871, 49376), (6943, 49376), (11039, 49376), (68383, 49376)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 17) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 17, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 17, w ≠ v → w ∉ g v →
      (∀ u < 17, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (17, []) = entry at hc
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30548

theorem PEqualNP.Outside.L_lib_30548 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 13], [5, 14], [6, 15], [7, 8], [8, 9], [9, 10], [0, 10], [0, 16], [1, 2, 12], [1, 2], [4, 5], [5, 6], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30548.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
