import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30240

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 7], [3, 8], [4, 12], [0, 11], [1, 6], [1, 2], [2, 9], [3, 10], [2, 8], [3, 4], [0, 1], [4, 11]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [0, 14, 1, 2, 0, 7, 8, 15, 16, 17, 16, 0, 9]), (6, [18, 0, 0, 19, 20, 18, 0, 21, 20, 22, 20, 18, 23]), (6, [24, 0, 0, 3, 20, 24, 0, 21, 20, 22, 20, 24, 25]), (2, [26, 26, 0, 0, 4, 26, 26, 26, 0, 26, 6, 26, 27]), (12, [28, 29, 5, 30, 0, 31, 32, 33, 30, 34, 35, 0, 0]), (9, [36, 36, 0, 37, 38, 36, 36, 36, 0, 0, 39, 36, 40]), (10, [41, 41, 41, 0, 0, 41, 41, 41, 42, 41, 0, 41, 43]), (0, [0, 0, 44, 45, 46, 0, 47, 48, 46, 49, 46, 50, 51]), (5, [52, 0, 53, 54, 55, 0, 0, 56, 55, 57, 55, 52, 58]), (3, [59, 59, 59, 0, 0, 59, 59, 59, 10, 59, 11, 59, 0]), (2, [60, 60, 0, 0, 61, 60, 60, 60, 0, 60, 62, 60, 61]), (2, [63, 63, 0, 0, 64, 63, 63, 63, 0, 63, 12, 63, 64]), (6, [65, 0, 0, 13, 66, 65, 0, 21, 20, 22, 20, 65, 66]), (10, [67, 67, 67, 0, 0, 67, 67, 67, 42, 67, 0, 67, 68])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1938, 6253), (1936, 6255), (1296, 6895), (1808, 6383), (284, 2145), (1300, 6249), (1393, 6798), (2033, 6158), (1905, 6286), (284, 6241), (280, 2145), (280, 6241), (280, 2791), (280, 6887), (4457, 2710), (5002, 2165), (4360, 2807), (4456, 2711), (4424, 2743), (5000, 2167), (4872, 2295), (5384, 2807), (280, 2787), (1397, 6794), (4364, 2803), (4364, 3827), (280, 6883), (280, 3815), (1280, 6911), (280, 7911), (1970, 6157), (1334, 6153)]
private def lf_1 : List (Nat × Nat) := [(1297, 6798), (1970, 6221), (1937, 6158), (1809, 6286), (318, 2049), (318, 6145), (348, 2081), (2002, 6189), (1364, 6185), (1329, 6798), (1969, 6158), (1841, 6286), (348, 6177), (5392, 2799), (264, 2791), (264, 6903), (264, 7927), (1288, 2791), (1288, 6903), (1288, 2145), (1288, 6257), (4376, 3815), (377, 7814)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30240

theorem PEqualNP.Outside.L_lib_30240 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 8], [4, 12], [0, 11], [1, 6], [1, 2], [2, 9], [3, 10], [2, 8], [3, 4], [0, 1], [4, 11]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30240.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
