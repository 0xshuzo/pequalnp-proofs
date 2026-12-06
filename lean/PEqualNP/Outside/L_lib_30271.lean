import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30271

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 4 ∧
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
  a.testBit 3 && b.testBit 4 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 17, 0, 0, 17, 4, 17, 5, 9, 18, 0, 19, 20, 17, 15, 17]), (3, [2, 21, 22, 0, 0, 0, 23, 24, 25, 26, 27, 28, 29, 30, 3, 31]), (14, [0, 32, 33, 34, 35, 35, 0, 36, 37, 38, 39, 40, 41, 35, 0, 42]), (5, [43, 44, 45, 46, 47, 0, 0, 48, 49, 50, 51, 52, 53, 47, 0, 54]), (3, [55, 21, 22, 0, 0, 0, 23, 24, 25, 26, 27, 28, 29, 30, 56, 31]), (3, [6, 21, 22, 0, 0, 0, 23, 7, 25, 26, 27, 28, 29, 30, 8, 31]), (14, [0, 32, 33, 34, 35, 35, 0, 36, 37, 38, 39, 40, 41, 35, 0, 42]), (0, [0, 0, 57, 58, 59, 58, 59, 0, 60, 61, 62, 63, 64, 59, 58, 59]), (5, [43, 44, 45, 46, 47, 0, 0, 65, 49, 50, 51, 52, 53, 47, 0, 54]), (3, [10, 21, 22, 0, 0, 0, 23, 11, 12, 66, 27, 28, 29, 30, 14, 31]), (14, [0, 32, 33, 34, 35, 35, 0, 36, 37, 38, 39, 40, 41, 35, 0, 42]), (0, [0, 0, 67, 68, 59, 68, 59, 0, 69, 70, 62, 71, 72, 59, 68, 59]), (7, [73, 0, 74, 73, 75, 73, 75, 0, 0, 13, 76, 77, 78, 75, 73, 75]), (8, [79, 80, 0, 81, 80, 79, 80, 79, 0, 0, 82, 83, 84, 80, 79, 80]), (5, [43, 44, 45, 46, 47, 0, 0, 65, 85, 86, 51, 52, 53, 47, 0, 54]), (3, [55, 21, 22, 0, 0, 0, 23, 24, 25, 26, 27, 28, 29, 30, 16, 31]), (5, [87, 44, 88, 89, 47, 0, 0, 90, 91, 92, 51, 93, 94, 47, 0, 54])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(16813, 42066), (16813, 42578), (16813, 48210), (16813, 46162), (1034, 64501), (12, 59379), (33866, 31669), (396, 58483), (268, 58611), (524, 58611), (1032, 64503), (2056, 59379), (4104, 59379), (42058, 23477), (33802, 31733), (17450, 48085), (1035, 30772), (16424, 49111), (15, 24624), (1035, 31668), (1035, 31540), (1035, 31284), (17448, 48087), (15, 30768), (15, 28720), (50218, 15317), (50250, 15285), (1066, 48085), (44, 42963), (40, 49111), (16399, 8240), (428, 42067)]
private def lf_1 : List (Nat × Nat) := [(300, 42195), (556, 42195), (1064, 48087), (2088, 42963), (4136, 42963), (33834, 15317), (397, 58482), (16781, 42098), (16429, 42962), (16425, 49110), (142, 57457), (16685, 42194), (16941, 42194), (17449, 47190), (18473, 42962), (20521, 42962), (17419, 15284), (1546, 63989), (16429, 42834), (16425, 48982), (1162, 64373), (1162, 64117), (18473, 42834), (20521, 42834), (16553, 48982), (16557, 42834), (268, 57585), (17577, 47190), (18601, 42834), (20649, 42834), (16809, 48214), (17069, 42322)]
private def lf_2 : List (Nat × Nat) := [(264, 65271), (17833, 47190), (17069, 48466), (17069, 46418), (17419, 15156), (1578, 47573), (429, 58450), (44, 59347), (40, 65495), (428, 58451), (300, 58579), (556, 58579), (2088, 59347), (4136, 59347)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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

end PEqualNP.Outside.L_lib_30271

theorem PEqualNP.Outside.L_lib_30271 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30271.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
