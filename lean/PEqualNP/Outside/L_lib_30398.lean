import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30398

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [13, 14], [4, 5], [15, 16], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6, 16], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 11 ∧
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
  a.testBit 9 && b.testBit 11 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [9, 1, 10, 5, 10, 6, 0, 0, 0, 9, 8, 10, 9, 10, 10, 10, 10]), (10, [0, 0, 11, 12, 11, 13, 11, 14, 11, 15, 0, 11, 2, 11, 11, 11, 11]), (12, [16, 0, 0, 17, 3, 18, 4, 19, 20, 16, 21, 22, 0, 23, 24, 25, 26]), (14, [27, 28, 29, 0, 0, 30, 31, 32, 33, 27, 34, 29, 27, 29, 0, 35, 36]), (16, [37, 38, 39, 38, 39, 0, 0, 40, 41, 37, 42, 39, 37, 39, 39, 39, 0]), (1, [43, 0, 0, 0, 44, 45, 46, 47, 48, 43, 49, 50, 43, 51, 52, 53, 54]), (1, [43, 0, 0, 0, 44, 7, 46, 47, 48, 43, 49, 55, 43, 51, 52, 56, 57]), (3, [58, 58, 59, 0, 0, 0, 60, 61, 62, 58, 63, 59, 58, 64, 65, 66, 67]), (8, [68, 69, 70, 69, 70, 69, 70, 69, 0, 0, 0, 70, 71, 70, 70, 70, 70])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(45653, 3498), (4779, 125012), (4779, 126292), (1704, 129110), (1696, 129118), (1664, 129150), (1536, 129150), (4609, 126462), (4777, 126294), (4769, 126302), (4737, 126334), (4865, 125054), (5633, 125054), (42590, 6144), (12969, 118102), (21161, 109910), (37537, 93534), (70305, 60766), (20997, 101882), (37553, 26630), (37467, 26628), (29349, 101722), (37553, 27974), (29317, 101754), (29445, 100474), (30213, 100474), (62117, 68954), (94885, 36186), (78357, 3562), (4801, 124958), (4715, 124948), (111253, 3434)]
private def lf_1 : List (Nat × Nat) := [(111381, 2154), (112149, 2154), (4611, 125052), (12973, 101714), (4771, 125020), (45757, 3394), (4739, 125052), (4867, 125052), (5635, 125052), (45661, 2050), (21165, 109906), (12973, 118098), (37539, 92252), (70307, 59484), (45693, 2050), (78525, 36162), (45757, 68930), (4619, 125044), (4707, 26636), (45749, 3402), (4747, 125044), (4875, 125044), (5643, 125044), (12811, 116852), (21003, 108660), (78517, 36170), (45749, 68938), (1706, 129365), (46677, 2474), (4779, 125268), (1706, 129364)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30398

theorem PEqualNP.Outside.L_lib_30398 : let N : List (List ℕ) := [[11, 12], [2, 3], [13, 14], [4, 5], [15, 16], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6, 16], [5, 6]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30398.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
