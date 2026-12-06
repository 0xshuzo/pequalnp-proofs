import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30875

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[4, 11], [2, 3], [3, 5], [5, 6], [1, 2], [6, 7], [7, 12], [8, 9], [9, 13], [10, 14], [15, 16], [1, 4], [7, 8], [9, 10], [0, 10], [0, 4, 16], [0, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [7, 0, 0, 0, 1, 8, 2, 9, 3, 10, 4, 7, 5, 6, 11, 12, 13]), (11, [14, 0, 15, 16, 0, 17, 18, 19, 20, 21, 22, 0, 23, 24, 25, 26, 27]), (3, [28, 28, 29, 0, 29, 0, 0, 30, 31, 32, 33, 28, 34, 35, 36, 37, 38]), (12, [39, 39, 40, 39, 40, 40, 39, 0, 0, 41, 42, 39, 0, 43, 44, 45, 46]), (13, [47, 47, 48, 47, 48, 48, 47, 48, 47, 0, 0, 47, 47, 0, 49, 50, 51]), (6, [52, 52, 53, 52, 53, 53, 0, 0, 54, 55, 56, 52, 0, 57, 58, 59, 60]), (8, [61, 61, 62, 61, 62, 62, 61, 62, 0, 0, 63, 61, 61, 0, 64, 65, 66])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2051, 129020), (19107, 111964), (19075, 111996), (18947, 112124), (18435, 112636), (34819, 96252), (67587, 63484), (2049, 129022), (19437, 18), (19433, 18), (19425, 18), (19393, 18), (19329, 18), (19201, 18), (18945, 112126), (35841, 18), (23425, 18), (27137, 18), (18433, 112638), (34817, 96254), (67585, 63486), (2059, 129012), (19395, 28), (19083, 111988), (19139, 107804), (18955, 112116), (19395, 99356), (19139, 111900), (19395, 107548), (18443, 112628), (34827, 96244), (67595, 63476)]
private def lf_1 : List (Nat × Nat) := [(6219, 124852), (19203, 4220), (23115, 107956), (19203, 103548), (19203, 111740), (22603, 108468), (38987, 92084), (71755, 59316), (14667, 116404), (35843, 12796), (31051, 100020), (47435, 83636), (80203, 50868), (2123, 124852), (23427, 124), (23171, 107900), (19019, 107956), (23427, 99452), (23427, 107644), (18507, 108468), (34891, 92084), (67659, 59316), (6475, 116404), (27139, 4604), (27139, 103932), (22859, 100020), (39243, 83636), (72011, 50868)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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

end PEqualNP.Outside.L_lib_30875

theorem PEqualNP.Outside.L_lib_30875 : let N : List (List ℕ) := [[4, 11], [2, 3], [3, 5], [5, 6], [1, 2], [6, 7], [7, 12], [8, 9], [9, 13], [10, 14], [15, 16], [1, 4], [7, 8], [9, 10], [0, 10], [0, 4, 16], [0, 4]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30875.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
