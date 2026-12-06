import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30348

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 14 ∧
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
  a.testBit 0 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 14, 0, 0, 15, 4, 16, 5, 10, 17, 14, 0, 13, 18, 14, 14]), (15, [0, 0, 19, 20, 21, 22, 23, 24, 25, 26, 2, 3, 27, 28, 29, 0]), (1, [30, 0, 0, 31, 32, 33, 34, 35, 36, 37, 0, 38, 39, 40, 41, 41]), (10, [42, 42, 0, 43, 44, 45, 46, 47, 48, 49, 0, 0, 50, 51, 52, 52]), (12, [53, 54, 53, 53, 0, 0, 55, 53, 53, 56, 54, 54, 0, 57, 54, 54]), (0, [0, 0, 58, 59, 60, 61, 62, 0, 63, 64, 65, 66, 67, 68, 6, 9]), (15, [0, 0, 69, 70, 21, 71, 23, 72, 73, 74, 7, 8, 75, 28, 29, 0]), (1, [76, 0, 0, 77, 32, 78, 34, 35, 36, 79, 0, 80, 81, 40, 41, 41]), (9, [82, 0, 0, 83, 84, 85, 86, 87, 87, 0, 88, 87, 89, 90, 87, 87]), (14, [0, 91, 92, 93, 94, 95, 96, 91, 91, 91, 91, 91, 97, 98, 0, 0]), (15, [0, 0, 99, 100, 21, 101, 23, 72, 102, 103, 11, 12, 104, 28, 29, 0]), (1, [105, 0, 0, 106, 32, 107, 34, 108, 36, 109, 0, 110, 111, 40, 41, 41]), (9, [82, 0, 0, 83, 112, 85, 113, 87, 114, 0, 115, 114, 89, 116, 114, 114]), (3, [117, 118, 117, 0, 0, 119, 120, 117, 117, 121, 118, 118, 0, 122, 118, 118])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(445, 52226), (4525, 60498), (445, 52290), (445, 52738), (445, 60482), (3075, 61564), (3075, 61560), (4143, 57424), (3075, 49248), (63, 49216), (3075, 62460), (3075, 62332), (3075, 62076), (3075, 61552), (63, 57408), (63, 49152), (3, 64636), (4139, 60500), (4525, 57426), (35, 64604), (445, 49218), (131, 64636), (771, 64636), (515, 64636), (2051, 62588), (4131, 60508), (445, 57410), (445, 49154), (1027, 63612), (5163, 59476), (4525, 58450), (1059, 63580)]
private def lf_1 : List (Nat × Nat) := [(445, 50242), (1155, 63612), (1795, 63612), (1539, 63612), (5155, 59484), (445, 58434), (445, 50178), (4493, 52322), (437, 56330), (437, 56394), (5005, 52322), (437, 64586), (61, 53122), (57, 53122), (49, 53122), (33, 65502), (65, 53122), (317, 52354), (573, 52354), (7209, 57430), (6185, 58454), (4129, 61406), (8225, 53122), (3203, 61564), (3203, 61560), (3203, 49248), (7211, 58324), (3203, 62332), (3203, 62076), (3203, 61552), (3, 65532), (4139, 61396)]
private def lf_2 : List (Nat × Nat) := [(35, 65500), (515, 65020), (2179, 62588), (4131, 61404), (897, 64638), (5033, 60502), (4143, 60368), (929, 64606), (63, 52160), (63, 52096), (63, 53120), (5025, 60510), (63, 60352), (32769, 32766), (32769, 28796), (32769, 28792), (32769, 24688), (32769, 16480), (32769, 16448), (32769, 28784), (32769, 24672), (7211, 57428), (3843, 61560), (3843, 49248), (7211, 58196), (7211, 57940), (3843, 61552), (3, 65404), (4139, 61268), (35, 65372), (131, 65404), (515, 64892)]
private def lf_3 : List (Nat × Nat) := [(6187, 58452), (4131, 61276), (4143, 60240), (63, 52032), (63, 51968), (63, 52992), (63, 60224), (397, 64626), (437, 52234), (429, 64594), (437, 52298), (909, 64626), (437, 60490)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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

end PEqualNP.Outside.L_lib_30348

theorem PEqualNP.Outside.L_lib_30348 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30348.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
