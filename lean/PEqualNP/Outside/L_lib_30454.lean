import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30454

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 10], [0, 17], [11, 12], [2, 4, 10], [5, 13], [6, 14], [7, 8], [8, 9], [15, 16], [0, 1], [2, 4], [4, 5, 12], [4, 5], [5, 6], [6, 7], [1, 9, 16], [1, 9], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 10, 11, 11, 4, 11, 5, 0, 0, 0, 12, 11, 11, 8, 11, 13, 14, 15]), (9, [0, 0, 16, 17, 17, 16, 17, 16, 17, 0, 2, 18, 19, 17, 16, 17, 17, 20]), (0, [0, 21, 22, 0, 23, 24, 25, 26, 27, 3, 0, 28, 29, 30, 31, 32, 33, 34]), (16, [35, 0, 36, 36, 36, 36, 36, 36, 36, 0, 36, 36, 36, 36, 36, 36, 0, 37]), (10, [38, 38, 0, 39, 0, 40, 41, 42, 43, 44, 0, 45, 46, 47, 48, 49, 50, 51]), (13, [52, 52, 6, 53, 53, 0, 0, 54, 55, 56, 52, 57, 58, 0, 59, 60, 61, 62]), (10, [38, 38, 0, 63, 0, 64, 65, 65, 43, 44, 0, 66, 67, 7, 68, 49, 50, 51]), (4, [69, 69, 70, 71, 0, 0, 72, 73, 74, 75, 69, 76, 77, 0, 78, 79, 80, 81]), (4, [82, 82, 9, 83, 0, 0, 84, 73, 85, 86, 82, 87, 88, 0, 78, 89, 90, 91]), (10, [38, 38, 0, 92, 0, 93, 94, 95, 43, 44, 0, 96, 97, 70, 98, 49, 50, 51])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(149670, 108377), (42323, 22700), (150694, 107353), (182438, 75609), (215206, 42841), (42323, 153772), (42323, 23212), (19623, 107352), (21671, 109400), (19623, 111448), (42323, 154284), (3, 131068), (18599, 108376), (41299, 24236), (16547, 114524), (33091, 32444), (131, 130940), (33027, 32508), (43347, 22188), (45395, 20140), (41283, 24252), (16515, 114556), (32771, 98300), (65539, 65532), (131075, 131068), (150182, 107865), (515, 130556), (515, 261628), (1027, 30972), (133366, 1032), (174422, 18089), (34115, 30908)]
private def lf_1 : List (Nat × Nat) := [(166262, 1673), (34051, 30972), (1539, 30972), (176470, 20137), (174422, 22185), (42307, 22716), (166262, 18057), (33795, 30972), (66563, 30972), (132099, 30972), (9235, 22764), (3303, 8216), (166246, 9881), (42259, 22764), (9747, 22764), (5351, 10264), (3303, 12312), (166246, 26265), (42003, 22764), (74771, 22764), (140307, 22764), (141334, 1032), (1251, 14364), (1219, 14364), (3299, 12316), (5347, 10268), (17603, 14364), (1043, 22764), (9443, 6172), (3303, 24), (166230, 26281), (166246, 1689)]
private def lf_2 : List (Nat × Nat) := [(34067, 22764), (1555, 22764), (5351, 2072), (3303, 4120), (166246, 18073), (33811, 22764), (66579, 22764), (132115, 22764), (1043, 30956), (3815, 24), (34131, 30892), (34067, 30956), (1555, 30956), (5863, 2072), (3815, 4120), (33811, 30956), (66579, 30956), (132115, 30956), (133142, 1032), (1763, 6172), (1731, 6172), (1667, 6172), (3811, 4124), (5859, 2076), (18115, 6172)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30454

theorem PEqualNP.Outside.L_lib_30454 : let N : List (List ℕ) := [[3, 10], [0, 17], [11, 12], [2, 4, 10], [5, 13], [6, 14], [7, 8], [8, 9], [15, 16], [0, 1], [2, 4], [4, 5, 12], [4, 5], [5, 6], [6, 7], [1, 9, 16], [1, 9], [0, 2]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30454.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
