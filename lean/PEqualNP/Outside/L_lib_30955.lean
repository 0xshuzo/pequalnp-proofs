import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30955

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 11, 20], [12, 13], [4, 14], [5, 15], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 1], [2, 3], [3, 4, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8, 18], [7, 8], [0, 10], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 9 && b.testBit 20 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [6, 1, 7, 0, 0, 8, 2, 9, 3, 10, 4, 11, 7, 0, 12, 5, 13, 14, 15, 16, 7]), (10, [0, 0, 17, 18, 19, 20, 21, 22, 23, 24, 0, 25, 26, 17, 27, 28, 29, 30, 31, 32, 33]), (15, [34, 35, 36, 37, 37, 0, 0, 38, 39, 40, 41, 42, 43, 36, 37, 0, 44, 45, 46, 47, 37]), (18, [48, 49, 50, 51, 51, 51, 51, 0, 0, 52, 53, 54, 55, 50, 51, 51, 51, 51, 0, 56, 51]), (8, [57, 58, 59, 60, 60, 60, 60, 60, 0, 0, 0, 61, 62, 59, 60, 60, 60, 60, 60, 63, 60]), (4, [64, 65, 66, 67, 0, 0, 68, 69, 70, 71, 72, 73, 74, 66, 67, 0, 75, 76, 77, 78, 67])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(134906, 1060869), (134907, 1060868), (602789, 1494362), (537221, 1559930), (532997, 1560058), (539141, 1558010), (619173, 1477978), (602757, 1494394), (668293, 1428858), (799365, 1297786), (134906, 1585157), (608939, 1488212), (132856, 1062918), (132848, 1062918), (132832, 1062918), (132800, 1062918), (1664, 1062918), (1792, 1062918), (1536, 1062918), (134904, 1060870), (136952, 1058822), (149232, 1062918), (165600, 1062918), (67200, 1062918), (132736, 1062918), (263808, 1062918), (525824, 1062918), (532999, 1558008), (151274, 1093653), (145093, 1099802), (151275, 1093652), (145095, 1097752)]
private def lf_1 : List (Nat × Nat) := [(561813, 1527146), (668357, 1101082), (561685, 1527274), (668357, 1100826), (145095, 1099800), (140999, 1101848), (627349, 1461610), (692885, 1396074), (823957, 1265002), (151274, 1617941), (85674, 1486933), (14085, 1558650), (85675, 1486932), (14087, 1556600), (823893, 1133994), (537349, 1559674), (14087, 1558648), (9991, 1560696), (85674, 2011221), (85674, 1487189), (9733, 1559034), (85675, 1487188), (9735, 1556984), (9735, 1559032), (9735, 1561080), (85674, 2011477), (151274, 1060885), (177893, 1067034), (151275, 1060884), (177895, 1064984), (635557, 1461594), (529045, 1527146)]
private def lf_2 : List (Nat × Nat) := [(701157, 1068314), (528917, 1527274), (701157, 1068058), (177895, 1067032), (173799, 1069080), (594581, 1461610), (660117, 1396074), (791189, 1265002), (151274, 1585173)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30955

theorem PEqualNP.Outside.L_lib_30955 : let N : List (List ℕ) := [[1, 2], [2, 11, 20], [12, 13], [4, 14], [5, 15], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 1], [2, 3], [3, 4, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8, 18], [7, 8], [0, 10], [2, 3]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30955.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
