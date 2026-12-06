import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30515

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 7], [7, 19], [8, 20], [9, 21], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 23], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 23 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 12 && b.testBit 23 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 23 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [0, 0, 7, 1, 8, 2, 9, 3, 10, 4, 0, 11, 12, 13, 14, 15, 5, 16, 17, 18, 6, 19, 20, 21]), (14, [22, 23, 0, 0, 24, 25, 26, 27, 28, 29, 30, 31, 23, 32, 0, 33, 34, 35, 36, 37, 38, 39, 40, 41]), (16, [42, 43, 43, 43, 0, 0, 44, 45, 46, 47, 48, 49, 43, 43, 50, 51, 0, 52, 53, 54, 55, 56, 57, 58]), (5, [59, 60, 60, 60, 60, 0, 0, 0, 61, 62, 63, 64, 60, 60, 65, 66, 67, 60, 68, 69, 70, 71, 72, 73]), (20, [74, 75, 75, 75, 75, 75, 75, 75, 0, 0, 76, 77, 75, 75, 78, 79, 80, 75, 81, 82, 0, 83, 84, 85]), (3, [86, 87, 88, 0, 0, 89, 90, 91, 92, 93, 94, 95, 87, 87, 96, 97, 0, 98, 99, 100, 101, 102, 103, 104]), (7, [105, 106, 106, 106, 106, 106, 107, 0, 0, 108, 109, 110, 106, 106, 111, 112, 113, 106, 114, 115, 0, 116, 117, 118])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(5321387, 11437396), (5321391, 11404624), (5386943, 11011392), (5387007, 10487040), (5321387, 11439444), (2790740, 13724331), (5329579, 11445588), (5321387, 11453780), (5321391, 11437392), (5518015, 11142464), (5386943, 11273536), (5387007, 11011328), (4338687, 10486784), (7247188, 9513643), (4338687, 8389632), (28675, 16713720), (20482, 16748541), (2782546, 13732525), (5272227, 11470168), (2651458, 14125757), (5272195, 11470200), (2127106, 14650109), (4223491, 12518904), (29698, 16747517), (30722, 16713720), (28674, 16748541), (2815314, 13699757), (5337763, 11404632), (5403299, 11339096), (5534371, 11208024), (2651394, 14125821), (5272067, 11470328)]
private def lf_1 : List (Nat × Nat) := [(2126850, 14650365), (4222979, 12519416), (4330493, 8414210), (77839, 16254944), (77838, 16254944), (2700618, 14060213), (5321359, 11011424), (2176266, 14584565), (4272655, 12060128), (78858, 16681973), (79886, 16254944), (94222, 16254944), (110606, 16254944), (2831690, 13929141), (2962762, 13798069), (2700554, 14060277), (5321231, 11011552), (2176010, 14584821), (4272143, 12060640), (4363253, 8479754), (143423, 15730560), (143422, 15730560), (2176298, 14584533), (4338239, 11535744), (78890, 16681941), (145470, 15730560), (159806, 15730560), (176190, 15730560), (208958, 15730560), (405566, 15730560), (2700586, 14060245), (5386815, 10487168)]
private def lf_2 : List (Nat × Nat) := [(2176042, 14584789), (4337727, 11536256), (8296404, 8464427), (1192191, 12584448), (1192190, 12584448), (1143978, 9079637), (1194238, 12584448), (1208574, 12584448), (1224958, 12584448), (1257726, 12584448), (1454334, 12584448), (1716478, 12584448), (3241130, 9079637), (5386495, 8390144), (7247700, 9513131), (12303, 16713712), (12298, 16748533), (12302, 16713712), (5255855, 11470160), (2635082, 14060213), (5255823, 11470192), (2110730, 14584565), (4207119, 12518896), (13322, 16681973), (14350, 16713712), (28686, 16713712), (45070, 16713712), (5386927, 11339088), (5517999, 11208016), (2635018, 14060277), (5255695, 11470320), (2110474, 14584821)]
private def lf_3 : List (Nat × Nat) := [(4206607, 12519408), (4363253, 8414218), (143615, 15730432), (143550, 15730432), (143614, 15730432), (4338431, 11535616), (79018, 15633237), (145662, 15730432), (159998, 15730432), (176382, 15730432), (209150, 15730432), (405758, 15730432), (667902, 15730432), (2192554, 9079637), (4337919, 11536128), (8296276, 8464555)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30515

theorem PEqualNP.Outside.L_lib_30515 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 7], [7, 19], [8, 20], [9, 21], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 23], [0, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30515.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
