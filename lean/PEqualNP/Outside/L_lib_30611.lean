import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30611

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [14, 15], [5, 6], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [3, 4], [4, 5, 15], [4, 5], [6, 7], [7, 8, 18], [7, 8], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 13 ∧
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
  a.testBit 12 && b.testBit 13 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 7, 2, 8, 3, 9, 4, 10, 11, 12, 13, 14, 15, 5, 16, 17, 6, 18]), (19, [0, 19, 20, 21, 21, 21, 21, 21, 21, 21, 0, 22, 19, 21, 21, 21, 21, 21, 21, 0, 23]), (15, [24, 25, 26, 25, 0, 0, 27, 28, 29, 30, 31, 32, 25, 33, 34, 0, 35, 36, 37, 38, 39]), (16, [40, 41, 42, 41, 43, 41, 0, 0, 44, 45, 46, 47, 41, 43, 41, 48, 0, 49, 50, 51, 52]), (7, [53, 54, 55, 54, 56, 54, 56, 0, 0, 0, 57, 58, 54, 56, 54, 59, 54, 60, 61, 62, 63]), (5, [64, 65, 66, 65, 67, 0, 0, 68, 69, 70, 71, 72, 65, 67, 65, 73, 0, 74, 75, 76, 77]), (9, [78, 79, 80, 79, 81, 79, 81, 79, 81, 0, 0, 82, 79, 81, 79, 83, 79, 84, 85, 0, 86])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1185106, 649901), (1185090, 649917), (1053954, 1043197), (1053698, 1043453), (610989, 1453394), (4098, 2093053), (610989, 1451346), (1201490, 633517), (1217874, 617133), (1185026, 912125), (1316098, 781053), (1052674, 1044477), (610986, 1453397), (4099, 1041404), (4099, 1041400), (4099, 1043452), (1659562, 404821), (1185762, 59405), (36874, 2043893), (137187, 57356), (1234250, 600757), (1185122, 584333), (1103114, 994037), (1185250, 584205), (1102858, 994293), (137187, 59404), (137187, 57352), (53258, 2043893), (1185122, 649869), (1234186, 862965), (1365258, 731893), (1185762, 583693)]
private def lf_1 : List (Nat × Nat) := [(1101834, 995317), (1054594, 124989), (86058, 1978325), (6019, 122940), (6019, 122936), (1135914, 928469), (1054082, 649789), (1135658, 928725), (6019, 124988), (118826, 1978325), (1266986, 797397), (1398058, 666325), (1054594, 649277), (1134634, 929749), (1054210, 518397), (86186, 1978197), (5635, 516348), (5635, 516344), (1135786, 928597), (5635, 518396), (118954, 1978197), (217258, 1847125), (348330, 1716053), (1054210, 1042685), (1134762, 929621), (1251266, 59453), (20522, 1978325), (202691, 57404), (202691, 57400), (1250626, 584381), (1070378, 928469), (1250754, 584253)]
private def lf_2 : List (Nat × Nat) := [(1070122, 928725), (202691, 59452), (53290, 1978325), (1201450, 797397), (1332522, 666325), (1251266, 583741), (1069098, 929749), (1577986, 519165), (86698, 1453397), (528387, 517116), (528387, 517112), (528387, 519164), (119466, 1453397), (217770, 1322325), (348842, 1191253), (1135274, 404821)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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

end PEqualNP.Outside.L_lib_30611

theorem PEqualNP.Outside.L_lib_30611 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [14, 15], [5, 6], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [3, 4], [4, 5, 15], [4, 5], [6, 7], [7, 8, 18], [7, 8], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30611.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
