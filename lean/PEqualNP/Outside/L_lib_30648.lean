import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30648

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [17, 18], [7, 8], [8, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [6, 7, 18], [6, 7], [8, 9], [0, 10, 21], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 17 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [6, 1, 7, 2, 8, 3, 0, 0, 0, 9, 4, 6, 10, 11, 12, 13, 5, 14, 15, 16, 17, 18]), (10, [0, 0, 19, 20, 21, 22, 23, 24, 24, 24, 0, 25, 26, 27, 28, 29, 30, 24, 24, 24, 24, 24]), (14, [31, 31, 0, 0, 32, 33, 34, 35, 36, 37, 38, 31, 39, 40, 0, 41, 42, 43, 44, 45, 46, 47]), (16, [48, 48, 48, 48, 0, 0, 49, 50, 51, 52, 53, 48, 54, 48, 55, 56, 0, 57, 58, 59, 60, 61]), (8, [62, 63, 64, 65, 66, 67, 68, 69, 0, 0, 0, 62, 70, 71, 72, 73, 74, 69, 75, 69, 76, 77]), (3, [78, 78, 79, 0, 0, 80, 81, 82, 83, 84, 85, 78, 86, 78, 87, 88, 0, 89, 90, 91, 92, 93])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(34901, 4155306), (339371, 163924), (339375, 131152), (1083989, 1009066), (339371, 168020), (347563, 172116), (339371, 180308), (339375, 163920), (273855, 131136), (297045, 3893162), (1608277, 484778), (1083477, 3106730), (2132053, 2058154), (1911467, 165204), (43095, 4130728), (1911471, 132432), (10335, 4065184), (1845951, 132416), (10335, 4065152), (1913515, 167252), (1911467, 169300), (51287, 4138920), (43095, 4147112), (1911471, 165200), (10335, 4130720), (18435, 458872), (1903277, 157010), (290211, 196696), (1837757, 156994), (28035, 458872), (27907, 458872), (1075715, 458872)]
private def lf_1 : List (Nat × Nat) := [(27651, 458872), (30723, 458872), (26627, 458872), (1903277, 189778), (355747, 131160), (2141, 4089730), (290179, 196728), (552195, 458872), (1075203, 458872), (2123779, 458872), (75791, 393312), (1870517, 222538), (77199, 393312), (77071, 393312), (1124879, 393312), (76815, 393312), (79887, 393312), (92175, 393312), (108559, 393312), (297077, 3893130), (339343, 131168), (601359, 393312), (1124367, 393312), (2172943, 393312), (35157, 4155050), (35925, 1008042), (1911467, 164180), (44119, 983464), (1911471, 131408), (11359, 917920), (1845951, 131392), (273535, 655744)]
private def lf_2 : List (Nat × Nat) := [(1911467, 168276), (52311, 991656), (44119, 999848), (1911471, 164176), (11359, 983456), (11359, 917888), (1083733, 3106474), (2132309, 2057898), (10251, 458864), (10255, 458864), (273839, 196688), (1870517, 157002), (11663, 458864), (11535, 458864), (1059343, 458864), (11279, 458864), (14351, 458864), (26639, 458864), (43023, 458864), (362613, 3827594), (273807, 196720), (535823, 458864), (1058831, 458864), (2107407, 458864)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30648

theorem PEqualNP.Outside.L_lib_30648 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [17, 18], [7, 8], [8, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [6, 7, 18], [6, 7], [8, 9], [0, 10, 21], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30648.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
