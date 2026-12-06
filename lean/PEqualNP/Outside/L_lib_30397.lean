import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30397

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [12, 13], [5, 14], [6, 15], [0, 16], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5, 13], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 12 ∧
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
  a.testBit 1 && b.testBit 12 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 10, 0, 0, 11, 2, 12, 13, 14, 15, 0, 16, 3, 17, 18, 9, 19]), (15, [0, 20, 21, 22, 23, 24, 0, 25, 26, 20, 27, 28, 24, 29, 23, 0, 30]), (13, [31, 32, 33, 34, 0, 0, 35, 36, 37, 32, 38, 39, 40, 0, 41, 42, 43]), (13, [4, 32, 5, 34, 0, 0, 35, 36, 37, 32, 38, 6, 40, 0, 41, 8, 43]), (15, [0, 20, 44, 22, 45, 45, 0, 46, 47, 20, 48, 49, 45, 29, 45, 0, 30]), (8, [50, 0, 0, 51, 50, 50, 50, 50, 0, 52, 53, 54, 50, 55, 50, 50, 50]), (2, [56, 57, 0, 0, 58, 59, 60, 61, 62, 57, 63, 0, 64, 7, 65, 66, 67]), (8, [68, 0, 0, 51, 68, 68, 68, 68, 0, 52, 69, 70, 68, 55, 68, 68, 68]), (5, [71, 72, 73, 74, 75, 0, 0, 76, 77, 72, 78, 79, 80, 81, 75, 0, 82]), (5, [83, 72, 84, 74, 85, 0, 0, 76, 77, 72, 86, 87, 80, 81, 85, 0, 82])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1026, 129533), (83538, 47533), (67138, 63933), (1666, 129405), (1794, 129277), (1538, 129533), (85586, 45485), (91730, 39341), (83522, 47549), (67074, 63997), (41514, 88533), (1667, 63548), (84566, 45096), (1667, 61488), (90718, 36896), (41642, 88405), (41770, 88277), (84566, 46120), (1667, 63544), (84566, 45088), (107050, 22997), (67170, 14733), (8714, 121333), (67170, 14348), (68214, 12296), (74314, 55733), (8842, 121205), (8970, 121077), (68214, 13320), (67170, 14344), (68214, 12288), (90698, 39349)]
private def lf_1 : List (Nat × Nat) := [(67170, 47501), (74250, 55797), (8843, 55348), (8847, 53296), (8971, 55476), (8843, 55604), (8847, 54320), (8847, 55344), (8718, 119281), (84566, 45481), (85078, 45993), (8718, 120305), (8718, 121329), (84566, 45473), (647, 14344), (518, 14344), (66166, 14344), (66150, 14344), (66118, 14344), (646, 14344), (774, 14344), (1542, 14344), (10762, 119285), (82534, 14344), (33415, 14344), (66054, 14344), (10766, 119281), (10766, 120305), (90710, 39337), (107082, 22965), (8746, 88533), (41611, 22580)]
private def lf_2 : List (Nat × Nat) := [(84566, 12328), (41615, 20528), (8874, 88405), (9002, 88277), (90718, 5152), (41615, 22576), (90718, 4128), (84566, 12320), (74282, 22997), (99906, 31165), (34435, 30780), (34435, 28720), (84566, 13352), (34435, 30776)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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

end PEqualNP.Outside.L_lib_30397

theorem PEqualNP.Outside.L_lib_30397 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [12, 13], [5, 14], [6, 15], [0, 16], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5, 13], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30397.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
