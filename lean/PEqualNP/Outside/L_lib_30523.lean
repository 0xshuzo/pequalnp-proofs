import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30523

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 20 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 8, 2, 9, 3, 10, 4, 0, 0, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 5, 20, 21, 22]), (22, [0, 23, 24, 25, 26, 27, 28, 29, 30, 30, 0, 31, 32, 33, 34, 35, 26, 36, 37, 38, 30, 30, 0]), (12, [39, 0, 0, 40, 41, 42, 43, 44, 39, 39, 39, 39, 0, 45, 46, 47, 41, 48, 49, 50, 39, 39, 39]), (2, [51, 51, 0, 0, 0, 52, 53, 54, 51, 51, 51, 51, 51, 51, 51, 55, 56, 57, 58, 59, 51, 51, 51]), (18, [60, 61, 62, 63, 64, 64, 0, 0, 65, 66, 67, 68, 69, 70, 71, 72, 64, 73, 0, 74, 75, 76, 77]), (2, [51, 51, 0, 0, 0, 52, 78, 54, 51, 51, 51, 51, 51, 51, 51, 55, 79, 80, 58, 6, 51, 51, 51]), (6, [81, 82, 83, 84, 85, 86, 0, 7, 87, 88, 89, 90, 91, 92, 93, 94, 85, 95, 96, 0, 0, 97, 98]), (18, [99, 100, 101, 102, 103, 103, 0, 0, 104, 105, 106, 107, 108, 109, 110, 111, 103, 112, 0, 113, 75, 114, 115])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2689877, 1368234), (2689877, 1343656), (2689877, 1310880), (2689877, 1369258), (2691925, 1370282), (2689877, 1372330), (2689877, 1368232), (2689877, 1360040), (2689877, 1343648), (2755413, 1376416), (2689877, 1441952), (2689909, 1310848), (2689909, 1048704), (4787029, 3466410), (2689877, 5563562), (593237, 7660202), (6882132, 1374379), (593237, 7635624), (4784976, 1374383), (593237, 7602848), (329909, 7865152), (593269, 7340672), (592117, 7340800), (6884180, 1372331), (6886228, 1370283), (6890324, 1366187), (6898516, 1357995), (593237, 7635616), (329909, 7996224), (593269, 7602816), (329909, 7865088), (590068, 7347969)]
private def lf_1 : List (Nat × Nat) := [(599382, 7641769), (2691921, 1343660), (599382, 7608993), (327860, 7872321), (599414, 7346817), (607574, 7649961), (599382, 7658153), (599382, 7641761), (327860, 8003393), (599414, 7608961), (327860, 7872257), (590064, 7372551), (599386, 7608997), (327856, 7896903), (599418, 7346821), (599386, 7641765), (393392, 7962439), (327856, 8027975), (599418, 7608965), (327856, 7896839), (329781, 1573056), (335926, 1573056), (327732, 1573056), (327736, 1573056), (327728, 1573056), (2427701, 1573056), (2427445, 1573056), (330805, 1573056), (329780, 1573056), (331828, 1573056), (335924, 1573056), (344116, 1573056)]
private def lf_2 : List (Nat × Nat) := [(360496, 1573056), (458800, 1573056), (2951989, 1048768), (590032, 7667503), (2426933, 1573056), (4524085, 1573056), (852144, 7372615), (917680, 7438151), (852144, 7503687), (67701, 1572992), (73846, 1572992), (65652, 1572992), (65656, 7896967), (65616, 8191919), (65648, 7896967), (2165621, 1572992), (2165365, 1572992), (68725, 1572992), (67700, 1572992), (69748, 1572992), (73844, 1572992), (82036, 1572992), (98416, 7896967), (196720, 7896967), (327792, 7896967), (2164853, 1572992), (4262005, 1572992), (329781, 1572992), (335926, 1572992), (327732, 1572992), (327736, 7896967), (327728, 7896967)]
private def lf_3 : List (Nat × Nat) := [(2427701, 1572992), (2427445, 1572992), (330805, 1572992), (329780, 1572992), (331828, 1572992), (335924, 1572992), (344116, 1572992), (360496, 7896967), (458800, 7896967), (2165461, 1893674), (2426933, 1572992), (4524085, 1572992)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30523

theorem PEqualNP.Outside.L_lib_30523 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30523.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
