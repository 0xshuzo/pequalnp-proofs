import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30526

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 11 ∧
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
  a.testBit 4 && b.testBit 11 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 6, 0, 0, 7, 2, 8, 3, 9, 4, 10, 6, 11, 6, 0, 12, 13, 5, 14, 15, 16, 17, 18]), (22, [0, 19, 20, 21, 22, 22, 22, 22, 22, 22, 0, 23, 24, 25, 19, 26, 27, 28, 29, 22, 30, 31, 0]), (17, [32, 33, 34, 34, 0, 0, 35, 36, 37, 38, 39, 34, 40, 41, 33, 34, 34, 0, 42, 43, 44, 45, 46]), (5, [47, 48, 49, 50, 51, 0, 0, 0, 52, 53, 54, 55, 56, 57, 48, 58, 59, 60, 61, 62, 63, 64, 65]), (7, [66, 67, 68, 69, 70, 70, 71, 0, 0, 0, 72, 73, 74, 75, 67, 76, 77, 78, 79, 71, 80, 81, 82]), (3, [83, 84, 85, 0, 0, 86, 87, 88, 89, 90, 91, 85, 92, 93, 84, 85, 85, 0, 94, 95, 96, 97, 98])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2659317, 26626), (804178, 6527661), (2134709, 1600834), (2659061, 27906), (2659317, 27650), (816466, 6523565), (845138, 6494893), (877906, 6462125), (2134709, 1862978), (3183349, 552194), (2659061, 1076482), (4756469, 2124802), (2659317, 4221954), (824661, 6449834), (6849524, 30723), (6816760, 30723), (4719600, 30723), (808275, 6523564), (6853620, 26627), (6824952, 22531), (6849520, 30723), (6882288, 30723), (6947824, 30723), (7078896, 30723), (7865328, 30723), (6816752, 30723), (2639858, 235533), (2659317, 157706), (2642931, 231436), (2134709, 1731914), (542066, 6527629), (2659061, 158986)]
private def lf_1 : List (Nat × Nat) := [(542194, 6527501), (2659317, 158730), (2639858, 235532), (2642931, 239628), (2134709, 1994058), (3183349, 683274), (2659061, 1207562), (4756469, 2255882), (2659317, 4353034), (36917, 6320002), (2921429, 157738), (32820, 6324099), (56, 6324099), (48, 6324099), (2921173, 159018), (2134581, 28034), (2921429, 158762), (2905043, 231468), (36916, 6320003), (8248, 6315907), (32816, 6324099), (65584, 6324099), (131120, 6324099), (262192, 6324099), (3445461, 683306), (2921173, 1207594), (2134069, 4222850), (4231221, 2125698), (561397, 6319618), (2921301, 157866), (557300, 6323715), (524536, 6323715)]
private def lf_2 : List (Nat × Nat) := [(176, 6323715), (524528, 6323715), (2921301, 158890), (2904915, 231596), (561396, 6319619), (532728, 6315523), (557296, 6323715), (590064, 6323715), (655600, 6323715), (786672, 6323715), (1573104, 6323715), (2658549, 4222466), (4755701, 2125314), (2779122, 104461), (2659317, 26634), (2782195, 100364), (943442, 6396589), (2134709, 1600842), (681330, 6396557), (2659061, 27914), (681458, 6396429), (2659317, 27658), (2779122, 104460), (2774003, 108556), (2134709, 1862986), (3183349, 552202), (2659061, 1076490), (4756469, 2124810), (2659317, 4221962)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30526

theorem PEqualNP.Outside.L_lib_30526 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30526.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
