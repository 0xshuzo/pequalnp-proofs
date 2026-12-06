import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30604

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 18], [8, 9], [9, 10], [19, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [7, 8], [0, 10, 20], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 21 ∧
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
  a.testBit 16 && b.testBit 21 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 7, 2, 7, 3, 7, 0, 0, 8, 4, 9, 10, 11, 7, 7, 5, 12, 0, 13, 14, 15, 7]), (20, [0, 16, 17, 16, 18, 16, 19, 19, 19, 19, 0, 20, 21, 22, 23, 24, 19, 16, 25, 26, 0, 16]), (12, [27, 0, 0, 28, 29, 30, 27, 27, 27, 27, 31, 32, 0, 33, 34, 35, 27, 36, 37, 27, 38, 39]), (2, [40, 41, 0, 0, 0, 42, 40, 40, 40, 40, 43, 40, 44, 45, 46, 47, 40, 48, 49, 40, 50, 41]), (7, [51, 52, 53, 52, 54, 52, 55, 0, 0, 0, 56, 57, 58, 59, 60, 61, 62, 52, 63, 64, 65, 52]), (2, [40, 66, 0, 0, 0, 42, 40, 40, 40, 40, 43, 40, 44, 45, 46, 6, 40, 48, 49, 40, 50, 67]), (4, [68, 69, 68, 69, 0, 0, 68, 68, 68, 68, 70, 68, 71, 69, 69, 0, 68, 72, 73, 68, 74, 69])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(625621, 2252842), (625365, 2254122), (625621, 2253866), (627669, 2254890), (625621, 2256938), (196608, 3997663), (625365, 2516266), (1149909, 2778154), (625621, 3302442), (363861, 3826346), (1672148, 2258987), (1672144, 2258991), (1115072, 2291775), (1674196, 2256939), (1676244, 2254891), (1680340, 2250795), (1688532, 2242603), (1672128, 2259007), (1901504, 2291775), (1639360, 2291775), (594881, 2285630), (596649, 2418006), (629713, 2252846), (596641, 2418014), (597953, 2285630), (596929, 2285630), (604841, 2409814), (613033, 2401622), (629697, 2252862), (727681, 2418014), (859073, 2285630), (1645505, 2285630)]
private def lf_1 : List (Nat × Nat) := [(196652, 2103297), (592837, 2285626), (196656, 2127879), (592549, 2418010), (593861, 2285626), (596933, 2285626), (601029, 2277434), (609221, 2269242), (625605, 2252858), (723589, 2418010), (854981, 2285626), (1641413, 2285626), (100565, 3827242), (887637, 2252970), (98516, 3833387), (98512, 3833391), (65728, 3866175), (887637, 2253994), (100564, 3831339), (102612, 3829291), (106708, 3825195), (114900, 3817003), (98496, 3833407), (65664, 4128639), (327872, 3866175), (624853, 3302954), (1149141, 2778666), (229408, 2107399), (229408, 2099205), (592853, 2285610), (625605, 2121754), (625605, 2122778)]
private def lf_2 : List (Nat × Nat) := [(625605, 2125850), (625317, 2516314), (854997, 2285610), (625605, 3171354)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30604

theorem PEqualNP.Outside.L_lib_30604 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 18], [8, 9], [9, 10], [19, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [7, 8], [0, 10, 20], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30604.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
