import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31045

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 3], [0, 2, 6], [0, 1, 14], [1, 4], [2, 5], [1, 2], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 32).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 32) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 32) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 32 ∧ st.testBit v = true}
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
  a.testBit 16 && b.testBit 17 && closed g a && closed g b &&
    (List.range 32).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [4, 0, 0, 4, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 1, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]), (13, [0, 29, 0, 30, 31, 32, 29, 29, 29, 29, 29, 29, 29, 0, 33, 34, 2, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29]), (16, [0, 35, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 0, 0, 3, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]), (31, [0, 0, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(65593, 4294901702), (65785, 4294885382), (65721, 4294885446), (66361, 4294885446), (66105, 4294885830), (68665, 4294885830), (67641, 4294887366), (77881, 4294887366), (73785, 4294893510), (81977, 4294852550), (98361, 4294852550), (327737, 196550), (1638457, 196550), (1114169, 982982), (6357049, 982982), (4259897, 4128710), (25231417, 4128710), (16842809, 16711622), (100728889, 16711622), (67174457, 67043270), (402718777, 67043270), (268501049, 268369862), (1610678329, 268369862), (1073807417, 1073676230), (2147549241, 1073676230), (65541, 4294852546), (65541, 4294852602), (65541, 4294852594), (65541, 4294852578), (65541, 4294901698), (65541, 4294885314), (65542, 4294836281)]
private def lf_1 : List (Nat × Nat) := [(81866, 4294852613), (114708, 4294852555), (81890, 4294852637), (65606, 4294836281), (65926, 4294836281), (65798, 4294836281), (67078, 4294836281), (66566, 4294836281), (79872, 4294887423), (77824, 4294889471), (73728, 4294893567), (114688, 4294852607), (98304, 4294868991), (589830, 393273), (3211270, 393273), (2162694, 1966137), (12648454, 1966137), (8454150, 8257593), (50397190, 8257593), (33619974, 33423417), (201392134, 33423417), (134283270, 134086713), (805371910, 134086713), (536936454, 536739897), (3221291014, 536739897), (2147549190, 2147352633), (4294819844, 147451), (65539, 4294836280), (65539, 4294836272), (65539, 4294836256), (4294819908, 131131), (4294820228, 131131)]
private def lf_2 : List (Nat × Nat) := [(4294820100, 131323), (4294821380, 131323), (4294820868, 132091), (4294785024, 182271), (4294782976, 184319), (4294778880, 188415), (4294819840, 147455), (4294803456, 163839), (4294770688, 196607), (65539, 4294836224)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 4 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (32, [])
      decide (v < 32 ∧ (g v).length < 3) && (List.range 32).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 4
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 32) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 32, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 32, w ≠ v → w ∉ g v →
      (∀ u < 32, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (32, []) = entry at hc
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31045

theorem PEqualNP.Outside.L_lib_31045 : let N : List (List ℕ) := [[1, 2, 3], [0, 2, 6], [0, 1, 14], [1, 4], [2, 5], [1, 2], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31045.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
