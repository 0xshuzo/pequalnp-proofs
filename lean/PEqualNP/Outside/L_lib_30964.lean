import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30964

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [15, 16], [17, 18], [19, 20], [8, 9], [9, 10], [10, 21], [22, 23, 24], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6, 16], [5, 6], [6, 7, 18], [6, 7], [7, 8, 20], [7, 8], [0, 10], [0, 1, 23, 24], [0, 1, 24], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 25).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 25) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 25 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 22 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 22 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [5, 0, 0, 6, 1, 7, 2, 8, 3, 9, 4, 5, 0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 5, 19, 5]), (2, [20, 21, 0, 0, 0, 22, 23, 24, 25, 26, 27, 28, 20, 21, 29, 30, 31, 32, 33, 34, 35, 36, 21, 37, 21]), (16, [38, 39, 39, 39, 39, 0, 0, 40, 41, 42, 43, 44, 38, 39, 39, 39, 0, 45, 46, 47, 48, 49, 39, 50, 39]), (20, [51, 52, 52, 52, 52, 52, 52, 0, 0, 53, 54, 55, 51, 52, 52, 52, 52, 52, 52, 52, 0, 56, 52, 57, 52]), (8, [58, 59, 60, 61, 62, 63, 64, 65, 0, 0, 0, 66, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8554430, 20977665), (2251433, 31040854), (2235041, 31057246), (2101889, 31450494), (8553918, 23075329), (2259625, 31032662), (2251425, 31040862), (2267809, 31024478), (2300577, 30991710), (2235009, 31319422), (2366081, 31188350), (2628225, 30926206), (3152513, 30401918), (8554430, 23074817), (16943038, 12589057), (8562618, 20977669), (8560561, 20979718), (2230949, 31057242), (2267825, 30942534), (2099845, 31450490), (2267825, 29369606), (8562106, 23075333), (2268081, 29369350), (8558513, 20981766), (2247333, 31040858), (2263717, 31024474), (2296485, 30991706), (2230917, 31319418), (2361989, 31188346), (2624133, 30926202), (3148421, 30401914), (8562618, 23074821)]
private def lf_1 : List (Nat × Nat) := [(16949169, 12591110), (8546218, 21075989), (8921025, 21094430), (2165397, 31352170), (2628289, 29484318), (8545706, 23173653), (2628545, 29484062), (8918977, 21096478), (2329237, 31221098), (2460309, 31090026), (2722453, 30827882), (3246741, 30303594), (8546218, 23173141), (17309633, 12705822), (8546218, 22648917), (8394625, 23060606), (8545706, 24746581), (2102145, 31450238), (8394625, 23062654), (8546218, 24746069), (16783233, 14671998), (8545962, 22649173), (164286, 29367297), (164284, 29367297), (164280, 29367297), (164272, 29367297), (131488, 29367297), (524736, 29367297), (384, 29367297), (166334, 29365249), (172476, 29367297), (180656, 29367297)]
private def lf_2 : List (Nat × Nat) := [(164256, 29367297), (197024, 29367297), (131456, 29367297), (262528, 29367297), (524672, 29367297), (1048960, 29367297), (8545962, 24746325), (8394369, 23060862), (8552894, 20978689), (16941502, 12590081)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (25, []) = entry at hc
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30964

theorem PEqualNP.Outside.L_lib_30964 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [15, 16], [17, 18], [19, 20], [8, 9], [9, 10], [10, 21], [22, 23, 24], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6, 16], [5, 6], [6, 7, 18], [6, 7], [7, 8, 20], [7, 8], [0, 10], [0, 1, 23, 24], [0, 1, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30964.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
