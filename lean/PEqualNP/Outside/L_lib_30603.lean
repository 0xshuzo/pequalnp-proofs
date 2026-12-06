import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30603

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [16, 17], [6, 18], [7, 19], [8, 9], [9, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6, 17], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 13 ∧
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
  a.testBit 4 && b.testBit 13 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(18, [1, 7, 2, 8, 3, 8, 0, 0, 9, 5, 10, 11, 12, 8, 13, 14, 15, 16, 0, 17, 18, 6]), (21, [0, 19, 20, 21, 22, 21, 22, 22, 22, 22, 0, 23, 24, 21, 25, 26, 22, 27, 21, 28, 29, 0]), (12, [30, 0, 0, 31, 30, 31, 30, 30, 30, 30, 30, 32, 0, 31, 33, 34, 30, 35, 31, 36, 37, 38]), (3, [39, 40, 41, 0, 0, 0, 42, 43, 44, 45, 46, 47, 48, 41, 41, 41, 49, 50, 4, 51, 52, 53]), (5, [54, 55, 56, 57, 58, 0, 0, 59, 60, 61, 62, 63, 64, 57, 65, 66, 58, 67, 0, 68, 69, 70]), (7, [71, 72, 73, 74, 75, 74, 75, 0, 0, 0, 76, 77, 78, 74, 79, 80, 75, 81, 74, 82, 83, 84]), (9, [85, 86, 87, 88, 89, 88, 89, 89, 90, 0, 0, 91, 92, 88, 93, 94, 89, 95, 88, 96, 97, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(85973, 270378), (85975, 270376), (2181845, 1320234), (2182101, 271402), (88021, 272426), (85973, 274474), (102359, 286760), (85975, 303144), (151511, 335912), (85975, 401448), (2181845, 1844522), (2182101, 1319978), (1658197, 2368170), (2180052, 276523), (1658199, 2368168), (2163664, 325679), (2182100, 274475), (2184148, 272427), (2180048, 309295), (2196432, 292911), (2294736, 325679), (2687952, 325679), (3212240, 325679), (71633, 319532), (1656150, 2374313), (73681, 319532), (90065, 303148), (106449, 286764), (204753, 319532), (597969, 319532), (1122257, 319532), (2170833, 319532)]
private def lf_1 : List (Nat × Nat) := [(327728, 63503), (327728, 57358), (327728, 57356), (327728, 3735503), (327728, 3211151), (327728, 3211023), (327728, 2162191), (327728, 64527), (327728, 63502), (327728, 61454), (393264, 3801039), (327728, 3866575), (327728, 3735439), (327728, 3210767), (327728, 2161679), (84021, 3942346), (85973, 8234), (81972, 3948491), (85975, 8232), (65584, 3997647), (2181813, 1844554), (2181845, 1058090), (2181685, 1844682), (2182101, 9258), (84020, 3946443), (86068, 3944395), (81968, 3981263), (98352, 3964879), (196656, 3997647), (2181845, 1582378), (2182101, 1057834), (2181173, 1845194)]
private def lf_2 : List (Nat × Nat) := [(84181, 2369066), (610133, 270506), (82132, 2375211), (610135, 270504), (65744, 2424367), (2706261, 271530), (84180, 2373163), (86228, 2371115), (82128, 2407983), (98512, 2391599), (196816, 2424367), (590032, 2424367), (2706261, 1320106), (2181333, 271914), (84949, 2368554), (1658197, 271018), (82900, 2374699), (1658199, 271016), (66256, 2423855), (66512, 2423855), (84948, 2372651), (86996, 2370603), (82896, 2407471), (99280, 2391087), (197584, 2423855), (590800, 2423855), (1115088, 2423855)]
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

end PEqualNP.Outside.L_lib_30603

theorem PEqualNP.Outside.L_lib_30603 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [16, 17], [6, 18], [7, 19], [8, 9], [9, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6, 17], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30603.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
