import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30560

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [17, 18], [19, 20], [6, 7], [7, 21], [8, 9], [9, 10], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6, 20], [5, 6], [7, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 7, 2, 7, 4, 0, 0, 0, 8, 6, 9, 10, 11, 7, 12, 13, 14, 7, 15, 16, 17, 18, 19]), (9, [0, 20, 21, 20, 21, 20, 21, 21, 21, 0, 0, 22, 23, 20, 24, 21, 21, 20, 25, 21, 21, 21, 26]), (14, [27, 28, 0, 0, 29, 3, 30, 31, 32, 33, 34, 35, 36, 37, 0, 38, 39, 40, 41, 42, 43, 44, 45]), (18, [46, 47, 48, 47, 0, 0, 49, 50, 51, 52, 53, 54, 55, 47, 56, 57, 58, 59, 0, 60, 61, 62, 63]), (14, [27, 28, 0, 0, 64, 5, 30, 31, 32, 33, 34, 35, 36, 37, 0, 65, 66, 67, 68, 42, 43, 44, 45]), (18, [46, 47, 69, 47, 0, 0, 49, 50, 51, 52, 53, 54, 55, 47, 56, 57, 58, 59, 0, 60, 61, 62, 63]), (7, [70, 71, 72, 71, 72, 71, 72, 0, 0, 0, 73, 74, 75, 71, 76, 77, 78, 71, 79, 80, 81, 72, 82])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(139306, 7970773), (4334890, 3775189), (4334634, 3775445), (141354, 7968725), (143402, 7966677), (155690, 7970773), (172074, 7938005), (204842, 7905237), (401450, 7970773), (663594, 7446485), (1187882, 6922197), (6432042, 1678037), (4333610, 3776469), (139946, 7970133), (141355, 3769300), (143403, 3771348), (141355, 3773396), (141355, 3785684), (141355, 4031444), (4334250, 3775829), (26627, 2064444), (16386, 8364029), (551891, 491564), (27587, 2064444), (27523, 2064444), (27395, 2064444), (27139, 2064444), (4219906, 4168701), (26626, 8361981), (28674, 8359933), (24578, 8364029), (584659, 458796)]
private def lf_1 : List (Nat × Nat) := [(617427, 426028), (682963, 360492), (814035, 229420), (551875, 1540156), (1076163, 1015868), (2124675, 2064444), (4218882, 4169725), (403467, 1671220), (270346, 7970805), (27619, 491532), (404427, 1671220), (404363, 1671220), (404235, 1671220), (403979, 1671220), (4596746, 3775477), (403466, 7968757), (405514, 7966709), (417802, 7970805), (434186, 7938037), (466954, 7905269), (401418, 7970805), (928715, 1146932), (1453003, 622644), (2501515, 1671220), (4595722, 3776501), (6841682, 498349), (6874450, 465581), (6907218, 432813), (6972754, 367277), (7103826, 236205), (548914, 491532), (4335146, 3774677)]
private def lf_2 : List (Nat × Nat) := [(139434, 7970645), (141867, 3768532), (4334762, 3775317), (141482, 7968597), (143530, 7966549), (155818, 7970645), (172202, 7937877), (204970, 7905109), (401578, 7970645), (663722, 7446357), (1188010, 6922069), (4333738, 3776341)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30560

theorem PEqualNP.Outside.L_lib_30560 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [19, 20], [6, 7], [7, 21], [8, 9], [9, 10], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6, 20], [5, 6], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30560.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
