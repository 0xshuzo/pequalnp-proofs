import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30582

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [9, 10], [0, 10, 19], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 12 && b.testBit 15 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 5, 2, 0, 0, 0, 6, 3, 7, 4, 8, 9, 5, 5, 10, 11, 12, 13, 14, 15]), (19, [0, 16, 17, 18, 19, 19, 19, 19, 19, 19, 0, 20, 16, 16, 21, 19, 22, 19, 19, 0]), (14, [23, 24, 0, 0, 25, 26, 27, 28, 29, 30, 31, 32, 24, 33, 0, 34, 35, 36, 37, 38]), (5, [39, 40, 41, 42, 43, 0, 0, 0, 44, 45, 46, 47, 40, 40, 48, 43, 49, 50, 51, 52]), (7, [53, 54, 55, 56, 57, 57, 57, 0, 0, 0, 58, 59, 54, 54, 60, 57, 61, 62, 63, 64])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(12298, 1019893), (144714, 887477), (144650, 887541), (13322, 1018869), (332789, 59402), (340983, 49160), (340983, 32776), (77834, 954357), (144394, 887797), (275466, 756725), (537610, 494581), (537258, 232789), (12299, 1016820), (210262, 819880), (77839, 951280), (12299, 1018868), (210262, 836264), (12299, 1016816), (28675, 98316), (20482, 1019901), (291827, 98316), (291811, 98316), (291779, 98316), (291715, 98316), (291587, 98316), (291331, 98316), (29698, 1018877), (30722, 98316), (28674, 1019901), (69644, 978931), (357363, 32780), (160770, 887805)]
private def lf_1 : List (Nat × Nat) := [(290819, 98316), (552963, 98316), (276362, 100405), (12330, 1019861), (275339, 98356), (340951, 32808), (340879, 32816), (144682, 887509), (144778, 887349), (13354, 1018837), (275339, 100404), (340951, 49192), (77866, 954325), (144426, 887765), (275498, 756693), (537642, 494549), (275978, 100597), (12458, 1019733), (274955, 98548), (340823, 32936), (340495, 33008), (13482, 1018709), (274955, 100596), (340823, 49320), (77994, 954197), (144554, 887637), (275626, 756565), (537770, 494421)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30582

theorem PEqualNP.Outside.L_lib_30582 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [9, 10], [0, 10, 19], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30582.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
