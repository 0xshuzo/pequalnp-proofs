import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30529

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [6, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [6, 7], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 17 ∧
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
  a.testBit 2 && b.testBit 17 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(18, [10, 1, 11, 2, 12, 0, 0, 13, 7, 14, 8, 15, 16, 17, 18, 19, 20, 12, 0, 21, 22, 9]), (21, [0, 0, 23, 24, 25, 26, 26, 26, 26, 26, 26, 27, 28, 29, 30, 31, 32, 26, 25, 26, 26, 0]), (14, [33, 33, 0, 0, 34, 33, 33, 33, 33, 33, 33, 33, 33, 33, 0, 35, 3, 33, 34, 33, 33, 33]), (21, [0, 0, 23, 4, 25, 36, 36, 36, 36, 36, 36, 27, 28, 37, 38, 31, 39, 36, 25, 36, 36, 0]), (3, [40, 5, 41, 0, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 6, 52, 0, 0, 53, 54, 55, 56]), (12, [57, 0, 0, 58, 57, 57, 57, 57, 57, 57, 57, 57, 0, 59, 60, 61, 62, 57, 57, 57, 57, 57]), (12, [63, 0, 0, 64, 63, 63, 63, 63, 63, 63, 63, 63, 0, 59, 64, 65, 66, 63, 63, 63, 63, 63]), (6, [67, 68, 69, 70, 71, 72, 0, 0, 0, 73, 74, 75, 76, 77, 78, 79, 80, 72, 71, 72, 81, 82]), (8, [83, 84, 85, 86, 87, 88, 88, 88, 0, 0, 0, 89, 90, 91, 92, 93, 94, 88, 87, 88, 95, 96]), (10, [0, 97, 98, 99, 100, 101, 101, 101, 101, 101, 0, 102, 103, 104, 105, 106, 107, 101, 100, 101, 101, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(296981, 3893226), (294932, 3899371), (69613, 393232), (1346197, 2844010), (1346069, 2844138), (296980, 3897323), (299028, 3895275), (303124, 3891179), (311316, 3882987), (69613, 426000), (360468, 3833835), (1870485, 2319722), (1345557, 2844650), (2393428, 1800875), (303126, 3868648), (1641133, 2491728), (335902, 3803104), (2395476, 1798827), (2397524, 1796779), (311318, 3876840), (303126, 3885032), (1641133, 2524496), (303126, 3868640), (327708, 3833827), (1641133, 2516306), (1641133, 2549074), (327708, 3803104), (2401620, 1792683), (2409812, 1784491), (2458964, 1735339), (2061, 4155378), (12, 4161523)]
private def lf_1 : List (Nat × Nat) := [(262172, 3899363), (1575597, 2581842), (2098508, 2063027), (1051277, 3106162), (2098444, 2063091), (1051149, 3106290), (2098188, 2063347), (2060, 4159475), (4108, 4157427), (8204, 4153331), (32780, 4161523), (262156, 3899379), (1575565, 2581874), (1050637, 3106802), (2097164, 2064371), (8206, 4071409), (2401622, 1776297), (2409814, 1784489), (8206, 4153329), (8206, 4104177), (8206, 4136945), (16396, 4071409), (2401622, 1792681), (16396, 4104177), (16396, 4136945), (297045, 3893162), (298773, 745578), (294996, 3899307), (298773, 721000), (593837, 393296), (331549, 655456), (1346133, 2844074)]
private def lf_2 : List (Nat × Nat) := [(1346325, 2843754), (297044, 3897259), (299092, 3895211), (303188, 3891115), (311380, 3882923), (593837, 426064), (360532, 3833771), (1345621, 2844586), (298773, 2842730), (297301, 3892906), (298005, 745962), (295252, 3899051), (298005, 721384), (593581, 393552), (330781, 655840), (297300, 3897003), (299348, 3894955), (303444, 3890859), (311636, 3882667), (593581, 426320), (360788, 3833515), (1345877, 2844330), (298005, 2843114), (2394133, 1796074), (296276, 1800875), (2394133, 1771496), (1641133, 394576), (2426909, 1705952), (298324, 1798827), (300372, 1796779), (304468, 1792683), (312660, 1784491)]
private def lf_3 : List (Nat × Nat) := [(1641133, 427344), (361812, 1735339)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30529

theorem PEqualNP.Outside.L_lib_30529 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [6, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [6, 7], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30529.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
