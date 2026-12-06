import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30236

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [5, 10], [4, 6], [6, 11], [3, 4], [0, 12], [1, 2, 8], [1, 2], [2, 5], [3, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 5 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [0, 13, 1, 11, 14, 14, 0, 15, 16, 17, 12, 0, 18]), (5, [19, 20, 2, 0, 0, 0, 21, 22, 23, 24, 9, 10, 25]), (3, [26, 3, 27, 0, 0, 4, 0, 28, 29, 5, 27, 30, 8]), (12, [0, 0, 31, 31, 32, 32, 32, 33, 34, 35, 31, 32, 0]), (10, [36, 37, 38, 0, 39, 0, 40, 41, 42, 43, 0, 44, 45]), (10, [36, 46, 38, 0, 39, 0, 47, 41, 42, 6, 0, 44, 48]), (1, [49, 0, 0, 49, 49, 49, 49, 49, 49, 0, 7, 49, 49]), (2, [50, 51, 0, 52, 53, 0, 54, 55, 56, 57, 0, 58, 59]), (6, [0, 60, 61, 61, 62, 62, 0, 63, 64, 65, 61, 62, 0]), (2, [50, 66, 0, 67, 53, 0, 68, 55, 56, 69, 0, 58, 70]), (4, [71, 72, 73, 73, 0, 74, 0, 75, 76, 77, 73, 0, 78]), (10, [36, 79, 38, 0, 80, 0, 81, 41, 42, 82, 0, 83, 84]), (2, [50, 85, 0, 86, 87, 0, 88, 55, 56, 89, 0, 90, 91])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1229, 2610), (1229, 2096), (1357, 2738), (1229, 2866), (1229, 2608), (1229, 6706), (3100, 931), (3100, 546), (3100, 5091), (3100, 930), (3100, 802), (3100, 544), (3100, 5027), (1165, 6770), (1036, 7155), (1164, 7027), (1292, 6899), (3084, 5107), (5196, 2995), (1038, 6256), (5324, 2867), (5452, 2739), (1038, 6768), (1157, 6778), (1030, 40), (1028, 7163), (3092, 5099), (1221, 40), (1156, 7035), (1284, 6907), (1540, 40), (3076, 5115)]
private def lf_1 : List (Nat × Nat) := [(5126, 40), (1030, 552), (1221, 552), (5126, 552), (1540, 6651), (133, 7802), (6, 552), (524, 7667), (2068, 6123), (197, 552), (132, 8059), (260, 7931), (516, 7675), (2052, 6139), (4102, 552), (5261, 2674), (1100, 2995), (5134, 2160), (1228, 2867), (1356, 2739), (5134, 2672), (6, 1056), (2076, 1056), (197, 1056), (516, 1056), (4102, 1056), (1181, 6754), (1229, 562), (1052, 7139), (1229, 48), (1180, 7011), (1308, 6883)]
private def lf_2 : List (Nat × Nat) := [(1229, 560), (1229, 4658), (1030, 2104), (3221, 4714), (1221, 2104), (1540, 2104), (3205, 4730), (5126, 2104), (6, 3128), (205, 3120), (2197, 4714), (197, 3128), (516, 3128), (2181, 4730), (4102, 3128)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 6 1 (extend g_0 11 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 11 (extend g_0 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 12 (extend g_0 11 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1229) (b := 2610) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact sound deg 2 11 _ sub' cert_1
  · exact good_sound (a := 1229) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1229) (b := 2096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1357) (b := 2738) sub' (by decide)
  · exact good_sound (a := 1229) (b := 2866) sub' (by decide)
  · exact good_sound (a := 1229) (b := 2608) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 1229) (b := 6706) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30236

theorem PEqualNP.Outside.L_lib_30236 : let N : List (List ℕ) := [[7, 8], [2, 9], [5, 10], [4, 6], [6, 11], [3, 4], [0, 12], [1, 2, 8], [1, 2], [2, 5], [3, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30236.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
