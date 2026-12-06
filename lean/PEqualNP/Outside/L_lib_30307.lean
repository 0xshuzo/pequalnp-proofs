import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30307

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [3, 4], [5, 6], [4, 11], [2, 6], [6, 12], [0, 7], [0, 1], [1, 9], [3, 10], [1, 3], [2, 4], [7, 13], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [24, 1, 0, 25, 4, 0, 0, 5, 26, 27, 28, 29, 18, 21]), (11, [30, 2, 0, 30, 0, 30, 30, 30, 30, 30, 30, 0, 30, 30]), (10, [31, 0, 32, 0, 33, 31, 31, 31, 31, 31, 0, 3, 31, 31]), (3, [34, 35, 35, 0, 0, 34, 34, 34, 34, 34, 34, 0, 34, 34]), (11, [36, 36, 0, 36, 0, 36, 36, 36, 36, 36, 36, 0, 36, 36]), (7, [0, 0, 37, 38, 6, 39, 7, 0, 40, 41, 42, 43, 39, 39]), (1, [44, 0, 45, 0, 0, 46, 44, 46, 44, 44, 47, 48, 46, 46]), (11, [49, 8, 0, 49, 0, 49, 49, 13, 49, 49, 49, 0, 49, 49]), (10, [32, 0, 32, 0, 50, 51, 32, 9, 32, 32, 0, 12, 51, 52]), (6, [0, 53, 54, 55, 56, 57, 0, 0, 10, 11, 58, 59, 57, 60]), (0, [0, 0, 61, 62, 63, 64, 61, 64, 0, 65, 66, 67, 64, 68]), (8, [69, 0, 69, 70, 71, 72, 69, 72, 0, 0, 73, 74, 72, 75]), (3, [76, 77, 78, 0, 0, 77, 76, 77, 76, 76, 76, 0, 77, 77]), (10, [32, 0, 32, 0, 50, 51, 32, 14, 32, 32, 0, 17, 51, 52]), (6, [0, 79, 54, 55, 56, 57, 0, 0, 15, 16, 80, 59, 57, 60]), (0, [0, 0, 61, 81, 63, 64, 61, 64, 0, 82, 83, 84, 64, 68]), (8, [69, 0, 69, 85, 71, 72, 69, 72, 0, 0, 73, 86, 72, 75]), (3, [76, 77, 78, 0, 0, 77, 76, 77, 76, 76, 76, 0, 77, 77]), (7, [0, 0, 87, 88, 19, 39, 20, 0, 89, 90, 91, 92, 39, 39]), (1, [93, 0, 94, 0, 0, 46, 93, 46, 93, 93, 47, 95, 46, 46]), (13, [96, 97, 98, 99, 100, 101, 0, 0, 102, 103, 104, 105, 101, 0]), (7, [0, 0, 106, 107, 22, 39, 23, 0, 108, 109, 110, 111, 39, 39]), (1, [112, 0, 113, 0, 0, 46, 112, 46, 112, 112, 47, 114, 46, 46]), (13, [115, 116, 117, 118, 119, 101, 0, 0, 120, 121, 122, 123, 101, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2829, 12530), (2060, 14323), (2828, 12531), (2572, 12787), (3084, 12787), (2052, 14331), (22, 16361), (22, 14305), (1861, 14506), (2062, 14321), (22, 14313), (14, 16369), (20, 16363), (132, 16251), (2188, 14195), (87, 12448), (2956, 12403), (2700, 12659), (3212, 12659), (2180, 14203), (148, 14179), (134, 16249), (861, 12450), (861, 13474), (2182, 14201), (150, 16233), (1877, 14506), (150, 14177), (10053, 6314), (86, 14241), (68, 16299), (92, 14241)]
private def lf_1 : List (Nat × Nat) := [(84, 16299), (151, 12384), (2957, 13426), (2116, 14241), (8260, 8107), (69, 14506), (2189, 14194), (85, 14506), (342, 12449), (342, 13985), (342, 13473), (2181, 14202), (8261, 6314), (325, 14506), (2445, 13938), (341, 14506), (604, 12705), (604, 13729), (2437, 13946), (8517, 6314), (150, 14185), (3909, 12458), (142, 16241), (86, 16297), (1110, 15273), (342, 14505), (342, 16041), (342, 15529), (342, 14497), (1622, 14761), (604, 14753), (4228, 3963)]
private def lf_2 : List (Nat × Nat) := [(6284, 1907), (7052, 115), (6796, 371), (7308, 371), (6276, 1915), (4244, 1891), (4230, 3961), (6278, 1913), (12311, 224), (12310, 224), (12292, 4091), (12316, 224), (12308, 224), (196, 12320), (12566, 224), (12828, 224), (13334, 224), (14340, 2043), (8324, 3963), (10380, 1907), (11148, 115), (10892, 371), (11404, 371), (10372, 1915), (8340, 1891), (8326, 3961), (10374, 1913), (8215, 4320), (8214, 4320), (8196, 8187), (8220, 4320), (8212, 4320)]
private def lf_3 : List (Nat × Nat) := [(8470, 4320), (8732, 4320), (9238, 4320), (10244, 6139)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 24 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 24
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 4 1 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 5 (extend g_0 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 18 (extend g_0 2 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 21 (extend g_0 2 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2829) (b := 12530) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact good_sound (a := 2060) (b := 14323) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_2
  · exact good_sound (a := 2828) (b := 12531) sub' (by decide)
  · exact good_sound (a := 2572) (b := 12787) sub' (by decide)
  · exact good_sound (a := 3084) (b := 12787) sub' (by decide)
  · exact good_sound (a := 2052) (b := 14331) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_3
  · exact sound deg 3 21 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30307

theorem PEqualNP.Outside.L_lib_30307 : let N : List (List ℕ) := [[1, 8], [3, 4], [5, 6], [4, 11], [2, 6], [6, 12], [0, 7], [0, 1], [1, 9], [3, 10], [1, 3], [2, 4], [7, 13], [6, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30307.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
