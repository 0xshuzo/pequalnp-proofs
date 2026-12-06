import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29838

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 5], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [3, 4], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 11 ∧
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
  a.testBit 8 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [17, 1, 17, 14, 0, 0, 0, 17, 18, 15, 17, 17, 16]), (12, [0, 0, 19, 20, 19, 21, 22, 2, 19, 23, 19, 22, 0]), (10, [24, 3, 24, 0, 0, 25, 24, 24, 26, 13, 0, 24, 24]), (0, [0, 27, 4, 28, 29, 30, 31, 0, 0, 32, 12, 31, 31]), (8, [33, 0, 0, 34, 35, 36, 37, 38, 0, 39, 40, 5, 41]), (6, [0, 6, 42, 43, 44, 45, 0, 9, 42, 46, 42, 47, 0]), (9, [48, 49, 0, 0, 50, 7, 51, 52, 49, 0, 53, 8, 54]), (3, [55, 56, 57, 0, 0, 0, 58, 59, 56, 56, 57, 57, 60]), (5, [61, 62, 63, 62, 64, 0, 0, 65, 62, 62, 66, 0, 67]), (9, [48, 49, 0, 0, 50, 10, 68, 52, 49, 0, 53, 11, 54]), (3, [55, 56, 69, 0, 0, 0, 70, 59, 56, 56, 69, 69, 60]), (5, [61, 62, 63, 62, 64, 0, 0, 65, 62, 62, 66, 0, 67]), (2, [71, 72, 0, 0, 73, 74, 75, 76, 77, 78, 0, 71, 79]), (1, [80, 0, 0, 81, 82, 83, 84, 85, 86, 0, 87, 85, 88]), (9, [89, 49, 0, 0, 90, 91, 92, 89, 49, 0, 93, 89, 54]), (1, [94, 0, 0, 95, 96, 97, 84, 94, 86, 0, 98, 94, 88]), (6, [0, 99, 42, 100, 42, 101, 0, 102, 99, 103, 42, 104, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4970, 3221), (1300, 6891), (5460, 2731), (1302, 6248), (286, 6240), (286, 6208), (1302, 6760), (794, 7365), (794, 7397), (1284, 6907), (5588, 2603), (1286, 6265), (1286, 6257), (1286, 6241), (1286, 6209), (1286, 6777), (257, 7934), (4600, 3591), (4592, 3591), (4576, 3615), (4544, 3647), (384, 7807), (5112, 3079), (5584, 2093), (4480, 3711), (1364, 2731), (1286, 2168), (1286, 2160), (1286, 2144), (1286, 2680), (1286, 2112), (771, 7420)]
private def lf_1 : List (Nat × Nat) := [(770, 7421), (786, 7405), (834, 3261), (898, 7293), (1794, 6397), (4866, 3325), (779, 7412), (778, 7413), (866, 3213), (842, 3253), (906, 7285), (4874, 3317), (811, 7380), (810, 7381), (300, 6851), (316, 6851), (938, 7253), (1340, 6851), (4906, 3285), (962, 3133), (994, 3085), (970, 3125), (794, 6341), (262, 7289), (278, 7273), (794, 6373), (4422, 3129), (390, 7289), (260, 7931), (774, 7289), (4358, 3193), (259, 7932)]
private def lf_2 : List (Nat × Nat) := [(282, 7877), (274, 7917), (4450, 3717), (4418, 3773), (1796, 6339), (258, 7933), (1298, 6381), (4354, 3837), (284, 6851), (4946, 3245), (4962, 3229), (4930, 3261), (5970, 2221), (796, 6339), (4458, 3733), (4434, 3245), (4450, 3741), (5458, 2221), (874, 7317), (5398, 2152), (4382, 2144), (5397, 2794), (5398, 2664), (4382, 2112)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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

private def g_s1 : Graph := extend g_0 4 1

private def g_s2 : Graph := extend g_s1 12 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 13 (extend g_s2 10 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 794) (b := 7365) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 794) (b := 7365) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 794) (b := 7397) sub' (by decide)
  · exact good_sound (a := 794) (b := 7365) sub' (by decide)
  · exact good_sound (a := 794) (b := 7365) sub' (by decide)
  · exact good_sound (a := 1284) (b := 6907) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 794) (b := 7365) sub' (by decide)
  · exact good_sound (a := 794) (b := 7365) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5460) (b := 2731) sub' (by decide)
  · exact good_sound (a := 1302) (b := 6248) sub' (by decide)
  · exact good_sound (a := 5460) (b := 2731) sub' (by decide)
  · exact good_sound (a := 286) (b := 6240) sub' (by decide)
  · exact good_sound (a := 286) (b := 6208) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 5460) (b := 2731) sub' (by decide)
  · exact good_sound (a := 1302) (b := 6760) sub' (by decide)
  · exact good_sound (a := 5460) (b := 2731) sub' (by decide)
  · exact good_sound (a := 286) (b := 6208) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 14 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 15 (extend g_0 4 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_0 4 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4970) (b := 3221) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4970) (b := 3221) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4970) (b := 3221) sub' (by decide)
  · exact good_sound (a := 1300) (b := 6891) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_3
  · exact good_sound (a := 4970) (b := 3221) sub' (by decide)
  · exact good_sound (a := 4970) (b := 3221) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29838

theorem PEqualNP.Outside.L_lib_29838 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 5], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [3, 4], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29838.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
