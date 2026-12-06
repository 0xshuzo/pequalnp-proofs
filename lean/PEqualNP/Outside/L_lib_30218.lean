import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30218

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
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
  a.testBit 2 && b.testBit 11 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [15, 1, 0, 0, 2, 16, 5, 17, 18, 19, 20, 0, 21, 7]), (8, [22, 0, 0, 22, 22, 22, 22, 22, 0, 23, 24, 22, 22, 22]), (5, [0, 25, 3, 26, 4, 0, 0, 27, 28, 29, 30, 26, 26, 31]), (8, [32, 0, 0, 33, 32, 33, 32, 32, 0, 34, 35, 32, 33, 32]), (12, [36, 37, 38, 38, 0, 0, 39, 40, 41, 42, 43, 44, 0, 45]), (5, [0, 46, 6, 47, 47, 0, 0, 48, 49, 50, 51, 47, 47, 52]), (8, [32, 0, 0, 53, 32, 53, 32, 32, 0, 54, 55, 32, 53, 32]), (6, [0, 56, 8, 57, 58, 57, 0, 59, 60, 61, 62, 58, 57, 0]), (8, [63, 0, 0, 63, 63, 63, 63, 63, 0, 64, 65, 63, 63, 9]), (4, [66, 67, 10, 68, 0, 0, 0, 66, 66, 69, 70, 71, 68, 66]), (5, [0, 72, 32, 32, 73, 0, 0, 74, 75, 76, 77, 73, 32, 11]), (13, [0, 0, 78, 12, 79, 80, 79, 81, 82, 83, 84, 79, 85, 0]), (10, [86, 86, 0, 0, 86, 13, 86, 86, 86, 86, 0, 86, 14, 87]), (12, [88, 89, 90, 90, 0, 0, 91, 92, 93, 94, 95, 96, 0, 97]), (3, [98, 99, 100, 0, 0, 101, 102, 103, 104, 105, 106, 107, 0, 108])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(133, 15994), (165, 15962), (132, 16251), (260, 16123), (516, 15867), (1028, 15355), (4261, 11866), (518, 14841), (1030, 15353), (518, 15865), (213, 7722), (213, 6184), (341, 7850), (213, 7978), (213, 7720), (213, 7208), (213, 15914), (4140, 10705), (8790, 6569), (9302, 7081), (8790, 7593), (4237, 2096), (4622, 2096), (4108, 2096), (4301, 2096), (4236, 2096), (4364, 2096), (4620, 2096), (5132, 2096), (52, 6152), (12429, 2096), (197, 7738)]
private def lf_1 : List (Nat × Nat) := [(197, 6200), (325, 7866), (197, 7994), (197, 7736), (197, 7224), (197, 15930), (8774, 6585), (9286, 7097), (8774, 7609), (8325, 7802), (8325, 6264), (4269, 2128), (8453, 7930), (8325, 8058), (8325, 7800), (8325, 7288), (8710, 6649), (9222, 7161), (8710, 7673), (4204, 10641), (8325, 7706), (8325, 6168), (8325, 7704), (8325, 7192), (4204, 2064), (4654, 10705), (8325, 6200), (4268, 10577), (8325, 7994), (4652, 10705), (5164, 10705), (8196, 8187)]
private def lf_2 : List (Nat × Nat) := [(4269, 10320), (8228, 8155), (8324, 8059), (4269, 10576), (8708, 7675), (9220, 7163), (12324, 4059), (12332, 4051), (4269, 11858), (4237, 11890), (4622, 10737), (4108, 12275), (4172, 12211), (4236, 12147), (4364, 12019), (4620, 11763), (5132, 10737), (8325, 6152), (12300, 4083), (141, 15986), (526, 10737), (12, 16371), (8236, 8147), (76, 16307), (140, 16243), (268, 16115), (524, 15859), (1036, 10737), (8325, 2056), (8204, 8179)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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
private theorem cert_0 : check 2 1 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 5 (extend g_0 2 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 13

private def g_s2 : Graph := extend g_s1 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s2 8 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9222) (b := 7161) sub' (by decide)
  · exact good_sound (a := 8710) (b := 7673) sub' (by decide)
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_3

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8325) (b := 7802) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 8325) (b := 6264) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2128) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6264) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8453) (b := 7930) sub' (by decide)
  · exact good_sound (a := 8325) (b := 8058) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7800) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7288) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2128) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6264) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15994) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 165) (b := 15962) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_2
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact good_sound (a := 1028) (b := 15355) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4261) (b := 11866) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30218

theorem PEqualNP.Outside.L_lib_30218 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30218.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
