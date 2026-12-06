import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30231

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 11 ∧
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
  a.testBit 5 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 17, 4, 18, 6, 0, 0, 19, 20, 7, 16, 0, 21]), (1, [2, 0, 0, 0, 22, 3, 23, 24, 25, 26, 27, 23, 23]), (12, [0, 0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 32, 0]), (3, [37, 38, 37, 0, 0, 0, 38, 39, 40, 37, 41, 38, 38]), (1, [42, 0, 0, 0, 43, 5, 42, 42, 42, 44, 45, 42, 42]), (3, [46, 46, 37, 0, 0, 0, 46, 46, 46, 37, 47, 46, 46]), (3, [48, 48, 48, 0, 0, 0, 48, 48, 48, 48, 49, 48, 48]), (2, [50, 51, 0, 0, 52, 8, 51, 50, 50, 0, 53, 50, 51]), (3, [54, 54, 54, 0, 0, 0, 54, 54, 54, 9, 55, 54, 54]), (1, [56, 0, 0, 0, 57, 37, 37, 58, 59, 10, 60, 56, 37]), (8, [61, 0, 0, 62, 63, 11, 64, 61, 0, 62, 65, 61, 64]), (9, [66, 67, 66, 0, 0, 68, 12, 66, 66, 0, 15, 66, 69]), (10, [70, 13, 70, 71, 70, 0, 0, 70, 70, 70, 0, 70, 14]), (12, [0, 0, 72, 73, 74, 75, 75, 76, 77, 78, 79, 80, 0]), (6, [0, 81, 82, 83, 84, 85, 0, 86, 87, 88, 89, 90, 0]), (4, [91, 92, 91, 93, 0, 0, 92, 91, 91, 91, 0, 91, 92]), (4, [94, 94, 94, 94, 0, 0, 94, 94, 94, 94, 0, 94, 94])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(42, 8149), (40, 8151), (170, 8021), (298, 7893), (4138, 4053), (173, 7250), (173, 6210), (301, 6338), (173, 6466), (173, 7762), (173, 7234), (163, 7772), (163, 7256), (163, 7248), (4192, 2435), (163, 6208), (291, 7900), (163, 8028), (163, 7768), (163, 7232), (4194, 2957), (693, 6218), (821, 6346), (693, 6474), (693, 7242), (44, 6595), (44, 7635), (44, 8147), (44, 7619), (564, 6603), (564, 7627), (48, 7119)]
private def lf_1 : List (Nat × Nat) := [(48, 8143), (4202, 2437), (552, 6599), (552, 7639), (552, 7623), (560, 6607), (560, 7631), (552, 6595), (4210, 2957), (4322, 2829), (4450, 2701), (5218, 2957), (4198, 2433), (4198, 2953), (552, 7633), (552, 6593), (552, 7617), (4202, 2949), (546, 7645), (544, 7647), (4642, 3549), (4202, 3989), (4706, 3485), (4196, 3995), (4200, 3991), (4208, 2959), (4192, 3999), (4324, 3867), (4448, 3743), (4704, 3487), (5216, 2959), (552, 6208)]
private def lf_2 : List (Nat × Nat) := [(106, 8085), (100, 8091), (104, 8087), (112, 2959), (96, 8095), (228, 7963), (352, 7839), (608, 7583), (1120, 2959), (552, 2112), (4202, 2965), (1568, 6623), (5730, 2461), (1056, 7135)]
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 1 (extend g_0 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_0 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_0 5 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 5 9

private def g_s2 : Graph := extend g_s1 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s2 3 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_3
  · exact good_sound (a := 560) (b := 7631) sub' (by decide)
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)
  · exact good_sound (a := 560) (b := 6607) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4202) (b := 2437) sub' (by decide)
  · exact good_sound (a := 552) (b := 6599) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 552) (b := 7639) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 552) (b := 6599) sub' (by decide)
  · exact good_sound (a := 4202) (b := 2437) sub' (by decide)
  · exact good_sound (a := 4202) (b := 2437) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 552) (b := 7623) sub' (by decide)
  · exact good_sound (a := 4202) (b := 2437) sub' (by decide)
  · exact good_sound (a := 552) (b := 6599) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_0 5 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 42) (b := 8149) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 40) (b := 8151) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 170) (b := 8021) sub' (by decide)
  · exact good_sound (a := 298) (b := 7893) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 2 16 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 4138) (b := 4053) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30231

theorem PEqualNP.Outside.L_lib_30231 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30231.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
