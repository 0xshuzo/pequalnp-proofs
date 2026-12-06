import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30278

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 4], [4, 11], [7, 8], [5, 6], [6, 12], [3, 7], [0, 8], [0, 14], [1, 10], [1, 4], [4, 5], [6, 13], [6, 7], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 3 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [0, 10, 11, 1, 2, 11, 3, 0, 0, 8, 9, 11, 11, 11, 12]), (6, [13, 14, 15, 0, 15, 16, 0, 0, 17, 18, 19, 20, 21, 22, 23]), (10, [24, 0, 25, 24, 0, 25, 26, 25, 24, 24, 0, 25, 25, 25, 24]), (10, [24, 0, 25, 24, 0, 25, 4, 25, 24, 24, 0, 25, 25, 25, 24]), (13, [27, 28, 29, 5, 29, 29, 0, 0, 30, 31, 32, 33, 29, 0, 34]), (1, [35, 0, 0, 35, 0, 36, 37, 6, 35, 35, 35, 38, 39, 40, 35]), (4, [41, 42, 43, 44, 0, 0, 0, 7, 45, 46, 47, 48, 49, 50, 51]), (6, [52, 53, 54, 0, 54, 55, 0, 0, 56, 57, 58, 59, 60, 61, 62]), (0, [0, 0, 63, 64, 65, 63, 66, 63, 64, 0, 67, 63, 63, 63, 64]), (9, [68, 0, 69, 68, 70, 69, 71, 69, 68, 0, 0, 69, 69, 69, 68])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(14502, 18265), (14500, 18267), (30886, 1881), (119, 136), (118, 136), (84, 136), (116, 136), (375, 136), (630, 136), (1140, 136), (2164, 136), (4212, 136), (8308, 136), (16502, 136), (244, 18185), (16037, 16730), (12468, 18249), (12343, 200), (12342, 18377), (12340, 18377), (12599, 200), (12854, 200), (13364, 200), (14388, 18377), (28726, 1993), (244, 18187), (212, 30507), (14005, 16714), (212, 32555), (244, 30475), (244, 26379), (23, 200)]
private def lf_1 : List (Nat × Nat) := [(22, 18377), (20, 18379), (2276, 18203), (279, 200), (534, 200), (1044, 17355), (2068, 18379), (2276, 30491), (2276, 26395), (16406, 1993), (1653, 16778), (2150, 18329), (84, 18315), (116, 18315), (18790, 1689), (1652, 16779), (1140, 17291), (2164, 18315), (4212, 18315), (8308, 18315), (18534, 1945), (14501, 16730), (758, 16649), (15014, 16729), (12982, 16713), (15014, 17753), (1268, 17161), (15013, 16730), (15526, 17241), (13492, 17225)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 3 (extend g_0 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_0 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 9 (extend g_0 7 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 14502) (b := 18265) sub' (by decide)
  · exact good_sound (a := 14500) (b := 18267) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 14500) (b := 18267) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 8 _ sub' cert_3
  · exact sound deg 2 9 _ sub' cert_4
  · exact good_sound (a := 14500) (b := 18267) sub' (by decide)
  · exact good_sound (a := 14500) (b := 18267) sub' (by decide)
  · exact good_sound (a := 14500) (b := 18267) sub' (by decide)
  · exact good_sound (a := 30886) (b := 1881) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30278

theorem PEqualNP.Outside.L_lib_30278 : let N : List (List ℕ) := [[1, 9], [2, 4], [4, 11], [7, 8], [5, 6], [6, 12], [3, 7], [0, 8], [0, 14], [1, 10], [1, 4], [4, 5], [6, 13], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30278.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
