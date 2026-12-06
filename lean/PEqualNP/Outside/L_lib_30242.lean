import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30242

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[5, 10], [2, 8], [3, 12], [11, 12], [0, 10], [6, 10], [1, 7], [1, 10], [2, 9], [2, 3], [1, 2], [4, 12], [0, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 12 ∧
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
  a.testBit 10 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [1, 6, 0, 0, 15, 7, 8, 16, 10, 12, 17, 18, 0]), (4, [0, 19, 2, 20, 0, 21, 22, 23, 24, 25, 0, 26, 27]), (10, [28, 0, 0, 29, 30, 31, 32, 33, 34, 35, 0, 36, 3]), (11, [37, 38, 4, 38, 0, 39, 40, 41, 38, 38, 38, 0, 0]), (9, [42, 43, 0, 0, 44, 45, 46, 47, 43, 0, 43, 5, 44]), (3, [48, 49, 50, 0, 51, 52, 53, 54, 49, 49, 49, 0, 0]), (7, [55, 0, 56, 57, 55, 55, 55, 0, 58, 59, 0, 60, 55]), (0, [0, 61, 62, 63, 64, 0, 65, 66, 67, 68, 0, 69, 64]), (5, [70, 71, 72, 73, 70, 0, 0, 9, 74, 75, 0, 76, 70]), (7, [77, 0, 56, 78, 77, 77, 79, 0, 80, 81, 0, 82, 77]), (1, [83, 0, 0, 84, 83, 83, 83, 83, 0, 85, 11, 86, 83]), (7, [87, 0, 88, 89, 87, 87, 87, 0, 88, 88, 0, 90, 87]), (8, [91, 91, 0, 92, 91, 91, 91, 91, 0, 0, 13, 93, 91]), (7, [94, 0, 95, 96, 94, 94, 94, 0, 14, 95, 0, 97, 94]), (1, [98, 0, 0, 99, 100, 98, 98, 98, 0, 101, 88, 102, 98])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1044, 7147), (1156, 7035), (1028, 7163), (3092, 5099), (1029, 6938), (1031, 6168), (1029, 7162), (1029, 7130), (1029, 7066), (1031, 6936), (1031, 6680), (1031, 6160), (1031, 4112), (1025, 6172), (3096, 5095), (1040, 7151), (1056, 6172), (1216, 6172), (1152, 7039), (3864, 4327), (3608, 4583), (3088, 5103), (3851, 4116), (3850, 4116), (3882, 4116), (3914, 4116), (3978, 4116), (1795, 6172), (1794, 6172), (3084, 5107), (1826, 6172), (1858, 6172)]
private def lf_1 : List (Nat × Nat) := [(1922, 6172), (1803, 4116), (1802, 4116), (1036, 7155), (1052, 7139), (1834, 4116), (1866, 4116), (1930, 4116), (1030, 4337), (3866, 4325), (1030, 6393), (1030, 7161), (1030, 6905), (1030, 6385), (1060, 6939), (3866, 4101), (1062, 6169), (1062, 4113), (1060, 7131), (1060, 7067), (1062, 6937), (1062, 6681), (1062, 6161), (1094, 4145), (1220, 6971), (3866, 4133), (1094, 6201), (1094, 6969), (1094, 6713), (1094, 6193), (1094, 4273), (1094, 6329)]
private def lf_2 : List (Nat × Nat) := [(3102, 4321), (1094, 7097), (1094, 6841), (1094, 6321), (1284, 4339), (1284, 6395), (1284, 6907), (1284, 6387), (1026, 4337), (1026, 7165), (1026, 6393), (1026, 6385), (1540, 4595), (1540, 6651), (1540, 6643), (1282, 4337), (1282, 6909), (1282, 6393), (1282, 6385), (1540, 4339), (3098, 5093), (1042, 7149), (3610, 4581), (3090, 5101)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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
private theorem cert_0 : check 6 1 (extend g_0 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 6 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 8 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 10 (extend g_0 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 12 (extend g_0 2 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact sound deg 2 6 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1044) (b := 7147) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact sound deg 3 8 _ sub' cert_3
  · exact good_sound (a := 1156) (b := 7035) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_4
  · exact sound deg 4 12 _ sub' cert_5
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact good_sound (a := 3092) (b := 5099) sub' (by decide)
  · exact absurd (by decide) hn

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30242

theorem PEqualNP.Outside.L_lib_30242 : let N : List (List ℕ) := [[5, 10], [2, 8], [3, 12], [11, 12], [0, 10], [6, 10], [1, 7], [1, 10], [2, 9], [2, 3], [1, 2], [4, 12], [0, 4]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30242.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
