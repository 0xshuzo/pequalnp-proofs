import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30228

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 13 ∧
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
  a.testBit 8 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [24, 1, 25, 2, 0, 0, 0, 26, 25, 27, 13, 25, 22, 23]), (6, [0, 0, 28, 29, 28, 30, 0, 31, 28, 32, 33, 28, 34, 30]), (6, [0, 0, 28, 3, 28, 35, 0, 31, 28, 32, 10, 28, 36, 35]), (10, [37, 37, 0, 0, 4, 37, 37, 37, 38, 39, 0, 9, 40, 37]), (7, [41, 0, 42, 43, 5, 41, 41, 0, 0, 6, 44, 45, 46, 41]), (12, [47, 48, 49, 49, 0, 50, 51, 52, 49, 53, 54, 55, 0, 0]), (9, [56, 0, 0, 57, 7, 56, 56, 56, 58, 0, 59, 8, 60, 56]), (11, [61, 62, 63, 0, 0, 64, 65, 66, 63, 67, 68, 0, 69, 70]), (2, [71, 72, 0, 0, 73, 74, 75, 76, 77, 78, 79, 0, 80, 81]), (11, [82, 82, 83, 0, 0, 82, 82, 82, 83, 84, 82, 0, 85, 82]), (1, [86, 0, 0, 87, 11, 86, 86, 86, 88, 89, 0, 12, 90, 86]), (11, [91, 92, 83, 0, 0, 93, 94, 66, 83, 67, 95, 0, 96, 97]), (2, [98, 99, 0, 0, 100, 101, 102, 103, 104, 105, 106, 0, 107, 108]), (6, [0, 0, 28, 109, 28, 110, 0, 31, 28, 32, 14, 28, 111, 110]), (1, [112, 0, 0, 113, 15, 112, 112, 112, 88, 114, 0, 18, 115, 112]), (12, [116, 16, 117, 117, 0, 118, 119, 120, 117, 121, 122, 123, 0, 0]), (7, [124, 0, 125, 126, 48, 124, 124, 0, 0, 17, 44, 127, 128, 124]), (9, [129, 0, 0, 130, 131, 129, 129, 129, 58, 0, 59, 132, 133, 129]), (11, [134, 134, 83, 0, 0, 134, 134, 134, 83, 135, 19, 0, 136, 134]), (2, [98, 99, 0, 0, 137, 101, 138, 103, 104, 105, 106, 0, 20, 21]), (3, [139, 140, 141, 0, 0, 142, 143, 144, 141, 145, 146, 140, 0, 140]), (12, [147, 148, 149, 149, 0, 150, 151, 152, 149, 153, 154, 148, 0, 0]), (3, [155, 156, 157, 0, 0, 158, 159, 160, 157, 161, 162, 163, 0, 164]), (12, [165, 166, 167, 167, 0, 168, 169, 170, 167, 171, 172, 173, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2453, 13418), (2324, 13547), (2452, 13419), (2836, 13547), (2388, 13483), (2326, 12392), (286, 8288), (2516, 13355), (2900, 13483), (2326, 13416), (286, 12384), (284, 8288), (284, 12384), (284, 9443), (1794, 12408), (284, 9955), (284, 13539), (284, 8417), (1874, 14509), (2390, 12457), (2390, 13481), (1874, 14505), (284, 12513), (4493, 9330), (4366, 8433), (4364, 9459), (4525, 9298), (4428, 9395), (4492, 9331), (4876, 9459), (5388, 8433), (6412, 9459)]
private def lf_1 : List (Nat × Nat) := [(284, 8929), (2390, 12969), (768, 15615), (2390, 13993), (284, 13025), (2311, 12408), (2310, 13049), (2308, 14075), (2343, 12376), (2374, 12985), (2436, 13435), (2820, 13563), (3332, 13049), (792, 15591), (792, 11495), (263, 12408), (262, 15097), (342, 15017), (295, 12376), (326, 15033), (388, 13435), (260, 16123), (772, 13563), (1284, 15097), (2840, 13543), (2840, 9447), (284, 11491), (2308, 13563), (284, 12003), (284, 15587), (284, 8419), (3412, 12459)]
private def lf_2 : List (Nat × Nat) := [(770, 15484), (284, 8931), (284, 12515), (2311, 13432), (2310, 13432), (2343, 13400), (2374, 12312), (3332, 12539), (794, 15460), (794, 11364), (263, 13432), (262, 13432), (1364, 14507), (295, 13400), (326, 12312), (388, 15483), (260, 15611), (772, 15611), (1284, 14587), (2842, 13412), (2842, 9316), (3348, 12392), (1308, 8288), (1308, 12384), (1308, 8419), (3348, 12523), (1308, 8931), (1308, 12515), (4493, 8306), (4364, 8435), (4525, 8274), (5452, 8371)]
private def lf_3 : List (Nat × Nat) := [(4492, 8307), (4876, 8435), (5388, 8435), (6412, 8435), (1308, 8417), (850, 14509), (3348, 12521), (4366, 10481), (1308, 12513), (1308, 8929), (3348, 13033), (4366, 8945), (4366, 10993), (1308, 13025), (1308, 10467), (1308, 10979), (1308, 14563), (1300, 14571), (326, 13336), (397, 10354), (5396, 10475), (268, 10483), (429, 10322), (1356, 10419), (396, 10355), (780, 10483), (1292, 10483), (4493, 10354), (6922, 9332), (4364, 10483), (4525, 10322), (5452, 10419)]
private def lf_4 : List (Nat × Nat) := [(4492, 10355), (4876, 10483), (5388, 10483), (271, 12304), (270, 12304), (268, 12304), (303, 12304), (334, 12304), (396, 12304), (780, 12304), (1292, 12304), (2316, 12304), (6420, 9451), (4367, 8208), (4366, 8208), (4364, 8208), (4399, 8208), (4430, 8208), (4492, 8208), (4876, 8208), (5388, 8208), (6412, 8208)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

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
private theorem cert_0 : check 2 1 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 13 (extend g_0 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 22 (extend g_0 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 23 (extend g_0 4 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2453) (b := 13418) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2324) (b := 13547) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2452) (b := 13419) sub' (by decide)
  · exact good_sound (a := 2324) (b := 13547) sub' (by decide)
  · exact good_sound (a := 2836) (b := 13547) sub' (by decide)
  · exact sound deg 6 13 _ sub' cert_2
  · exact good_sound (a := 2324) (b := 13547) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_3
  · exact sound deg 2 23 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30228

theorem PEqualNP.Outside.L_lib_30228 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [4, 5]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30228.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
