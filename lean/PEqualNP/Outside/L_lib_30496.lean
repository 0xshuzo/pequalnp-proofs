import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30496

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [14, 15], [5, 6], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5, 15], [4, 5], [6, 7], [7, 8, 18], [7, 8], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 18 ∧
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
  a.testBit 14 && b.testBit 18 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [10, 0, 0, 11, 1, 12, 2, 10, 3, 10, 8, 10, 0, 13, 14, 15, 16, 17, 10, 10]), (2, [18, 19, 0, 0, 0, 20, 21, 18, 19, 18, 19, 22, 18, 19, 23, 24, 25, 26, 19, 18]), (4, [27, 28, 29, 30, 0, 0, 0, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]), (4, [27, 44, 29, 45, 0, 0, 0, 31, 4, 33, 46, 35, 36, 47, 38, 48, 40, 41, 49, 43]), (18, [50, 51, 52, 53, 54, 55, 56, 0, 0, 57, 58, 59, 60, 61, 5, 62, 63, 64, 0, 65]), (19, [0, 66, 67, 68, 69, 69, 69, 69, 6, 69, 0, 70, 71, 72, 69, 73, 74, 69, 75, 0]), (7, [76, 77, 78, 79, 80, 80, 80, 0, 0, 0, 81, 82, 83, 84, 80, 85, 86, 80, 87, 7]), (9, [88, 89, 90, 91, 92, 92, 92, 92, 93, 0, 0, 94, 95, 96, 92, 97, 98, 92, 93, 0]), (8, [99, 100, 101, 102, 103, 103, 103, 9, 0, 0, 0, 104, 105, 106, 103, 107, 108, 103, 109, 110]), (16, [111, 112, 113, 114, 115, 115, 0, 0, 116, 117, 118, 119, 120, 121, 115, 122, 0, 123, 116, 124])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(148854, 793217), (148822, 891561), (148822, 858785), (148822, 899753), (610977, 435550), (148822, 891553), (148854, 858753), (744097, 304478), (157050, 793221), (676593, 271622), (157018, 858789), (610993, 402758), (676593, 273670), (608933, 435546), (157018, 891557), (157050, 858757), (610993, 402694), (18453, 1026026), (16406, 925633), (16404, 1032171), (16408, 925633), (543381, 501098), (17686, 924353), (543253, 501226), (17430, 924609), (18452, 1030123), (20500, 1028075), (24596, 925633), (16400, 1032175), (49168, 925633), (608917, 435562), (674453, 370026)]
private def lf_1 : List (Nat × Nat) := [(676577, 304414), (542741, 501738), (16406, 794497), (16408, 794497), (17430, 793473), (24596, 794497), (49168, 794497), (157034, 793237), (92074, 399445), (22289, 499822), (22289, 491628), (22289, 491624), (87969, 393296), (22289, 458848), (87985, 393280), (91562, 924245), (545553, 500846), (22289, 501870), (20245, 503914), (22289, 499820), (22289, 491616), (22289, 458816), (87985, 393216), (92074, 923733), (672502, 269569), (672500, 269569), (672504, 269569), (672496, 269569), (674548, 267521), (150869, 897706), (680692, 269569), (705264, 269569)]
private def lf_2 : List (Nat × Nat) := [(738032, 269569), (152945, 787072), (149749, 787200), (147702, 794369), (147700, 794369), (147704, 794369), (147696, 794369), (150773, 787200), (149748, 792321), (151796, 787200), (155892, 794369), (180464, 794369), (213232, 794369), (672624, 262272), (673014, 269057), (148214, 269569), (148212, 269569), (148216, 269569), (148208, 269569), (674037, 262912), (150260, 267521), (674037, 267008), (156404, 269569), (180976, 269569), (213744, 269569), (149845, 894634), (147830, 794241), (147828, 794241), (147832, 794241), (147824, 794241), (149876, 792193), (151892, 896683)]
private def lf_3 : List (Nat × Nat) := [(156020, 794241), (180592, 794241), (213360, 794241), (153329, 262400), (674133, 370346), (84021, 262528), (81974, 794497), (81972, 794497), (81976, 794497), (81968, 794497), (674517, 369962), (87601, 262528), (87089, 262528), (84020, 792449), (86068, 262528), (90164, 794497), (114736, 794497), (222506, 793301), (608309, 262528)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 2 1 (extend g_0 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 3 (extend g_0 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 8 (extend g_0 12 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 148854) (b := 793217) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 148822) (b := 891561) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 148822) (b := 858785) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 148854) (b := 793217) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_2
  · exact good_sound (a := 148854) (b := 793217) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_3
  · exact good_sound (a := 148854) (b := 793217) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 148822) (b := 899753) sub' (by decide)
  · exact good_sound (a := 610977) (b := 435550) sub' (by decide)
  · exact good_sound (a := 148822) (b := 891553) sub' (by decide)
  · exact good_sound (a := 148854) (b := 858753) sub' (by decide)
  · exact good_sound (a := 744097) (b := 304478) sub' (by decide)
  · exact good_sound (a := 148854) (b := 793217) sub' (by decide)
  · exact good_sound (a := 148854) (b := 793217) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30496

theorem PEqualNP.Outside.L_lib_30496 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [14, 15], [5, 6], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5, 15], [4, 5], [6, 7], [7, 8, 18], [7, 8], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30496.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
