import Mathlib

namespace PEqualNP.Outside.L_lib_29172

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [0, 2], [7, 8], [10, 11], [5, 12], [1, 6], [1, 13], [0, 8, 9], [0, 3, 9], [0, 3], [4, 5, 11], [4, 5], [5, 6], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(6, [55, 0, 56, 55, 55, 55, 0, 57, 58, 59, 55, 60, 61, 0]), (6, [48, 0, 49, 48, 48, 48, 0, 50, 51, 52, 48, 53, 54, 0]), (13, [33, 0, 0, 3, 33, 33, 33, 42, 43, 44, 45, 46, 47, 0]), (9, [0, 34, 34, 0, 35, 36, 37, 34, 34, 0, 38, 39, 40, 41]), (5, [25, 0, 26, 25, 25, 0, 0, 27, 28, 29, 25, 30, 31, 32]), (11, [7, 6, 18, 7, 0, 0, 19, 20, 21, 22, 7, 0, 23, 24]), (5, [8, 0, 9, 10, 8, 0, 0, 11, 12, 13, 14, 15, 16, 17])]]

def leaves : List (List (Nat × Nat)) := [
  [(3081, 4178), (49, 2446), (1197, 4178), (1065, 4178), (1193, 4178), (1321, 4178), (1577, 4178), (1073, 2318), (3113, 4178), (4145, 2318), (9389, 4178), (3213, 4178), (11469, 50), (3209, 4178), (3337, 4178), (3593, 4178), (15565, 50), (11405, 4178), (1081, 66), (1213, 66), (1209, 66), (1337, 66), (1593, 66), (3129, 66), (5177, 66), (9405, 66), (8305, 6542), (9337, 902), (9321, 918), (13401, 806), (5177, 966), (14425, 1830)],
  [(9337, 7046), (9337, 4998), (5177, 9094), (8433, 6414), (8561, 6798), (8817, 6414), (9329, 6414), (14417, 1326), (12369, 2350), (1145, 12290), (1277, 12290), (1273, 12290), (1401, 12290), (1657, 12290), (3193, 12290), (4177, 2478), (1145, 8194), (1277, 8194), (1273, 8194), (1401, 8194), (1657, 8194), (3193, 8194), (5241, 8194)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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
private theorem cert_0 : check 3 5 (extend g_0 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 1 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 12

private def g_s2 : Graph := extend g_s1 4 1

private def g_s3 : Graph := extend g_s2 5 12

private def g_s4 : Graph := extend g_s3 0 1

private def g_s5 : Graph := extend g_s4 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 2 (extend g_s5 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 1 (extend g_s5 12 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4113) (b := 2350) sub' (by decide)
  · exact good_sound (a := 9469) (b := 4098) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_2
  · exact good_sound (a := 8437) (b := 6154) sub' (by decide)
  · exact good_sound (a := 9453) (b := 4114) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4241) (b := 2350) sub' (by decide)
  · exact good_sound (a := 8437) (b := 6410) sub' (by decide)
  · exact good_sound (a := 8437) (b := 6666) sub' (by decide)
  · exact good_sound (a := 8437) (b := 7170) sub' (by decide)
  · exact good_sound (a := 9469) (b := 6146) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 1 _ sub' cert_3

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3081) (b := 4162) sub' (by decide)
  · exact good_sound (a := 4145) (b := 2318) sub' (by decide)
  · exact good_sound (a := 3213) (b := 4162) sub' (by decide)
  · exact good_sound (a := 3081) (b := 4162) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11469) (b := 4130) sub' (by decide)
  · exact good_sound (a := 3209) (b := 4162) sub' (by decide)
  · exact good_sound (a := 3337) (b := 4162) sub' (by decide)
  · exact good_sound (a := 3593) (b := 4162) sub' (by decide)
  · exact good_sound (a := 3081) (b := 4162) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 11405) (b := 4162) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 133) (b := 4130) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4129) (b := 2334) sub' (by decide)
  · exact good_sound (a := 8389) (b := 4130) sub' (by decide)
  · exact good_sound (a := 129) (b := 4162) sub' (by decide)
  · exact good_sound (a := 257) (b := 4162) sub' (by decide)
  · exact good_sound (a := 513) (b := 4162) sub' (by decide)
  · exact good_sound (a := 5153) (b := 2334) sub' (by decide)
  · exact good_sound (a := 6177) (b := 1310) sub' (by decide)
  · exact good_sound (a := 4129) (b := 2334) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4162) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1081) (b := 4162) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1213) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1081) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1081) (b := 4162) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1209) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1337) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1593) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1081) (b := 4162) sub' (by decide)
  · exact good_sound (a := 3129) (b := 4162) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 9405) (b := 4162) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1049) (b := 4130) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1181) (b := 4130) sub' (by decide)
  · exact good_sound (a := 1049) (b := 4130) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 9437) (b := 4130) sub' (by decide)
  · exact good_sound (a := 1177) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1305) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1561) (b := 4162) sub' (by decide)
  · exact good_sound (a := 1049) (b := 4130) sub' (by decide)
  · exact good_sound (a := 3097) (b := 4162) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9373) (b := 4162) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 0 (extend g_0 1 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12501) (b := 2090) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_0
  · exact good_sound (a := 13533) (b := 34) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact good_sound (a := 12629) (b := 2730) sub' (by decide)
  · exact good_sound (a := 12501) (b := 2346) sub' (by decide)
  · exact good_sound (a := 12501) (b := 2602) sub' (by decide)
  · exact good_sound (a := 14557) (b := 1058) sub' (by decide)
  · exact good_sound (a := 13533) (b := 2082) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 2 0 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29172

theorem PEqualNP.Outside.L_lib_29172 :
  let N : List (List ℕ) := [[3, 4], [0, 2], [7, 8], [10, 11], [5, 12], [1, 6], [1, 13], [0, 8, 9], [0, 3, 9], [0, 3], [4, 5, 11], [4, 5], [5, 6], [1, 2]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29172.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
