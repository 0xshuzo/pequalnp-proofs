import Mathlib

namespace PEqualNP.Outside.L_lib_30174

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [12, 13], [5, 6], [0, 6], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(1, [84, 0, 0, 84, 57, 84, 85, 86, 84, 87, 0, 84, 88, 84, 89, 57]), (10, [65, 66, 0, 0, 66, 2, 66, 78, 79, 80, 0, 66, 81, 82, 83, 66]), (14, [67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 70, 76, 70, 0, 77]), (1, [55, 0, 0, 56, 57, 58, 57, 59, 60, 61, 0, 57, 62, 63, 64, 57]), (5, [0, 43, 5, 46, 47, 0, 0, 48, 49, 50, 51, 46, 52, 46, 53, 54]), (9, [17, 0, 0, 44, 17, 44, 17, 17, 17, 0, 45, 17, 20, 21, 22, 23]), (5, [0, 16, 8, 24, 7, 0, 0, 36, 37, 38, 39, 24, 40, 24, 41, 42]), (14, [25, 26, 27, 28, 0, 0, 29, 30, 31, 32, 33, 28, 34, 28, 0, 35]), (9, [17, 0, 0, 18, 17, 18, 17, 17, 17, 0, 19, 17, 20, 21, 22, 23]), (9, [10, 0, 0, 10, 10, 10, 11, 10, 10, 0, 12, 10, 10, 13, 14, 15])]]

def leaves : List (List (Nat × Nat)) := [
  [(6, 7097), (6, 7161), (6, 8121), (6, 15289), (6, 23481), (6, 39865), (213, 11306), (4140, 3025), (32854, 11049), (32854, 12073), (8236, 7121), (4140, 11217), (4140, 19409), (4140, 35793), (213, 10280), (52, 27787), (52, 27658), (28684, 2096), (52, 26632), (52, 27851), (52, 27786), (52, 27914), (52, 28170), (52, 27656), (52, 22536), (52, 60555), (341, 11434), (213, 11562), (213, 11818), (213, 11304), (213, 6184), (213, 26664)],
  [(213, 44074), (197, 11306), (32838, 11049), (32838, 12073), (197, 10280), (197, 6200), (325, 11434), (197, 11562), (197, 11818), (197, 11304), (197, 6184), (197, 26664), (197, 44074), (1028, 6459), (1028, 43098), (4269, 34898), (1028, 39034), (4397, 35026), (4269, 35154), (4269, 35410), (8365, 38994), (4269, 43090), (4269, 51282), (36908, 3411), (4269, 35922), (28813, 35954), (32901, 27658), (28684, 35954), (32901, 26632), (28748, 35890), (33029, 27786), (32901, 27914)],
  [(32901, 28170), (32901, 27656), (32901, 30728), (61452, 3379), (4397, 36050), (4269, 36178), (4269, 36434), (8365, 40018), (4269, 44114), (4269, 52306), (33796, 10539), (33796, 10603), (33796, 10411), (33796, 11051), (33796, 6443), (33796, 26923)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 9 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 6 (extend g_0 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 4 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 3 (extend g_0 2 10) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 15

private def g_s2 : Graph := extend g_s1 6 2

private def g_s3 : Graph := extend g_s2 9 15

private def g_s4 : Graph := extend g_s3 4 2

private def g_s5 : Graph := extend g_s4 5 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 1 (extend g_s5 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 0 (extend g_s5 15 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32772) (b := 11435) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_4
  · exact good_sound (a := 32788) (b := 11563) sub' (by decide)
  · exact good_sound (a := 32804) (b := 11611) sub' (by decide)
  · exact good_sound (a := 32836) (b := 11563) sub' (by decide)
  · exact good_sound (a := 32900) (b := 11563) sub' (by decide)
  · exact good_sound (a := 33028) (b := 11435) sub' (by decide)
  · exact good_sound (a := 33284) (b := 11563) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_5
  · exact good_sound (a := 4269) (b := 34896) sub' (by decide)
  · exact good_sound (a := 36884) (b := 11563) sub' (by decide)
  · exact good_sound (a := 40980) (b := 7467) sub' (by decide)
  · exact good_sound (a := 49172) (b := 11563) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 32901) (b := 11306) sub' (by decide)
  · exact good_sound (a := 4140) (b := 35793) sub' (by decide)
  · exact good_sound (a := 32901) (b := 10280) sub' (by decide)
  · exact good_sound (a := 32901) (b := 6200) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 33029) (b := 11434) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11562) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11818) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11304) sub' (by decide)
  · exact good_sound (a := 32901) (b := 10280) sub' (by decide)
  · exact good_sound (a := 32901) (b := 6184) sub' (by decide)
  · exact good_sound (a := 32901) (b := 10280) sub' (by decide)
  · exact good_sound (a := 32901) (b := 26664) sub' (by decide)
  · exact node_5 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4204) (b := 35601) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11290) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 32901) (b := 10264) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33029) (b := 11418) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11546) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11802) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11288) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2064) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6160) sub' (by decide)
  · exact good_sound (a := 4269) (b := 10256) sub' (by decide)
  · exact good_sound (a := 4269) (b := 18448) sub' (by decide)
  · exact good_sound (a := 4204) (b := 35601) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32774) (b := 7001) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32774) (b := 7001) sub' (by decide)
  · exact good_sound (a := 32774) (b := 7001) sub' (by decide)
  · exact good_sound (a := 32774) (b := 11049) sub' (by decide)
  · exact good_sound (a := 32774) (b := 7001) sub' (by decide)
  · exact good_sound (a := 32774) (b := 7129) sub' (by decide)
  · exact good_sound (a := 32774) (b := 7001) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32774) (b := 8025) sub' (by decide)
  · exact good_sound (a := 32774) (b := 7001) sub' (by decide)
  · exact good_sound (a := 32774) (b := 7001) sub' (by decide)
  · exact good_sound (a := 32774) (b := 15193) sub' (by decide)
  · exact good_sound (a := 32774) (b := 23385) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 32901) (b := 11354) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 32901) (b := 10328) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2128) sub' (by decide)
  · exact good_sound (a := 32901) (b := 6264) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33029) (b := 11482) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11610) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11866) sub' (by decide)
  · exact good_sound (a := 32901) (b := 11352) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2128) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 4269) (b := 10320) sub' (by decide)
  · exact good_sound (a := 4269) (b := 18512) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 40058) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 6 _ sub' cert_1
  · exact good_sound (a := 165) (b := 44122) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_2
  · exact good_sound (a := 132) (b := 44122) sub' (by decide)
  · exact good_sound (a := 260) (b := 44122) sub' (by decide)
  · exact good_sound (a := 516) (b := 44122) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 4261) (b := 44122) sub' (by decide)
  · exact good_sound (a := 8357) (b := 40026) sub' (by decide)
  · exact good_sound (a := 16549) (b := 44122) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30174

theorem PEqualNP.Outside.L_lib_30174 :
  let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [12, 13], [5, 6], [0, 6], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30174.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
