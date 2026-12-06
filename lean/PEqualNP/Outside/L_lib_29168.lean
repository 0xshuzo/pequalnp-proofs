import Mathlib

namespace PEqualNP.Outside.L_lib_29168

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 4], [4, 5], [10, 11], [6, 12], [0, 13], [1, 8, 9], [1, 2, 9], [1, 2], [5, 6, 11], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 10 ∧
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
  a.testBit 6 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(3, [41, 41, 41, 0, 0, 0, 41, 41, 42, 43, 1, 49, 50, 51]), (4, [44, 44, 44, 44, 0, 4, 44, 44, 45, 46, 0, 0, 47, 48]), (3, [19, 19, 19, 0, 0, 0, 19, 19, 20, 21, 3, 38, 39, 40]), (4, [22, 22, 22, 22, 0, 4, 22, 22, 34, 35, 0, 0, 36, 37]), (11, [23, 24, 25, 26, 27, 0, 0, 28, 29, 30, 31, 0, 32, 33]), (2, [14, 14, 0, 0, 0, 15, 14, 14, 15, 16, 15, 17, 15, 18]), (9, [7, 0, 0, 8, 9, 7, 10, 11, 7, 0, 7, 12, 7, 13])]]

def leaves : List (List (Nat × Nat)) := [
  [(10334, 5921), (10326, 5929), (3025, 5164), (961, 5172), (10334, 5793), (3009, 5172), (9153, 5172), (199, 5168), (10330, 5413), (10330, 5925), (2247, 5168), (8391, 5168), (207, 7200), (463, 7200), (719, 7200), (223, 7200), (8318, 3841), (501, 3082), (251, 3076), (247, 3080), (239, 3088), (383, 3712), (255, 3840), (255, 3584), (255, 3072), (255, 7168), (501, 11274), (479, 7200), (735, 7200), (12382, 3873), (8415, 7200), (10314, 1333)],
  [(12366, 3873), (8399, 7200), (207, 3104), (8522, 5813), (8778, 5429), (223, 3104), (479, 3104), (735, 3104), (4319, 3104), (8415, 3104), (10314, 5429), (4303, 3104), (8266, 5429)]]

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
private theorem cert_0 : check 2 6 (extend g_0 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_0 12 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 11

private def g_s2 : Graph := extend g_s1 2 11

private def g_s3 : Graph := extend g_s2 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 2 (extend g_s3 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 0 (extend g_s3 5 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 2 _ sub' cert_2
  · exact good_sound (a := 3009) (b := 1078) sub' (by decide)
  · exact good_sound (a := 3009) (b := 1076) sub' (by decide)
  · exact good_sound (a := 2263) (b := 1064) sub' (by decide)
  · exact good_sound (a := 2247) (b := 1072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2881) (b := 1206) sub' (by decide)
  · exact good_sound (a := 2753) (b := 1334) sub' (by decide)
  · exact good_sound (a := 2517) (b := 1578) sub' (by decide)
  · exact good_sound (a := 2271) (b := 1056) sub' (by decide)
  · exact sound deg 4 0 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 3009) (b := 9270) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10334) (b := 5921) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10326) (b := 5929) sub' (by decide)
  · exact good_sound (a := 10310) (b := 5937) sub' (by decide)
  · exact good_sound (a := 10334) (b := 5921) sub' (by decide)
  · exact good_sound (a := 961) (b := 7200) sub' (by decide)
  · exact good_sound (a := 10334) (b := 5793) sub' (by decide)
  · exact good_sound (a := 10334) (b := 5921) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10334) (b := 5921) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 10334) (b := 5921) sub' (by decide)
  · exact good_sound (a := 9153) (b := 7200) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 199) (b := 7200) sub' (by decide)
  · exact good_sound (a := 199) (b := 7200) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10330) (b := 5413) sub' (by decide)
  · exact good_sound (a := 199) (b := 7200) sub' (by decide)
  · exact good_sound (a := 199) (b := 7200) sub' (by decide)
  · exact good_sound (a := 455) (b := 7200) sub' (by decide)
  · exact good_sound (a := 711) (b := 7200) sub' (by decide)
  · exact good_sound (a := 10330) (b := 5413) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 10330) (b := 5413) sub' (by decide)
  · exact good_sound (a := 8391) (b := 7200) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2517) (b := 5162) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_0
  · exact good_sound (a := 2263) (b := 5160) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_1
  · exact good_sound (a := 2271) (b := 5152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2389) (b := 5290) sub' (by decide)
  · exact good_sound (a := 2773) (b := 5418) sub' (by decide)
  · exact good_sound (a := 2517) (b := 5674) sub' (by decide)
  · exact good_sound (a := 2271) (b := 5152) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 2517) (b := 13354) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29168

theorem PEqualNP.Outside.L_lib_29168 :
  let N : List (List ℕ) := [[7, 8], [2, 3], [3, 4], [4, 5], [10, 11], [6, 12], [0, 13], [1, 8, 9], [1, 2, 9], [1, 2], [5, 6, 11], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29168.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
