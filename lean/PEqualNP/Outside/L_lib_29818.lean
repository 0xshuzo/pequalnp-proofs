import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29818

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 4], [5, 11], [7, 8], [0, 10], [1, 5], [2, 6], [12, 13], [0, 3, 8, 9], [0, 3, 9], [0, 3], [0, 4], [5, 6], [2, 3, 13], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 17, 1, 0, 18, 2, 19, 20, 21, 4, 5, 22, 23]), (9, [0, 24, 24, 0, 25, 24, 24, 24, 24, 0, 26, 24, 24, 24]), (5, [3, 27, 0, 28, 29, 0, 0, 30, 31, 32, 33, 27, 34, 35]), (9, [0, 36, 36, 0, 37, 38, 36, 36, 36, 0, 39, 36, 36, 36]), (3, [0, 40, 40, 0, 41, 40, 40, 40, 40, 40, 0, 40, 40, 40]), (5, [6, 42, 0, 43, 44, 0, 0, 45, 46, 47, 48, 7, 49, 50]), (9, [0, 36, 36, 0, 51, 52, 36, 36, 36, 0, 53, 36, 36, 36]), (1, [8, 0, 54, 55, 56, 0, 57, 58, 59, 60, 61, 0, 62, 63]), (4, [64, 0, 65, 66, 0, 0, 67, 68, 69, 70, 71, 9, 72, 73]), (9, [0, 74, 74, 0, 51, 74, 10, 74, 74, 0, 53, 11, 75, 76]), (11, [77, 78, 79, 80, 81, 0, 0, 82, 83, 84, 85, 0, 86, 87]), (10, [0, 88, 12, 88, 0, 14, 88, 89, 90, 91, 0, 88, 88, 88]), (11, [77, 78, 92, 13, 93, 0, 0, 94, 95, 96, 97, 0, 98, 99]), (13, [100, 101, 0, 0, 100, 100, 101, 102, 103, 104, 105, 101, 101, 0]), (11, [77, 78, 92, 15, 93, 0, 0, 94, 95, 96, 16, 0, 98, 99]), (13, [106, 101, 0, 0, 106, 107, 101, 102, 103, 104, 108, 101, 101, 0]), (3, [0, 109, 110, 0, 111, 110, 109, 112, 113, 114, 0, 109, 109, 109])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(133, 15482), (165, 15450), (129, 16254), (257, 16126), (513, 15870), (4229, 11386), (8325, 7290), (9, 15334), (9, 15350), (9, 16374), (4169, 2082), (4293, 3130), (4169, 2098), (4421, 3770), (4293, 3898), (4293, 3642), (4169, 3122), (8389, 7226), (4293, 11322), (49, 15302), (4169, 2998), (4169, 2982), (4169, 4022), (1025, 15342), (1025, 15358), (6217, 34), (6341, 1082), (6217, 50), (6469, 1722), (6341, 1850), (6341, 1594), (6217, 1074)]
private def lf_1 : List (Nat × Nat) := [(10437, 5178), (6341, 9274), (6217, 950), (6217, 934), (6217, 1974), (2081, 1950), (2081, 1050), (2081, 18), (2081, 14302), (2081, 1946), (2081, 1818), (2081, 1562), (2081, 1042), (2081, 14238), (2081, 10142), (17, 2082), (149, 2082), (25, 2082), (4185, 2082), (145, 2082), (273, 2082), (529, 2082), (1041, 2082), (4121, 2082), (8217, 2082), (6233, 934), (10329, 5030), (6233, 9126), (2049, 14334), (181, 2050), (2181, 13434), (2073, 13286)]
private def lf_2 : List (Nat × Nat) := [(2065, 13286), (2193, 13158), (2321, 13030), (2561, 13822), (3089, 13286), (6169, 9190), (10265, 5094), (181, 15434), (309, 16074), (181, 16202), (181, 15946), (4217, 2950), (2065, 14318), (309, 2690), (181, 2818), (181, 2562), (4217, 3974), (8313, 7046), (4217, 11142), (8305, 3982), (181, 14402), (309, 15042), (181, 15170), (181, 14914), (2057, 13426), (10321, 1966), (2073, 12386), (2073, 13410), (181, 14410), (3089, 13294), (3073, 13310), (309, 15050)]
private def lf_3 : List (Nat × Nat) := [(181, 15178), (181, 14922)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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
private theorem cert_0 : check 2 1 (extend g_0 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 4 (extend g_0 0 10) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 0 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 6 (extend g_s1 5 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 5 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 8 (extend g_s2 1 0) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 8 _ sub' cert_4
  · exact absurd rfl hne
  · exact good_sound (a := 2081) (b := 1950) sub' (by decide)
  · exact good_sound (a := 2081) (b := 1050) sub' (by decide)
  · exact good_sound (a := 2081) (b := 18) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2081) (b := 14302) sub' (by decide)
  · exact good_sound (a := 2081) (b := 1946) sub' (by decide)
  · exact good_sound (a := 2081) (b := 1818) sub' (by decide)
  · exact good_sound (a := 2081) (b := 1562) sub' (by decide)
  · exact good_sound (a := 2081) (b := 1042) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2081) (b := 14238) sub' (by decide)
  · exact good_sound (a := 2081) (b := 10142) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 6 _ sub' cert_3
  · exact good_sound (a := 6217) (b := 34) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6341) (b := 1082) sub' (by decide)
  · exact good_sound (a := 6217) (b := 50) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6469) (b := 1722) sub' (by decide)
  · exact good_sound (a := 6341) (b := 1850) sub' (by decide)
  · exact good_sound (a := 6341) (b := 1594) sub' (by decide)
  · exact good_sound (a := 6217) (b := 1074) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 10437) (b := 5178) sub' (by decide)
  · exact good_sound (a := 6341) (b := 9274) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 165) (b := 15450) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact good_sound (a := 257) (b := 16126) sub' (by decide)
  · exact good_sound (a := 513) (b := 15870) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 4229) (b := 11386) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7290) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29818

theorem PEqualNP.Outside.L_lib_29818 : let N : List (List ℕ) := [[1, 4], [5, 11], [7, 8], [0, 10], [1, 5], [2, 6], [12, 13], [0, 3, 8, 9], [0, 3, 9], [0, 3], [0, 4], [5, 6], [2, 3, 13], [2, 3]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29818.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
