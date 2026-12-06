import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30638

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[13, 14], [11, 12], [4, 5], [10, 21], [5, 15], [6, 7], [7, 8], [16, 17], [9, 18], [19, 20], [1, 22], [0, 2, 12], [0, 2], [2, 4, 14], [2, 4], [5, 6], [8, 9, 17], [8, 9], [3, 9], [3, 10, 20], [3, 10], [1, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 3 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [1, 17, 0, 17, 0, 0, 18, 2, 19, 3, 4, 17, 17, 20, 21, 22, 23, 24, 25, 26, 27, 17, 15]), (12, [0, 28, 0, 28, 29, 30, 31, 32, 33, 34, 28, 28, 0, 35, 36, 37, 38, 39, 40, 41, 42, 28, 28]), (5, [43, 44, 44, 44, 43, 0, 0, 0, 45, 46, 47, 48, 49, 43, 50, 51, 52, 53, 54, 55, 56, 44, 57]), (17, [58, 59, 59, 59, 58, 58, 58, 58, 0, 0, 60, 61, 62, 58, 63, 64, 65, 0, 66, 67, 68, 59, 69]), (17, [70, 59, 59, 59, 70, 70, 70, 70, 0, 0, 5, 71, 72, 70, 73, 74, 75, 0, 66, 76, 77, 59, 78]), (5, [79, 44, 44, 44, 79, 0, 0, 0, 45, 80, 6, 81, 82, 79, 83, 84, 85, 86, 54, 87, 88, 44, 89]), (12, [0, 90, 0, 90, 91, 92, 93, 94, 95, 96, 7, 90, 0, 97, 98, 99, 100, 101, 102, 103, 104, 90, 12]), (18, [105, 8, 105, 0, 105, 105, 105, 105, 105, 0, 106, 107, 108, 105, 109, 110, 105, 111, 0, 112, 113, 11, 114]), (20, [115, 9, 115, 0, 115, 115, 115, 115, 115, 115, 0, 116, 117, 115, 118, 119, 115, 120, 121, 122, 0, 10, 123]), (22, [0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 125, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 125, 0]), (21, [142, 0, 142, 143, 142, 142, 142, 142, 142, 142, 0, 144, 145, 142, 146, 147, 142, 148, 149, 142, 150, 0, 151]), (21, [152, 0, 152, 143, 152, 152, 152, 152, 152, 153, 0, 154, 155, 152, 156, 157, 152, 158, 149, 159, 150, 0, 160]), (18, [105, 13, 105, 0, 105, 105, 105, 105, 105, 0, 106, 107, 161, 105, 109, 110, 105, 111, 0, 112, 113, 14, 162]), (10, [163, 0, 163, 164, 165, 165, 166, 166, 166, 166, 0, 167, 168, 163, 169, 170, 166, 171, 172, 166, 173, 164, 0]), (21, [152, 0, 152, 143, 152, 152, 152, 152, 152, 153, 0, 154, 174, 152, 156, 157, 152, 158, 149, 159, 150, 0, 175]), (10, [176, 0, 16, 177, 178, 179, 180, 181, 182, 183, 0, 184, 185, 176, 186, 187, 188, 189, 190, 191, 192, 177, 0]), (12, [0, 193, 0, 193, 194, 195, 196, 197, 198, 199, 193, 193, 0, 200, 201, 202, 203, 204, 205, 206, 207, 193, 166])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4794353, 2103310), (4794033, 2365774), (4794097, 2365710), (4802545, 2111502), (4794353, 2119694), (4794033, 2398542), (4859633, 2431246), (4794097, 2496782), (4794353, 2365454), (5318641, 2627598), (4794353, 3151886), (8197, 6298634), (8197, 8364026), (8197, 8331242), (8197, 8331210), (8197, 8331146), (8197, 8134410), (8197, 7872010), (16389, 8372218), (8197, 8380410), (8197, 8364010), (8197, 8331018), (8197, 8265482), (8197, 8134154), (8197, 7871498), (8197, 7347210), (8241, 8331150), (4827089, 2103342), (4826833, 2365742), (4728369, 2562446), (4203569, 4135822), (10289, 8329102)]
private def lf_1 : List (Nat × Nat) := [(12337, 8327054), (24625, 8331150), (41009, 8331150), (4793905, 2496910), (4859441, 2431374), (4827089, 2365486), (4727857, 3611534), (5252145, 3087246), (4202545, 4136846), (139505, 7872014), (4761425, 2300078), (4400369, 3676686), (207089, 7869966), (209137, 7867918), (221425, 7872014), (237809, 7872014), (205041, 7872014), (4761425, 2562222), (4924657, 3152398), (5448945, 2628110), (4399345, 3677710), (139505, 6298638), (207089, 6296590), (209137, 6294542), (221425, 6298638), (237809, 6298638), (205041, 6298638), (5285713, 2824366), (4761425, 3348654), (4399345, 2104334), (8241, 6298638), (4433105, 3676718)]
private def lf_2 : List (Nat × Nat) := [(10289, 6296590), (12337, 6294542), (24625, 6298638), (41009, 6298638), (4892369, 2431278), (4826833, 2496814), (5351377, 2627630), (4827089, 3151918), (4202545, 2104334), (4794357, 2103306), (4794021, 2398554), (4203525, 4135914), (4794037, 2365770), (4203573, 4135818), (4794101, 2365706), (4400373, 3676682), (4802213, 2406746), (4794021, 2414938), (4794037, 2398538), (4859637, 2431242), (4794101, 2496778), (4794357, 2365450), (5318645, 2627594), (4794357, 3151882), (336373, 6298634), (4515153, 2689710), (338421, 6296586), (340465, 6294542), (352757, 6298634), (369141, 6298634), (467445, 6298634), (5039441, 3213998)]
private def lf_3 : List (Nat × Nat) := [(5563729, 2689710), (4530677, 2104330), (1123317, 6298634), (1649653, 6296586), (1651697, 6294542), (1663989, 6298634), (1680373, 6298634), (1778677, 6298634), (1909749, 6298634), (1647605, 6298634), (5841909, 2104330), (1649651, 6292492), (1649655, 6292488), (1649319, 6587736), (1682391, 6292520), (1649335, 6554952), (1583991, 6489224), (1649399, 6554888), (338423, 7865864), (1651699, 6294540), (1649655, 6296584), (2087923, 4203532), (1649319, 6604120), (1649335, 6587720), (403959, 7931400), (1649655, 6423560), (1649655, 6554632), (1125367, 6816776), (338423, 7341064), (3744757, 4201482), (4794357, 2097160), (3746805, 4199434)]
private def lf_4 : List (Nat × Nat) := [(3748849, 4197390), (3761141, 4201482), (3777525, 4201482), (3875829, 4201482), (4794357, 2359304), (4794357, 3145736), (7939061, 7178), (2433525, 4201482), (4400373, 3670536), (2435573, 4199434), (2437617, 4197390), (2449909, 4201482), (2466293, 4201482), (2564597, 4201482), (5318645, 2621448), (6627829, 7178), (4714993, 3086), (4710897, 3086), (9221, 6297610), (338423, 2098184), (9269, 6297610), (600053, 6297610), (602101, 6295562), (518643, 5132), (616437, 6297610), (632821, 6297610), (731125, 6297610), (862197, 6297610), (1648629, 6297610), (6812145, 3086), (6808049, 3086), (600049, 6297614)]
private def lf_5 : List (Nat × Nat) := [(4202501, 2098184), (4202501, 4163576), (4202501, 4130792), (4202501, 4130760), (4202501, 4130696), (4202501, 3933960), (4202501, 3671560), (602097, 6295566), (604145, 6293518), (4202501, 4179960), (4202501, 4163560), (4202501, 4130568), (4202501, 4065032), (4202501, 3933704), (4202501, 3671048), (4202501, 3146760), (4202501, 2104330), (4202501, 4169722), (4202501, 4136938), (4202501, 4136906), (4202501, 4136842), (4202501, 3940106), (4202501, 3677706), (4210693, 343546), (4202501, 4186106), (4202501, 4169706), (4202501, 4136714), (4202501, 4071178), (4202501, 3939850), (4202501, 3677194), (4202501, 3152906)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 2 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 5 (extend g_s1 17 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 139505) (b := 6298638) sub' (by decide)
  · exact good_sound (a := 4761425) (b := 2300078) sub' (by decide)
  · exact good_sound (a := 4761425) (b := 2300078) sub' (by decide)
  · exact good_sound (a := 4761425) (b := 2300078) sub' (by decide)
  · exact good_sound (a := 139505) (b := 6298638) sub' (by decide)
  · exact good_sound (a := 139505) (b := 6298638) sub' (by decide)
  · exact good_sound (a := 139505) (b := 6298638) sub' (by decide)
  · exact good_sound (a := 139505) (b := 6298638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_3
  · exact good_sound (a := 207089) (b := 6296590) sub' (by decide)
  · exact good_sound (a := 209137) (b := 6294542) sub' (by decide)
  · exact good_sound (a := 139505) (b := 6298638) sub' (by decide)
  · exact good_sound (a := 221425) (b := 6298638) sub' (by decide)
  · exact good_sound (a := 237809) (b := 6298638) sub' (by decide)
  · exact good_sound (a := 205041) (b := 6298638) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4761425) (b := 2562222) sub' (by decide)
  · exact good_sound (a := 5285713) (b := 2824366) sub' (by decide)
  · exact good_sound (a := 4761425) (b := 3348654) sub' (by decide)
  · exact good_sound (a := 4761425) (b := 2300078) sub' (by decide)
  · exact good_sound (a := 4399345) (b := 2104334) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 15 (extend g_0 2 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4794353) (b := 2103310) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4794353) (b := 2103310) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4794033) (b := 2365774) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 4794097) (b := 2365710) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 4794353) (b := 2103310) sub' (by decide)
  · exact good_sound (a := 4794353) (b := 2103310) sub' (by decide)
  · exact good_sound (a := 4802545) (b := 2111502) sub' (by decide)
  · exact good_sound (a := 4794353) (b := 2119694) sub' (by decide)
  · exact good_sound (a := 4794033) (b := 2398542) sub' (by decide)
  · exact good_sound (a := 4859633) (b := 2431246) sub' (by decide)
  · exact good_sound (a := 4794097) (b := 2496782) sub' (by decide)
  · exact good_sound (a := 4794353) (b := 2365454) sub' (by decide)
  · exact good_sound (a := 5318641) (b := 2627598) sub' (by decide)
  · exact good_sound (a := 4794353) (b := 3151886) sub' (by decide)
  · exact good_sound (a := 4794353) (b := 2103310) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30638

theorem PEqualNP.Outside.L_lib_30638 : let N : List (List ℕ) := [[13, 14], [11, 12], [4, 5], [10, 21], [5, 15], [6, 7], [7, 8], [16, 17], [9, 18], [19, 20], [1, 22], [0, 2, 12], [0, 2], [2, 4, 14], [2, 4], [5, 6], [8, 9, 17], [8, 9], [3, 9], [3, 10, 20], [3, 10], [1, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30638.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
