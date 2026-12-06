import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30564

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 18], [19, 20], [9, 10], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 19 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [9, 0, 0, 10, 1, 11, 2, 12, 3, 9, 7, 9, 0, 13, 14, 15, 16, 17, 8, 9, 18, 9]), (15, [19, 20, 20, 0, 0, 21, 22, 23, 24, 19, 25, 26, 19, 27, 28, 0, 29, 30, 31, 19, 32, 19]), (4, [33, 34, 34, 35, 0, 0, 0, 36, 37, 33, 38, 39, 33, 40, 34, 41, 42, 43, 44, 33, 45, 33]), (18, [46, 47, 47, 47, 47, 47, 47, 0, 0, 46, 48, 49, 50, 51, 47, 52, 53, 54, 0, 46, 4, 46]), (21, [0, 55, 55, 55, 55, 55, 55, 55, 5, 56, 0, 57, 58, 59, 55, 60, 61, 62, 63, 56, 55, 0]), (20, [64, 65, 65, 65, 65, 65, 65, 65, 0, 0, 66, 67, 68, 69, 65, 70, 71, 72, 73, 74, 0, 6]), (9, [75, 76, 76, 76, 76, 76, 76, 76, 77, 0, 0, 78, 79, 80, 76, 81, 82, 83, 84, 85, 76, 0]), (8, [86, 87, 87, 87, 87, 87, 87, 87, 0, 0, 0, 88, 89, 90, 87, 91, 92, 93, 94, 95, 87, 96]), (6, [97, 98, 98, 98, 98, 99, 0, 0, 100, 101, 102, 103, 97, 104, 98, 105, 106, 107, 0, 97, 108, 101])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1066494, 2628097), (279894, 3873449), (279902, 3807905), (279934, 3676801), (279894, 3881641), (296278, 3889833), (279894, 3906217), (279902, 3873441), (279934, 3807873), (279934, 3676673), (1058298, 2677253), (32774, 4071409), (271706, 3857061), (312646, 3807921), (271738, 3725957), (50438, 4070129), (50182, 4070385), (51206, 4069361), (57350, 4071409), (49158, 4071409), (271706, 3922597), (271738, 3857029), (312582, 3807985), (1099014, 3021553), (1123818, 2677269), (16406, 3940289), (16414, 3940289), (337258, 3725973), (17694, 3939009), (17438, 3939265), (18462, 3938241), (24606, 3940289)]
private def lf_1 : List (Nat × Nat) := [(49182, 3940289), (81950, 3940289), (337258, 3857045), (279838, 3676865), (1066270, 2890433), (1254826, 2902613), (278654, 3677953), (279678, 3676929), (280702, 3675905), (1254826, 2906709), (286846, 3677953), (311422, 3677953), (344190, 3677953), (409726, 3677953), (3162878, 531713), (1066494, 2621952), (3164926, 529665), (3355306, 806229), (3171070, 531713), (3195646, 531713), (3228414, 531713), (3293950, 531713), (3425022, 531713), (1067263, 2622208), (1065214, 2629377), (1066238, 2628353), (1067262, 2627329), (1069310, 2622208), (1073406, 2629377), (1097982, 2629377), (1130750, 2629377), (1196286, 2629377)]
private def lf_2 : List (Nat × Nat) := [(1327358, 2629377), (279934, 1572864), (3163390, 531201), (1065726, 531713), (3163390, 525056), (1067774, 529665), (3163390, 529152), (1073918, 531713), (1098494, 531713), (1131262, 531713), (1196798, 531713), (1327870, 531713), (1066494, 524800), (3352234, 805205), (1065470, 2629121), (1067518, 2627073), (3354283, 807252), (1073662, 2629121), (1098238, 2629121), (1131006, 2629121), (1196542, 2629121), (1327614, 2629121), (1066750, 524544), (1255082, 2902357), (1254826, 2677333), (16478, 3940225), (16510, 3940225), (17790, 3938945), (1254826, 2640469), (17534, 3939201), (18558, 3938177), (24702, 3940225)]
private def lf_3 : List (Nat × Nat) := [(49278, 3940225), (82046, 3940225), (147582, 3940225), (1066366, 2890369)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30564

theorem PEqualNP.Outside.L_lib_30564 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 18], [19, 20], [9, 10], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30564.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
