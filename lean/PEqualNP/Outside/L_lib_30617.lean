import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30617

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 5], [5, 15], [16, 17], [7, 18], [8, 9], [9, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7, 17], [6, 7], [7, 8], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 18 ∧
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
  a.testBit 16 && b.testBit 18 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [1, 16, 0, 0, 17, 4, 18, 5, 16, 6, 16, 19, 20, 0, 21, 22, 8, 23, 16, 16]), (7, [2, 24, 25, 26, 27, 28, 29, 0, 0, 0, 30, 31, 32, 33, 34, 35, 36, 37, 3, 38]), (9, [0, 39, 40, 41, 42, 43, 44, 44, 45, 0, 0, 46, 47, 48, 49, 50, 44, 51, 45, 45]), (6, [52, 53, 54, 55, 56, 57, 0, 0, 58, 59, 60, 61, 62, 52, 63, 64, 65, 66, 0, 67]), (3, [68, 69, 68, 0, 0, 0, 70, 68, 69, 68, 69, 71, 72, 69, 73, 74, 68, 75, 69, 69]), (17, [76, 77, 78, 77, 79, 77, 0, 0, 77, 80, 77, 81, 82, 77, 83, 84, 85, 0, 77, 77]), (7, [86, 24, 25, 26, 27, 28, 29, 0, 0, 0, 30, 31, 32, 33, 34, 35, 36, 37, 7, 38]), (6, [87, 53, 54, 55, 56, 57, 0, 0, 58, 59, 88, 61, 62, 89, 63, 64, 65, 66, 0, 67]), (6, [90, 91, 92, 9, 93, 12, 0, 0, 94, 95, 96, 97, 98, 99, 100, 64, 65, 13, 0, 101]), (15, [102, 102, 102, 10, 102, 0, 0, 102, 102, 102, 102, 102, 102, 102, 102, 0, 103, 104, 102, 102]), (14, [105, 105, 105, 0, 0, 106, 107, 105, 105, 105, 105, 105, 105, 105, 0, 11, 107, 108, 105, 105]), (4, [109, 109, 109, 110, 0, 0, 110, 109, 109, 109, 109, 109, 109, 109, 109, 0, 110, 111, 109, 109]), (15, [112, 112, 112, 112, 112, 0, 0, 112, 112, 112, 112, 112, 112, 112, 112, 0, 103, 113, 112, 112]), (3, [114, 114, 114, 0, 0, 0, 75, 114, 114, 114, 114, 114, 114, 114, 114, 115, 14, 75, 114, 114]), (5, [116, 116, 116, 116, 116, 0, 15, 116, 116, 116, 116, 116, 116, 116, 116, 116, 0, 0, 116, 116]), (15, [117, 117, 117, 117, 117, 0, 0, 117, 117, 117, 117, 117, 117, 117, 117, 0, 103, 118, 117, 117])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(68333, 795906), (68269, 828754), (68269, 795970), (70381, 797954), (68333, 800002), (68269, 845138), (68269, 828738), (68269, 927042), (73898, 843605), (65772, 802563), (65768, 802563), (65776, 802563), (65760, 802563), (65728, 802563), (74922, 842581), (67820, 800515), (69868, 798467), (73896, 843607), (82152, 802563), (98496, 802563), (65664, 982911), (196800, 802563), (599210, 318293), (74410, 843093), (66284, 802051), (66280, 802051), (66288, 802051), (66272, 802051), (66240, 802051), (75971, 787200), (68332, 800003), (70380, 797955)]
private def lf_1 : List (Nat × Nat) := [(74408, 843095), (82664, 802051), (99008, 802051), (197312, 802051), (75843, 262272), (65646, 262272), (65644, 802691), (65640, 802691), (65648, 802691), (65632, 802691), (76611, 262272), (76355, 262272), (76867, 262272), (67694, 262272), (69742, 262272), (82024, 802691), (98368, 950207), (65600, 982975), (196672, 802691), (600643, 262272), (68237, 927074), (84725, 795914), (84661, 795978), (86773, 797962), (84725, 800010), (84621, 927074), (84661, 828746), (84661, 927050), (198701, 796546), (117461, 927018), (196652, 802691), (196656, 802691)]
private def lf_2 : List (Nat × Nat) := [(199213, 796034), (119509, 929066), (117461, 931114), (213032, 802691), (229408, 802691), (196608, 851935), (67821, 796418), (67695, 262272), (68719, 262272), (73836, 262272), (116821, 927658), (73794, 974781), (114772, 933803), (98384, 950191), (599362, 449213), (117333, 927146), (74818, 973757), (75842, 972733), (77890, 970685), (73792, 974783), (114768, 933807), (599106, 449469), (65640, 851863), (117397, 927082), (65640, 982935), (65640, 819079), (98392, 950183), (84677, 828698), (65640, 950151), (65640, 819095), (65624, 982951), (65640, 950167)]
private def lf_3 : List (Nat × Nat) := [(65632, 851871), (65632, 982943), (196672, 819087), (84661, 959818), (196672, 851903), (196672, 851871), (248469, 796010)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30617

theorem PEqualNP.Outside.L_lib_30617 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [5, 15], [16, 17], [7, 18], [8, 9], [9, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7, 17], [6, 7], [7, 8], [9, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30617.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
