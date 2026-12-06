import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30440

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [16, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 17], [6, 7], [8, 9], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 16 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [8, 1, 9, 2, 10, 3, 0, 0, 0, 11, 4, 8, 12, 5, 6, 13, 14, 15, 16, 17, 7]), (20, [0, 0, 18, 19, 20, 21, 22, 23, 23, 23, 23, 24, 25, 26, 27, 28, 23, 29, 23, 23, 0]), (13, [30, 30, 0, 0, 31, 32, 33, 34, 35, 36, 37, 30, 38, 0, 39, 40, 41, 42, 43, 44, 45]), (14, [46, 46, 46, 46, 0, 0, 47, 48, 49, 50, 51, 46, 52, 53, 0, 54, 55, 56, 57, 58, 59]), (8, [60, 61, 62, 63, 64, 65, 66, 67, 0, 0, 0, 60, 68, 69, 70, 71, 67, 72, 67, 73, 74]), (1, [75, 0, 0, 76, 77, 78, 79, 80, 81, 82, 83, 75, 84, 0, 85, 86, 87, 88, 89, 90, 91]), (3, [92, 92, 92, 0, 0, 93, 94, 95, 96, 97, 98, 92, 99, 100, 0, 101, 102, 103, 104, 105, 106]), (10, [0, 107, 108, 109, 110, 111, 112, 113, 113, 113, 0, 114, 115, 116, 117, 118, 113, 119, 113, 113, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(34901, 2058154), (159147, 98388), (150959, 98384), (559701, 1533354), (159147, 102484), (134591, 98368), (134591, 65600), (165973, 1927082), (821845, 1271210), (559189, 1533866), (944811, 1148244), (34903, 2049960), (936623, 1148240), (34911, 2033568), (920255, 1115456), (133247, 1902464), (946859, 1150292), (944811, 1152340), (34903, 2058152), (34911, 2049952), (920255, 1148224), (34911, 2033536), (10243, 245880), (936621, 1156434), (142755, 114776), (920253, 1123650), (11651, 245880), (11523, 245880), (11779, 245880), (11267, 245880), (14339, 245880), (159139, 98392)]
private def lf_1 : List (Nat × Nat) := [(920253, 1156418), (133245, 1910658), (142723, 114808), (273667, 245880), (534531, 245880), (1058819, 245880), (18447, 196704), (920245, 1140042), (19855, 196704), (19727, 196704), (19983, 196704), (19471, 196704), (22543, 196704), (26639, 196704), (920245, 1172810), (133237, 1927050), (150927, 65632), (281871, 196704), (542735, 196704), (1067023, 196704), (35157, 2057898), (35925, 483754), (421547, 98644), (35927, 475560), (413359, 98640), (35935, 459168), (396991, 65856), (134271, 328064), (421547, 102740), (35927, 483752), (35935, 475552), (396991, 98624)]
private def lf_2 : List (Nat × Nat) := [(35935, 459136), (559445, 1533610), (35925, 1532330), (2051, 254076), (150955, 106580), (936621, 1148242), (134563, 122972), (920253, 1115458), (3459, 254076), (3331, 254076), (3587, 254076), (3075, 254076), (6147, 254076), (150947, 106588), (920253, 1148226), (141437, 1902466), (134531, 123004), (265475, 254076), (526339, 254076), (1050627, 254076), (2063, 245872), (134575, 114768), (920245, 1123658), (3471, 245872), (3343, 245872), (3599, 245872), (3087, 245872), (6159, 245872), (10255, 245872), (920245, 1156426), (149621, 1910666), (134543, 114800)]
private def lf_3 : List (Nat × Nat) := [(265487, 245872), (526351, 245872), (1050639, 245872), (1083477, 1009578), (944811, 99668), (1083479, 1001384), (936623, 99664), (1083487, 984992), (920255, 66880), (1181823, 853888), (946859, 101716), (944811, 103764), (1083479, 1009576), (1083487, 1001376), (920255, 99648), (1083487, 984960)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30440

theorem PEqualNP.Outside.L_lib_30440 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [16, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 17], [6, 7], [8, 9], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30440.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
