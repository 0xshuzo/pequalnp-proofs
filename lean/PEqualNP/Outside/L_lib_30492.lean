import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30492

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 5], [15, 16], [6, 17], [7, 8], [8, 9], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [5, 6, 16], [5, 6], [6, 7], [9, 10, 19], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 16 ∧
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
  a.testBit 9 && b.testBit 16 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [10, 1, 11, 2, 12, 3, 0, 0, 0, 13, 7, 14, 15, 8, 16, 17, 18, 9, 19, 20, 21]), (10, [0, 0, 22, 23, 24, 25, 26, 27, 28, 29, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]), (13, [40, 40, 0, 0, 41, 42, 43, 44, 45, 40, 40, 40, 46, 0, 47, 48, 49, 50, 51, 52, 53]), (3, [54, 54, 54, 0, 0, 0, 55, 56, 57, 54, 54, 54, 58, 59, 60, 4, 55, 61, 62, 63, 64]), (4, [65, 65, 65, 65, 0, 66, 5, 67, 68, 65, 65, 65, 69, 70, 71, 0, 0, 72, 73, 74, 75]), (7, [76, 77, 78, 79, 80, 81, 6, 0, 0, 0, 82, 83, 84, 85, 86, 87, 81, 81, 88, 89, 90]), (17, [91, 91, 91, 91, 91, 92, 0, 0, 93, 91, 91, 91, 94, 95, 96, 97, 92, 0, 98, 99, 100]), (19, [101, 102, 103, 104, 105, 106, 107, 106, 106, 0, 0, 108, 109, 110, 111, 112, 106, 106, 106, 0, 113]), (1, [114, 0, 0, 115, 116, 117, 118, 119, 120, 121, 121, 114, 122, 0, 123, 124, 118, 125, 126, 127, 128]), (5, [129, 129, 129, 129, 130, 0, 0, 131, 132, 129, 129, 129, 133, 134, 135, 130, 136, 0, 137, 138, 139])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(140970, 120917), (143019, 114772), (134831, 98384), (1100373, 992682), (145067, 116820), (143019, 118868), (134831, 114768), (134831, 98368), (167615, 65600), (1362517, 730538), (1624661, 468394), (140970, 1169493), (1190571, 902484), (132776, 122966), (1182383, 886096), (132768, 122974), (1215167, 853312), (1664, 254078), (263936, 254078), (1536, 254078), (1192619, 904532), (1190571, 906580), (140968, 114774), (1182383, 902480), (165536, 90206), (1083999, 984480), (132736, 123006), (263680, 254078), (525824, 254078), (1050112, 254078), (11779, 229496), (1182381, 894290)]
private def lf_1 : List (Nat × Nat) := [(143011, 98392), (1215165, 861506), (11907, 229496), (274179, 229496), (15875, 229496), (1182381, 910674), (175779, 65624), (1083997, 992674), (142979, 98424), (273923, 229496), (536067, 229496), (1060355, 229496), (3599, 196704), (1231541, 861514), (3727, 196704), (265999, 196704), (7695, 196704), (11791, 196704), (19983, 196704), (134799, 65632), (265743, 196704), (527887, 196704), (1052175, 196704), (3615, 196704), (1198773, 894282), (3743, 196704), (266015, 196704), (7711, 196704), (11807, 196704), (19999, 196704), (134815, 65632), (265759, 196704)]
private def lf_2 : List (Nat × Nat) := [(527903, 196704), (1052191, 196704), (304970, 219317), (282453, 237738), (307019, 213172), (282455, 229544), (298831, 196784), (266079, 196768), (1330005, 238762), (309067, 215220), (307019, 217268), (282455, 237736), (298831, 213168), (266079, 229536), (1592149, 500906), (1330005, 763050), (304970, 1267893), (167487, 65728), (3807, 196640), (429887, 65728), (171583, 65728), (175679, 65728), (183871, 65728), (3807, 229408), (429631, 65728), (691775, 65728), (1216063, 65728), (140970, 907605), (52821, 991658), (143019, 901460), (52823, 983464), (134831, 885072)]
private def lf_3 : List (Nat × Nat) := [(36447, 983456), (167615, 852288), (145067, 903508), (143019, 905556), (52823, 991656), (134831, 901456), (134831, 885056), (140970, 1956181), (3587, 254076), (134827, 122964), (1182381, 886098), (134819, 122972), (1215165, 853314), (3715, 254076), (265987, 254076), (1538, 254076), (7683, 254076), (1182381, 902482), (167587, 90204), (134787, 123004), (265731, 254076), (527875, 254076), (1052163, 254076), (3631, 196672), (36415, 196672), (36543, 196672), (298815, 196672), (40511, 196672), (44607, 196672), (52799, 196672), (36575, 65568), (298559, 196672)]
private def lf_4 : List (Nat × Nat) := [(560703, 196672), (1084991, 196672)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30492

theorem PEqualNP.Outside.L_lib_30492 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [15, 16], [6, 17], [7, 8], [8, 9], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [5, 6, 16], [5, 6], [6, 7], [9, 10, 19], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30492.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
