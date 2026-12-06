import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30388

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 16], [10, 11], [3, 5], [4, 12], [5, 6, 12], [6, 7], [7, 13], [14, 15], [0, 9], [1, 17], [2, 3, 11], [2, 3], [5, 6], [7, 8], [0, 8, 15], [0, 8], [1, 9], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [0, 8, 1, 9, 10, 2, 10, 6, 0, 0, 11, 12, 13, 10, 14, 15, 16, 7]), (17, [17, 0, 0, 18, 19, 20, 19, 21, 19, 17, 22, 23, 24, 19, 25, 26, 27, 0]), (2, [28, 28, 0, 0, 29, 0, 29, 30, 29, 28, 28, 31, 3, 29, 32, 33, 34, 35]), (13, [36, 36, 36, 36, 37, 4, 37, 0, 0, 36, 36, 38, 36, 0, 39, 40, 41, 42]), (12, [43, 43, 43, 44, 45, 0, 0, 46, 47, 43, 43, 48, 0, 5, 49, 50, 51, 52]), (6, [53, 53, 53, 53, 54, 55, 0, 0, 56, 53, 53, 57, 53, 0, 58, 59, 60, 61]), (5, [62, 62, 62, 63, 64, 0, 0, 0, 65, 62, 62, 66, 63, 67, 68, 69, 70, 71]), (9, [72, 0, 73, 74, 75, 76, 75, 77, 75, 0, 78, 79, 80, 75, 81, 82, 83, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(148133, 15706), (18087, 12632), (22191, 8528), (19111, 13656), (18087, 14680), (18087, 12624), (38575, 24912), (22191, 41296), (148133, 81242), (131585, 61948), (83111, 144216), (87215, 140112), (148129, 12636), (148097, 12668), (84135, 145240), (83111, 146264), (152225, 8540), (147969, 45564), (164353, 29180), (197121, 61948), (1543, 61936), (87211, 140116), (18055, 12656), (3591, 61936), (17927, 45552), (34311, 29168), (67079, 61936), (132615, 61936), (13903, 49584), (22191, 8272), (15951, 49584), (30287, 33200)]
private def lf_1 : List (Nat × Nat) := [(46671, 16816), (79439, 49584), (144975, 49584), (5639, 57840), (5647, 57840), (9831, 4112), (22159, 8560), (5903, 8304), (7695, 57840), (22031, 41456), (38415, 25072), (71183, 57840), (136719, 57840), (5711, 49584), (22191, 80), (14095, 112), (30351, 368), (7759, 49584), (22095, 33200), (38479, 16816), (71247, 49584), (136783, 49584), (1575, 61904), (5679, 57808), (22223, 48), (87243, 131892), (7727, 57808), (87243, 140084), (22063, 41424), (38447, 25040), (71215, 57808), (136751, 57808)]
private def lf_2 : List (Nat × Nat) := [(513, 196094), (17061, 146778), (83111, 13144), (87215, 9040), (17057, 146782), (17025, 146814), (18085, 145754), (19109, 144730), (21153, 142686), (16897, 179710), (33281, 163326), (66049, 196094)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30388

theorem PEqualNP.Outside.L_lib_30388 : let N : List (List ℕ) := [[9, 16], [10, 11], [3, 5], [4, 12], [5, 6, 12], [6, 7], [7, 13], [14, 15], [0, 9], [1, 17], [2, 3, 11], [2, 3], [5, 6], [7, 8], [0, 8, 15], [0, 8], [1, 9], [1, 2]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30388.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
