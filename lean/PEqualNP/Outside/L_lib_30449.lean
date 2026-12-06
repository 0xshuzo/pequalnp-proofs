import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30449

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [4, 14], [5, 6], [6, 15], [7, 8], [16, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [6, 7], [0, 8, 17], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 14 && b.testBit 16 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [9, 1, 9, 0, 0, 10, 2, 11, 3, 9, 9, 12, 13, 0, 14, 15, 9, 16, 8]), (18, [0, 0, 17, 18, 19, 19, 19, 19, 20, 21, 22, 23, 24, 25, 19, 26, 20, 19, 0]), (4, [27, 28, 27, 29, 0, 0, 0, 30, 31, 32, 33, 34, 35, 27, 36, 37, 38, 39, 40]), (4, [27, 41, 27, 42, 0, 0, 0, 30, 4, 43, 44, 45, 46, 27, 47, 37, 27, 48, 49]), (6, [50, 51, 50, 52, 53, 54, 0, 0, 0, 55, 56, 57, 58, 50, 53, 59, 50, 5, 60]), (17, [0, 61, 6, 62, 63, 63, 63, 64, 0, 65, 66, 67, 68, 7, 63, 69, 70, 0, 71]), (10, [72, 0, 0, 73, 72, 72, 72, 72, 74, 75, 0, 76, 77, 78, 72, 79, 74, 72, 74]), (2, [80, 80, 0, 0, 81, 82, 83, 84, 80, 80, 80, 80, 80, 0, 85, 86, 80, 87, 80]), (8, [0, 88, 89, 90, 91, 91, 91, 92, 0, 93, 94, 95, 96, 97, 91, 98, 99, 92, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(412154, 75269), (280922, 239269), (280954, 206469), (414202, 77317), (412154, 79365), (189093, 334170), (280954, 239237), (280954, 206341), (182955, 336212), (410104, 81415), (410096, 81415), (150267, 327936), (183467, 336724), (182955, 337236), (412152, 79367), (414200, 77319), (182955, 336208), (442864, 81415), (412138, 75285), (18458, 468933), (16408, 475079), (280938, 206485), (280858, 206533), (18970, 468421), (19482, 467909), (18456, 473031), (20504, 470983), (16400, 475079), (280938, 239253), (156389, 334106), (411930, 75461), (280602, 206789)]
private def lf_1 : List (Nat × Nat) := [(18458, 468741), (16408, 474887), (18970, 468229), (19482, 467717), (18456, 472839), (20504, 470791), (16400, 474887), (280938, 206357), (280602, 206597), (444842, 75349), (18554, 468741), (16504, 474887), (16464, 474887), (16496, 474887), (19066, 468229), (19578, 467717), (18552, 472839), (20600, 470791), (49264, 474887), (280698, 206597), (149754, 337669), (147704, 343815), (147568, 343815), (147696, 343815), (150266, 337157), (150778, 336645), (149752, 341767), (151800, 339719), (180464, 343815), (19323, 196608), (411898, 75525), (148721, 342278)]
private def lf_2 : List (Nat × Nat) := [(149241, 342278), (147708, 329473), (149233, 342278), (151289, 340230), (153337, 338182), (147708, 337665), (182001, 342278), (155888, 335623), (155880, 335639), (280922, 231077), (188592, 335687), (280954, 198277), (148197, 334106), (280954, 231045), (280954, 198149), (150010, 337413), (182955, 74068), (147960, 343559), (16752, 474631), (147952, 343559), (150522, 336901), (151034, 336389), (150008, 341511), (152056, 339463), (182955, 74064), (180720, 343559), (150267, 65792)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30449

theorem PEqualNP.Outside.L_lib_30449 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 14], [5, 6], [6, 15], [7, 8], [16, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [6, 7], [0, 8, 17], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30449.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
