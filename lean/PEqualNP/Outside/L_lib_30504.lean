import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30504

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 18 ∧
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
  a.testBit 15 && b.testBit 18 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 15 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 9, 2, 10, 3, 10, 6, 0, 0, 0, 11, 12, 13, 14, 15, 10, 10, 10, 16]), (9, [0, 17, 18, 19, 20, 19, 20, 19, 20, 0, 0, 21, 22, 23, 24, 19, 19, 19, 25]), (12, [26, 0, 0, 27, 28, 27, 29, 27, 30, 31, 32, 26, 0, 33, 34, 27, 27, 27, 26]), (17, [35, 36, 35, 37, 4, 37, 0, 0, 38, 39, 40, 41, 42, 43, 35, 37, 37, 0, 35]), (16, [44, 45, 44, 46, 0, 0, 47, 48, 49, 50, 51, 52, 53, 54, 44, 46, 0, 5, 44]), (5, [55, 56, 57, 58, 59, 0, 0, 60, 61, 62, 63, 64, 65, 66, 67, 58, 58, 0, 68]), (17, [35, 36, 35, 37, 7, 37, 0, 0, 38, 39, 40, 41, 42, 43, 35, 37, 37, 0, 35]), (16, [44, 45, 44, 46, 0, 0, 69, 69, 49, 50, 51, 52, 53, 54, 44, 46, 0, 8, 44]), (5, [70, 56, 70, 58, 70, 0, 0, 71, 72, 73, 74, 64, 65, 66, 70, 58, 58, 0, 70])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(237738, 286549), (229544, 294743), (35669, 468138), (239786, 284501), (241834, 282453), (237736, 286551), (35669, 483498), (35669, 467114), (238250, 286037), (33620, 473259), (230056, 294231), (33616, 489647), (240298, 283989), (242346, 281941), (238248, 286039), (50000, 473259), (36181, 467626), (33020, 268289), (234153, 288086), (229548, 270161), (164028, 270145), (33020, 270081), (33020, 269825), (33020, 269313), (244393, 279894), (229548, 286545), (32976, 489519), (237610, 286677), (229416, 294871), (32976, 491311), (32976, 491055), (32976, 490543)]
private def lf_1 : List (Nat × Nat) := [(239658, 284629), (241706, 282581), (237608, 286679), (163888, 358415), (106506, 417781), (98312, 425975), (163888, 360399), (163888, 360335), (163888, 360207), (163888, 359951), (163888, 359439), (108554, 415733), (110602, 413685), (106504, 417783), (34869, 468938), (106538, 286677), (32820, 475083), (98344, 294871), (32816, 491471), (32944, 491343), (32976, 360239), (35381, 468426), (32976, 359471), (108586, 284629), (110634, 282581), (106536, 286679), (49200, 475083), (32976, 358447), (98504, 423991), (229576, 292919), (35509, 468298), (229576, 294711)]
private def lf_2 : List (Nat × Nat) := [(229576, 294455), (229576, 293943)]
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30504

theorem PEqualNP.Outside.L_lib_30504 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30504.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
