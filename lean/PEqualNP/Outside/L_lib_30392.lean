import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30392

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [12, 13], [4, 14], [5, 6], [6, 15], [7, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [4, 5], [6, 7], [7, 8], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 13 ∧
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
  a.testBit 1 && b.testBit 13 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [1, 10, 2, 11, 7, 11, 0, 0, 12, 13, 14, 15, 16, 11, 11, 0, 17, 9]), (17, [0, 18, 19, 20, 21, 20, 21, 21, 0, 22, 23, 24, 25, 21, 20, 20, 21, 0]), (10, [26, 0, 0, 27, 26, 27, 26, 26, 26, 26, 0, 28, 3, 26, 27, 27, 26, 26]), (17, [0, 18, 4, 20, 29, 20, 29, 29, 0, 30, 31, 24, 32, 29, 20, 20, 29, 0]), (2, [5, 33, 0, 34, 35, 36, 37, 38, 39, 40, 6, 41, 0, 0, 42, 43, 44, 45]), (8, [0, 0, 46, 47, 47, 47, 47, 47, 0, 48, 49, 50, 51, 47, 47, 47, 47, 47]), (8, [0, 0, 52, 53, 53, 53, 53, 53, 0, 48, 52, 54, 55, 53, 53, 53, 53, 53]), (14, [56, 57, 57, 57, 0, 0, 58, 59, 60, 61, 62, 63, 57, 64, 0, 8, 65, 66]), (5, [67, 68, 69, 70, 71, 0, 0, 72, 73, 74, 75, 76, 77, 71, 70, 0, 78, 79]), (7, [80, 81, 82, 83, 84, 83, 84, 0, 0, 85, 86, 87, 88, 84, 83, 83, 84, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(51242, 210901), (4566, 57384), (51498, 210645), (51754, 210389), (52266, 209877), (4566, 59432), (55338, 206805), (117034, 145109), (182442, 79701), (51755, 209108), (69974, 188584), (53807, 205008), (52267, 209620), (51755, 210132), (69974, 190632), (51755, 209104), (53294, 206801), (69974, 190121), (69974, 192169), (53294, 205008), (182954, 79189), (183466, 78677), (186538, 75605), (6, 260089), (49198, 210897), (65878, 194217), (32806, 227289), (65862, 194233), (131206, 128889), (262, 259833), (518, 259577), (2054, 260089)]
private def lf_1 : List (Nat × Nat) := [(49190, 210905), (32774, 227321), (65798, 194297), (131078, 129017), (182955, 78164), (519, 254456), (183467, 78676), (519, 259576), (519, 256504), (519, 258552), (182955, 79188), (1030, 254456), (1030, 256504), (1030, 258552), (21007, 41008), (20494, 41008), (20942, 41008), (20878, 41008), (20750, 41008), (21006, 41008), (21518, 41008), (22542, 41008), (36918, 24584), (86286, 41008), (151822, 41008), (51658, 13877), (18474, 210901), (51658, 12340), (4566, 24616), (53710, 8240), (117066, 145077), (18730, 210645)]
private def lf_2 : List (Nat × Nat) := [(18986, 210389), (19498, 209877), (4566, 26664), (22570, 206805), (84266, 145109), (51658, 144949), (182570, 79573), (51370, 79701), (182570, 78036), (69974, 57512), (184622, 73936), (51882, 79189), (52394, 78677), (69974, 59560), (55466, 75605)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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

end PEqualNP.Outside.L_lib_30392

theorem PEqualNP.Outside.L_lib_30392 : let N : List (List ℕ) := [[9, 10], [2, 11], [12, 13], [4, 14], [5, 6], [6, 15], [7, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [4, 5], [6, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30392.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
