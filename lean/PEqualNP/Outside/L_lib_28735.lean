import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

namespace PEqualNP.Outside.L_lib_28735

abbrev Graph := List (List ℕ)
abbrev Arc := ℕ × ℕ
abbrev Witness := List Arc × List ℕ × List ℕ
abbrev Branch := List Arc × ℕ

def base : Graph :=
  [[1, 7], [2, 8], [3, 9], [4, 5], [5, 6], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4]]

abbrev InGraph (M : Graph) (e : Arc) := e.2 ∈ M.getD e.1 []
abbrev Available (M : Graph) (es : List Arc) := ∀ e ∈ es, InGraph M e

abbrev TwoWalks (M : Graph) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
    (∀ i j, p i ≠ q j)

/-- Each vertex has a successor in the same list, using old arcs or the indicated extra arcs. -/
abbrev ClosedBy (es : List Arc) (vertices : List ℕ) : Prop :=
  ∀ x ∈ vertices, x < 10 ∧ ∃ y ∈ vertices, InGraph base (x,y) ∨ (x,y) ∈ es

abbrev Valid (w : Witness) : Prop :=
  1 ∈ w.2.1 ∧ 4 ∈ w.2.2 ∧ (∀ x ∈ w.2.1, x ∉ w.2.2) ∧
  ClosedBy w.1 w.2.1 ∧ ClosedBy w.1 w.2.2

theorem walkWithin (M : Graph) {s : ℕ} (vs : List ℕ) (start : s ∈ vs)
    (step : ∀ x ∈ vs, ∃ y ∈ vs, InGraph M (x,y)) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, InGraph M (p i, p (i+1))) ∧ (∀ i, p i ∈ vs) := by
  classical
  let next (x : {a // a ∈ vs}) : {a // a ∈ vs} :=
    ⟨Classical.choose (step x.val x.property), (Classical.choose_spec (step x.val x.property)).1⟩
  let path : ℕ → {a // a ∈ vs} := Nat.rec ⟨s, start⟩ (fun _ x => next x)
  exact ⟨fun i => (path i).val, rfl,
    fun i => (Classical.choose_spec (step (path i).val (path i).property)).2,
    fun i => (path i).property⟩

theorem realize (M : Graph) (extendsBase : ∀ x, x < 10 → ∀ y ∈ base.getD x [], InGraph M (x,y))
    (w : Witness) (valid : Valid w) (available : Available M w.1) : TwoWalks M := by
  obtain ⟨hs, ht, apart, left, right⟩ := valid
  have follow (vs : List ℕ) (h : ClosedBy w.1 vs) (x : ℕ) (hx : x ∈ vs) :
      ∃ y ∈ vs, InGraph M (x,y) := by
    obtain ⟨bound, y, hy, edge⟩ := h x hx
    exact ⟨y, hy, edge.elim (extendsBase x bound y) (available (x,y))⟩
  obtain ⟨p, hp, mp, stayP⟩ := walkWithin M _ hs (follow _ left)
  obtain ⟨q, hq, mq, stayQ⟩ := walkWithin M _ ht (follow _ right)
  exact ⟨p, q, hp, hq, fun i => ⟨mp i, mq i⟩,
    fun i j he => apart (p i) (stayP i) (he ▸ stayQ j)⟩

/-- All possible extra outgoing arcs from one vertex. -/
def choices (x : ℕ) : List Arc :=
  (((List.range 10).filter fun y => decide (y ≠ x ∧ y ∉ base.getD x [])).map fun y => (x,y))

theorem baseDegree : ∀ x ∈ List.range 10, (base.getD x []).toFinset.card = 2 := by decide

theorem hasChoice (M : Graph) (x : ℕ) (hx : x < 10)
    (targets : ∀ y ∈ M.getD x [], y < 10 ∧ y ≠ x)
    (degree : 3 ≤ (M.getD x []).toFinset.card) : ∃ e ∈ choices x, InGraph M e := by
  have extra : ∃ y ∈ M.getD x [], y ∉ base.getD x [] := by
    by_contra! h
    have sub : (M.getD x []).toFinset ⊆ (base.getD x []).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (h y (List.mem_toFinset.mp hy))
    have bound := Finset.card_le_card sub
    rw [baseDegree x (List.mem_range.mpr hx)] at bound
    omega
  obtain ⟨y, hy, fresh⟩ := extra
  obtain ⟨hy10, hyx⟩ := targets y hy
  exact ⟨(x,y), List.mem_map.mpr ⟨y, List.mem_filter.mpr
    ⟨List.mem_range.mpr hy10, decide_eq_true ⟨hyx, fresh⟩⟩, rfl⟩, hy⟩

/-- In a branch we know the arcs in the first component and split on the vertex in the second.
    Each choice either contains a witness or reaches a later branch. -/
abbrev LeadsTo (ws : List Witness) (later : List Branch) (es : List Arc) : Prop :=
  (∃ w ∈ ws, w.1 ⊆ es) ∨ (∃ b ∈ later, b.1 ⊆ es)

def covers (ws : List Witness) : List Branch → Bool
  | [] => true
  | (es,x) :: later =>
    decide (x < 10 ∧ ∀ e ∈ choices x, LeadsTo ws later (e :: es)) && covers ws later

theorem covers_sound (M : Graph) (ws : List Witness)
    (real : ∀ w ∈ ws, Available M w.1 → TwoWalks M)
    (next : ∀ x, x < 10 → ∃ e ∈ choices x, InGraph M e) :
    ∀ bs, covers ws bs = true → ∀ b ∈ bs, Available M b.1 → TwoWalks M := by
  intro bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨es,x⟩ := b
    intro passed c hc available
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at passed
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨e, he, active⟩ := next x passed.1.1
      have more : Available M (e :: es) := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact active
        · exact available f hf
      rcases passed.1.2 e he with ⟨w, hw, sub⟩ | ⟨b, hb, sub⟩
      · exact real w hw (fun f hf => more f (sub hf))
      · exact ih passed.2 b hb (fun f hf => more f (sub hf))
    · exact ih passed.2 c hc available

def witnesses : List Witness :=
  [([(3,1)], [1, 8, 3], [4, 5, 0, 7, 2, 9]),
   ([(3,6)], [1, 8, 3, 6], [4, 5, 0, 7, 2, 9]),
   ([(3,8)], [1, 8, 3], [4, 5, 0, 7, 2, 9]),
   ([(5,1)], [1, 8, 3, 5], [4, 6, 0, 7, 2, 9]),
   ([(5,3)], [1, 8, 3, 5], [4, 6, 0, 7, 2, 9]),
   ([(5,8)], [1, 8, 3, 5], [4, 6, 0, 7, 2, 9]),
   ([(6,2)], [1, 8, 3, 5, 0], [4, 6, 2, 9]),
   ([(6,4)], [1, 2, 3, 5, 0], [4, 6]),
   ([(6,7)], [1, 8, 3, 5, 0], [4, 6, 7, 2, 9]),
   ([(6,9)], [1, 2, 3, 5, 0], [4, 6, 9]),
   ([(8,1)], [1, 8], [4, 5, 0, 7, 2, 3]),
   ([(8,6)], [1, 8, 6], [4, 5, 0, 7, 2, 3]),
   ([(0,2), (5,7)], [1, 8, 3, 5, 7], [4, 6, 0, 2, 9]),
   ([(0,3), (9,6)], [1, 2, 9, 6], [4, 5, 0, 3]),
   ([(0,3), (9,8)], [1, 2, 9, 8], [4, 5, 0, 3]),
   ([(0,4), (5,7)], [1, 2, 3, 5, 7], [4, 6, 0]),
   ([(0,5), (9,6)], [1, 2, 9, 6], [4, 5, 0]),
   ([(0,5), (9,8)], [1, 2, 9, 8], [4, 5, 0]),
   ([(0,6), (5,7)], [1, 2, 3, 5, 7], [4, 6, 0]),
   ([(0,8), (9,6)], [1, 2, 9, 6], [4, 5, 0, 8, 3]),
   ([(0,9), (5,7)], [1, 2, 3, 5, 7], [4, 6, 0, 9]),
   ([(2,0), (6,3)], [1, 2, 0], [4, 6, 3]),
   ([(2,0), (6,8)], [1, 2, 0], [4, 6, 8, 3]),
   ([(2,1), (6,3)], [1, 2], [4, 6, 3]),
   ([(2,1), (6,8)], [1, 2], [4, 6, 8, 3]),
   ([(2,4), (3,9)], [1, 8, 3, 9], [4, 5, 0, 7, 2]),
   ([(2,4), (5,9)], [1, 8, 3, 5, 9], [4, 6, 0, 7, 2]),
   ([(2,5), (6,3)], [1, 2, 5, 0], [4, 6, 3]),
   ([(2,5), (6,8)], [1, 2, 5, 0], [4, 6, 8, 3]),
   ([(2,6), (5,9)], [1, 2, 6], [4, 5, 9]),
   ([(2,6), (7,5)], [1, 2, 6], [4, 5, 0, 7]),
   ([(2,7), (6,3)], [1, 2, 7], [4, 6, 3]),
   ([(2,7), (6,8)], [1, 2, 7], [4, 6, 8, 3]),
   ([(2,8), (5,9)], [1, 2, 8], [4, 5, 9]),
   ([(2,8), (6,3)], [1, 2, 8], [4, 6, 3]),
   ([(3,0), (5,2)], [1, 8, 3, 0], [4, 5, 2, 9]),
   ([(3,0), (5,7)], [1, 8, 3, 0], [4, 5, 7, 2, 9]),
   ([(3,0), (6,5)], [1, 2, 3, 0], [4, 5, 6]),
   ([(3,2), (6,5)], [1, 2, 3], [4, 5, 6]),
   ([(3,2), (7,5)], [1, 2, 3], [4, 5, 0, 7]),
   ([(3,7), (5,2)], [1, 8, 3, 7], [4, 5, 2, 9]),
   ([(3,7), (6,5)], [1, 2, 3, 7], [4, 5, 6]),
   ([(3,9), (6,5)], [1, 2, 3, 9], [4, 5, 6]),
   ([(5,2), (7,0)], [1, 2, 3, 5], [4, 6, 0, 7]),
   ([(5,2), (7,4)], [1, 2, 3, 5], [4, 6, 0, 7]),
   ([(5,2), (7,6)], [1, 2, 3, 5], [4, 6, 0, 7]),
   ([(5,2), (7,9)], [1, 2, 3, 5], [4, 6, 0, 7, 9]),
   ([(5,2), (8,0)], [1, 8, 0], [4, 5, 2, 3]),
   ([(5,2), (8,7)], [1, 8, 7], [4, 5, 2, 3]),
   ([(5,4), (9,6)], [1, 2, 9, 6], [4, 5]),
   ([(5,4), (9,8)], [1, 2, 9, 8], [4, 5]),
   ([(5,7), (8,0)], [1, 8, 0], [4, 5, 7, 2, 3]),
   ([(6,3), (9,0)], [1, 2, 9, 0], [4, 6, 3]),
   ([(6,3), (9,1)], [1, 2, 9], [4, 6, 3]),
   ([(6,3), (9,2)], [1, 2, 9], [4, 6, 3]),
   ([(6,3), (9,5)], [1, 2, 9, 5, 0], [4, 6, 3]),
   ([(6,3), (9,7)], [1, 2, 9, 7], [4, 6, 3]),
   ([(6,3), (9,8)], [1, 2, 9, 8], [4, 6, 3]),
   ([(6,8), (8,4)], [1, 2, 3, 5, 0], [4, 6, 8]),
   ([(6,8), (8,9)], [1, 2, 3, 5, 0], [4, 6, 8, 9]),
   ([(6,8), (9,0)], [1, 2, 9, 0], [4, 6, 8, 3]),
   ([(6,8), (9,1)], [1, 2, 9], [4, 6, 8, 3]),
   ([(6,8), (9,2)], [1, 2, 9], [4, 6, 8, 3]),
   ([(6,8), (9,5)], [1, 2, 9, 5, 0], [4, 6, 8, 3]),
   ([(6,8), (9,7)], [1, 2, 9, 7], [4, 6, 8, 3]),
   ([(7,0), (9,8)], [1, 2, 9, 8], [4, 5, 0, 7]),
   ([(7,3), (9,6)], [1, 2, 9, 6], [4, 5, 0, 7, 3]),
   ([(7,3), (9,8)], [1, 2, 9, 8], [4, 5, 0, 7, 3]),
   ([(7,4), (9,8)], [1, 2, 9, 8], [4, 5, 0, 7]),
   ([(7,5), (9,8)], [1, 2, 9, 8], [4, 5, 0, 7]),
   ([(7,6), (9,8)], [1, 2, 9, 8], [4, 6, 0, 7]),
   ([(7,8), (9,6)], [1, 2, 9, 6], [4, 5, 0, 7, 8, 3]),
   ([(0,8), (3,7), (8,5)], [1, 2, 3, 7], [4, 5, 0, 8]),
   ([(3,2), (6,8), (8,5)], [1, 2, 3], [4, 5, 6, 8]),
   ([(3,9), (6,8), (8,5)], [1, 2, 3, 9], [4, 5, 6, 8]),
   ([(6,8), (7,8), (8,7)], [1, 2, 3, 5, 0], [4, 6, 8, 7]),
   ([(6,8), (7,9), (8,7)], [1, 2, 3, 5, 0], [4, 6, 8, 7, 9])]

def branches : List Branch :=
  [([], 6),
   ([(6,3)], 9),
   ([(9,6), (6,3)], 2),
   ([(2,4), (9,6), (6,3)], 5),
   ([(5,2), (2,4), (9,6), (6,3)], 7),
   ([(7,5), (5,2), (2,4), (9,6), (6,3)], 3),
   ([(5,7), (2,4), (9,6), (6,3)], 0),
   ([(2,6), (9,6), (6,3)], 5),
   ([(5,2), (2,6), (9,6), (6,3)], 7),
   ([(5,7), (2,6), (9,6), (6,3)], 0),
   ([(6,5)], 3),
   ([(6,8)], 9),
   ([(9,6), (6,8)], 5),
   ([(5,2), (9,6), (6,8)], 8),
   ([(8,5), (5,2), (9,6), (6,8)], 3),
   ([(5,7), (9,6), (6,8)], 0),
   ([(5,9), (9,6), (6,8)], 2),
   ([(9,8), (6,8)], 7),
   ([(7,8), (9,8), (6,8)], 8),
   ([(8,0), (7,8), (9,8), (6,8)], 5),
   ([(5,9), (8,0), (7,8), (9,8), (6,8)], 2),
   ([(8,5), (7,8), (9,8), (6,8)], 3),
   ([(3,0), (8,5), (7,8), (9,8), (6,8)], 5),
   ([(5,9), (3,0), (8,5), (7,8), (9,8), (6,8)], 2),
   ([(3,7), (8,5), (7,8), (9,8), (6,8)], 5),
   ([(5,7), (3,7), (8,5), (7,8), (9,8), (6,8)], 0),
   ([(5,9), (3,7), (8,5), (7,8), (9,8), (6,8)], 2),
   ([(7,9), (9,8), (6,8)], 5),
   ([(5,7), (7,9), (9,8), (6,8)], 8),
   ([(8,5), (5,7), (7,9), (9,8), (6,8)], 3),
   ([(3,7), (8,5), (5,7), (7,9), (9,8), (6,8)], 0),
   ([(5,9), (7,9), (9,8), (6,8)], 2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 512 in
theorem witnesses_valid : ∀ w ∈ witnesses, Valid w := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem branches_cover : covers witnesses branches = true := by decide

end PEqualNP.Outside.L_lib_28735

open PEqualNP.Outside.L_lib_28735

theorem PEqualNP.Outside.L_lib_28735 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 5], [5, 6], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  change TwoWalks M
  have extendsBase (x : ℕ) (hx : x < 10) : ∀ y ∈ base.getD x [], InGraph M (x,y) :=
    (hM x hx).1
  have next (x : ℕ) (hx : x < 10) : ∃ e ∈ choices x, InGraph M e :=
    hasChoice M x hx (hM x hx).2.1 (hM x hx).2.2
  exact covers_sound M witnesses (fun w hw => realize M extendsBase w (witnesses_valid w hw))
    next branches branches_cover ([], 6) (by decide) (by simp [Available])
