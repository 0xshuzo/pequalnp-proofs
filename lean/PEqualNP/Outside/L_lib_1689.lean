import Mathlib

namespace PEqualNP.Outside.L_lib_1689_aux

open Finset

abbrev Color := Fin 3

section Affine

variable {I : Type} [DecidableEq I]

def bump (x : I → Color) (i : I) : I → Color :=
  Function.update x i (x i + 1)

def proper (c : (I → Color) → Color) : Prop :=
  ∀ x i, c x ≠ c (bump x i)

private theorem mod_three : ∀ a : Color, a + 1 + 1 + 1 = a := by decide

private theorem mod_choices : ∀ a b : Color, b = a ∨ b = a + 1 ∨ b = a + 1 + 1 := by decide

private theorem triangle_slope :
    ∀ a b c : Color, a ≠ b → b ≠ c → c ≠ a → b - a = c - b := by
  decide

private theorem grid_slope :
    ∀ a b c d e f : Color,
      a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      a ≠ d → b ≠ e → c ≠ f → b - a = e - d := by
  decide

private theorem bump_cycle (x : I → Color) (i : I) :
    bump (bump (bump x i) i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [bump, mod_three]
  · simp [bump, Function.update_of_ne h]

private theorem bump_commute (x : I → Color) {i j : I} (hne : i ≠ j) :
    bump (bump x j) i = bump (bump x i) j := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [bump, Function.update_of_ne hne]
  · by_cases hj : k = j
    · subst k
      simp [bump, Function.update_of_ne hne.symm]
    · simp [bump, Function.update_of_ne hi, Function.update_of_ne hj]

def gradient (c : (I → Color) → Color) (x : I → Color) (i : I) : Color :=
  c (bump x i) - c x

private theorem gradient_bump {c : (I → Color) → Color} (hc : proper c)
    (x : I → Color) (i j : I) : gradient c (bump x j) i = gradient c x i := by
  by_cases h : i = j
  · subst j
    exact (triangle_slope _ _ _ (hc x i) (hc (bump x i) i)
      (by simpa [bump_cycle] using hc (bump (bump x i) i) i)).symm
  · let y := bump x j
    have hy : bump y i = bump (bump x i) j := bump_commute x h
    have hy' : bump (bump y i) i = bump (bump (bump x i) i) j := by
      rw [hy, bump_commute _ h]
    have hd (u : I → Color) : c (bump (bump u i) i) ≠ c u := by
      simpa [bump_cycle] using hc (bump (bump u i) i) i
    exact (grid_slope (c x) (c (bump x i)) (c (bump (bump x i) i))
      (c y) (c (bump y i)) (c (bump (bump y i) i))
      (hc x i) (hc (bump x i) i) (hd x) (hc y i) (hc (bump y i) i) (hd y)
      (hc x j) (by rw [hy]; exact hc _ _) (by rw [hy']; exact hc _ _)).symm

variable [Fintype I]

private theorem bump_invariant {A : Type} (f : (I → Color) → A)
    (h : ∀ x i, f (bump x i) = f x) (x y : I → Color) : f x = f y := by
  have upd (s : I → Color) (i : I) (a : Color) : f (Function.update s i a) = f s := by
    rcases mod_choices (s i) a with rfl | rfl | rfl
    · rw [Function.update_eq_self]
    · exact h s i
    · have eq : Function.update s i (s i + 1 + 1) = bump (bump s i) i := by
        funext j
        by_cases he : j = i
        · subst j
          simp [bump]
        · simp [bump, Function.update_of_ne he]
      rw [eq, h, h]
  let state (S : Finset I) (i : I) := if i ∈ S then x i else y i
  have H (S : Finset I) : f (state S) = f y := by
    induction S using Finset.induction_on with
    | empty => simp [state]
    | @insert i S _ ih =>
      have eq : state (insert i S) = Function.update (state S) i (x i) := by
        funext j
        by_cases he : j = i
        · subst j
          simp [state]
        · simp [state, he]
      rw [eq, upd, ih]
  simpa [state] using H univ

def dot (s x : I → Color) : Color :=
  ∑ j, s j * x j

private theorem dot_bump (s x : I → Color) (i : I) :
    dot s (bump x i) = dot s x + s i := by
  have h : ∑ j ∈ univ.erase i, (s j * bump x i j) = ∑ j ∈ univ.erase i, (s j * x j) := by
    apply sum_congr rfl
    intro j hj
    simp [bump, Function.update_of_ne (mem_erase.mp hj).1]
  calc
    _ = s i * bump x i i + ∑ j ∈ univ.erase i, (s j * bump x i j) :=
      (add_sum_erase _ _ (mem_univ i)).symm
    _ = (s i * x i + ∑ j ∈ univ.erase i, (s j * x j)) + s i := by
      rw [h]
      simp only [bump, Function.update_self, mul_add, mul_one]
      ac_rfl
    _ = _ := congrArg (fun z : Color => z + s i)
      (add_sum_erase univ (fun j => s j * x j) (mem_univ i))

theorem affine_of_proper {c : (I → Color) → Color} (hc : proper c)
    (hzero : c (fun _ => 0) = 0) (x : I → Color) :
    c x = dot (gradient c (fun _ => 0)) x := by
  let s := gradient c (fun _ => 0)
  have hs (z : I → Color) (i : I) : gradient c z i = s i :=
    bump_invariant (fun z => gradient c z i) (fun y j => gradient_bump hc y i j) z _
  have hres (z : I → Color) (i : I) :
      c (bump z i) - dot s (bump z i) = c z - dot s z := by
    have hstep : c (bump z i) = s i + c z := sub_eq_iff_eq_add.mp (hs z i)
    rw [hstep, dot_bump, add_comm (s i), add_sub_add_right_eq_sub]
  have h := bump_invariant (fun z => c z - dot s z) hres x (fun _ => 0)
  have h' : c x - dot s x = 0 := by simpa [hzero, dot] using h
  exact sub_eq_zero.mp h'

theorem dot_proper (s : I → Color) (hs : ∀ i, s i ≠ 0) : proper (dot s) := by
  intro x i he
  rw [dot_bump] at he
  exact hs i (by simpa using he.symm)

def spot (i : I) (a : Color) (z : I) : Color :=
  if z = i then a else 0

noncomputable def triple (i j k : I) (z : I) : Color :=
  letI : Decidable (z = i ∨ z = j) := Classical.propDecidable _
  if z = i ∨ z = j then 1 else if z = k then 2 else 0

omit [Fintype I] in
theorem slope_spot {c : (I → Color) → Color} (hc : c (fun _ => 0) = 0) (i : I) :
    gradient c (fun _ => 0) i = c (spot i 1) := by
  have how : bump (fun _ => 0) i = spot i 1 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [bump, spot]
    · simp [bump, spot, h]
  simp [gradient, how, hc]

theorem dot_spot (s : I → Color) (i : I) (a : Color) :
    dot s (spot i a) = s i * a := by
  calc
    _ = s i * spot i a i := by
      apply sum_eq_single_of_mem i (mem_univ _)
      intro j _ h
      simp [spot, h]
    _ = _ := by simp [spot]

theorem dot_triple (s : I → Color) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dot s (triple i j k) = s i + s j + 2 * s k := by
  have eq : triple i j k = fun z => spot i 1 z + spot j 1 z + spot k 2 z := by
    funext z
    by_cases hi : z = i
    · subst z
      simp [triple, spot, hij, hik]
    · by_cases hj : z = j
      · subst z
        simp [triple, spot, hi, hjk]
      · by_cases hk : z = k
        · subst z
          simp [triple, spot, hi, hj]
        · simp [triple, spot, hi, hj, hk]
  rw [eq]
  have h : dot s (fun z => spot i 1 z + spot j 1 z + spot k 2 z) =
      dot s (spot i 1) + dot s (spot j 1) + dot s (spot k 2) := by
    simp [dot, mul_add, sum_add_distrib]
  rw [h, dot_spot, dot_spot, dot_spot, mul_one, mul_one, mul_comm (s k)]

end Affine

theorem step_modes :
    ∀ a b d : Color, a ≠ 0 → b ≠ 0 → d ≠ 0 →
      (a + b + 2*d = 2 ↔ (b = 2 ∧ d = a) ∨ (b = 1 ∧ a = 2 ∧ d = 1)) := by
  decide

private def rank (a : Color) : ℕ := if a = 1 then 1 else 0

theorem exactly_one_step {n : ℕ} (state : Fin (n + 1) → Color) (edges : Fin n → Color)
    (start : state 0 = 2) (finish : state (Fin.last n) = 1)
    (moves : ∀ i, (edges i = 2 ∧ state i.succ = state i.castSucc) ∨
      (edges i = 1 ∧ state i.castSucc = 2 ∧ state i.succ = 1)) :
    ∃! i, edges i = 1 := by
  have rise : ∀ i : Fin n, rank (state i.castSucc) ≤ rank (state i.succ) := by
    intro i
    rcases moves i with ⟨_, eq⟩ | ⟨_, h₁, h₂⟩
    · rw [eq]
    · simp [rank, h₁, h₂]
  have mono : Monotone (fun i => rank (state i)) := Fin.monotone_iff_le_succ.mpr rise
  have exist : ∃ i, edges i = 1 := by
    by_contra h
    have closed : ∀ i, state i = 2 := by
      intro i
      induction i using Fin.induction with
      | zero => exact start
      | succ i ih =>
        rcases moves i with ⟨_, hSame⟩ | ⟨hEdge, _⟩
        · exact hSame.trans ih
        · exact (h ⟨i, hEdge⟩).elim
    have hFinish := closed (Fin.last n)
    rw [finish] at hFinish
    exact (by decide : (1 : Color) ≠ 2) hFinish
  obtain ⟨i, hi⟩ := exist
  refine ⟨i, hi, ?_⟩
  intro j hj
  have impossible (i j : Fin n) (hi : edges i = 1) (hj : edges j = 1) (hlt : i < j) : False := by
    have first : state i.succ = 1 := by
      rcases moves i with ⟨h₂, _⟩ | ⟨_, _, h₁⟩
      · exact ((by decide : (1 : Color) ≠ 2) (hi.symm.trans h₂)).elim
      · exact h₁
    have second : state j.castSucc = 2 := by
      rcases moves j with ⟨h₂, _⟩ | ⟨_, h₁, _⟩
      · exact ((by decide : (1 : Color) ≠ 2) (hj.symm.trans h₂)).elim
      · exact h₁
    have hOrder : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hlt
    have hm := mono hOrder
    simp [rank, first, second] at hm
  apply le_antisymm
  · exact le_of_not_gt (impossible i j hi hj)
  · exact le_of_not_gt (impossible j i hj hi)

abbrev Coord (n : ℕ) := (Fin n × Fin n) ⊕ ((Fin n × Fin (n + 1)) ⊕ (Fin n × Fin (n + 1)))

def edge {n : ℕ} (i j : Fin n) : Coord n := Sum.inl (i, j)

def row {n : ℕ} (i : Fin n) (t : Fin (n + 1)) : Coord n := Sum.inr (Sum.inl (i, t))

def col {n : ℕ} (j : Fin n) (t : Fin (n + 1)) : Coord n := Sum.inr (Sum.inr (j, t))

private theorem row_distinct {n : ℕ} (i j : Fin n) :
    row i j.castSucc ≠ row i j.succ := by
  intro h
  have he : j.castSucc = j.succ := by simpa [row] using h
  have hv := congrArg Fin.val he
  change j.val = j.val + 1 at hv
  omega

private theorem col_distinct {n : ℕ} (i j : Fin n) :
    col j i.castSucc ≠ col j i.succ := by
  intro h
  have he : i.castSucc = i.succ := by simpa [col] using h
  have hv := congrArg Fin.val he
  change i.val = i.val + 1 at hv
  omega

private def coloring {n : ℕ} [DecidableEq (Coord n)] (E : Fin n → Fin n → Bool)
    (c : (Coord n → Color) → Color) : Prop :=
  c (fun _ => 0) = 0 ∧ proper c ∧
  (∀ i j, c (spot (edge i j) 1) = 1 → E i j = true) ∧
  (∀ i, c (spot (row i 0) 1) = 2 ∧ c (spot (row i (Fin.last n)) 1) = 1 ∧
    c (spot (col i 0) 1) = 2 ∧ c (spot (col i (Fin.last n)) 1) = 1) ∧
  (∀ i j, c (triple (row i j.castSucc) (edge i j) (row i j.succ)) = 2 ∧
    c (triple (col j i.castSucc) (edge i j) (col j i.succ)) = 2)

private def slopes {n : ℕ} [DecidableEq (Coord n)] (c : (Coord n → Color) → Color) :
    Coord n → Color :=
  gradient c (fun _ => 0)

private theorem slopes_nonzero {n : ℕ} [DecidableEq (Coord n)]
    {E : Fin n → Fin n → Bool} {c : (Coord n → Color) → Color} (hc : coloring E c)
    (coord : Coord n) : slopes c coord ≠ 0 := by
  have h := (hc.2.1 (fun _ => 0) coord).symm
  simpa [slopes, gradient, hc.1] using h

private theorem row_moves {n : ℕ} [DecidableEq (Coord n)] {E : Fin n → Fin n → Bool}
    {c : (Coord n → Color) → Color} (hc : coloring E c) (i j : Fin n) :
    (slopes c (edge i j) = 2 ∧ slopes c (row i j.succ) = slopes c (row i j.castSucc)) ∨
      (slopes c (edge i j) = 1 ∧ slopes c (row i j.castSucc) = 2 ∧ slopes c (row i j.succ) = 1) := by
  apply (step_modes _ _ _ (slopes_nonzero hc _) (slopes_nonzero hc _) (slopes_nonzero hc _)).mp
  have h := (hc.2.2.2.2 i j).1
  rw [affine_of_proper hc.2.1 hc.1, dot_triple (hij := by simp [row, edge])
    (hik := row_distinct i j) (hjk := by simp [edge, row])] at h
  exact h

private theorem col_moves {n : ℕ} [DecidableEq (Coord n)] {E : Fin n → Fin n → Bool}
    {c : (Coord n → Color) → Color} (hc : coloring E c) (i j : Fin n) :
    (slopes c (edge i j) = 2 ∧ slopes c (col j i.succ) = slopes c (col j i.castSucc)) ∨
      (slopes c (edge i j) = 1 ∧ slopes c (col j i.castSucc) = 2 ∧ slopes c (col j i.succ) = 1) := by
  apply (step_modes _ _ _ (slopes_nonzero hc _) (slopes_nonzero hc _) (slopes_nonzero hc _)).mp
  have h := (hc.2.2.2.2 i j).2
  rw [affine_of_proper hc.2.1 hc.1, dot_triple (hij := by simp [col, edge])
    (hik := col_distinct i j) (hjk := by simp [edge, col])] at h
  exact h

private theorem matching_of_coloring {n : ℕ} [DecidableEq (Coord n)] {E : Fin n → Fin n → Bool}
    {c : (Coord n → Color) → Color} (hc : coloring E c) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, E i (π i) = true) ∧
      ∀ i j, c (spot (edge i j) 1) = 1 ↔ π i = j := by
  have rowChoice (i : Fin n) : ∃! j, slopes c (edge i j) = 1 := by
    apply exactly_one_step (fun t => slopes c (row i t)) (fun j => slopes c (edge i j))
    · exact (slope_spot hc.1 _).trans (hc.2.2.2.1 i).1
    · exact (slope_spot hc.1 _).trans (hc.2.2.2.1 i).2.1
    · exact row_moves hc i
  have colChoice (j : Fin n) : ∃! i, slopes c (edge i j) = 1 := by
    apply exactly_one_step (fun t => slopes c (col j t)) (fun i => slopes c (edge i j))
    · exact (slope_spot hc.1 _).trans (hc.2.2.2.1 j).2.2.1
    · exact (slope_spot hc.1 _).trans (hc.2.2.2.1 j).2.2.2
    · exact fun i => col_moves hc i j
  choose f hf using rowChoice
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨u, _, unique⟩ := colChoice (f i)
    exact (unique i (hf i).1).trans (unique j (eq ▸ (hf j).1)).symm
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨i, h, _⟩ := colChoice j
    exact ⟨i, ((hf i).2 j h).symm⟩
  let π := Equiv.ofBijective f ⟨inj, surj⟩
  refine ⟨π, ?_, ?_⟩
  · intro i
    apply hc.2.2.1
    exact (slope_spot hc.1 _).symm.trans (hf i).1
  · intro i j
    change c (spot (edge i j) 1) = 1 ↔ f i = j
    rw [← slope_spot hc.1]
    exact ⟨fun h => ((hf i).2 j h).symm, fun h => h ▸ (hf i).1⟩

private def before {n : ℕ} (i : Fin n) (t : Fin (n + 1)) : Color :=
  if i.val < t.val then 1 else 2

private theorem before_eq {n : ℕ} (i j : Fin n) :
    before i j.castSucc + (if i = j then 1 else 2) + 2 * before i j.succ = 2 := by
  by_cases h : i = j
  · subst j
    simp [before]
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    have hh : i.val < j.val + 1 ↔ i.val < j.val := by omega
    by_cases hl : i.val < j.val
    · simp [before, h, hh, hl]
    · simp [before, h, hh, hl]

private def matchingSlopes {n : ℕ} (π : Equiv.Perm (Fin n)) : Coord n → Color
  | Sum.inl (i, j) => if π i = j then 1 else 2
  | Sum.inr (Sum.inl (i, t)) => before (π i) t
  | Sum.inr (Sum.inr (j, t)) => before (π.symm j) t

private theorem matchingSlopes_nonzero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ i, matchingSlopes π i ≠ 0 := by
  rintro (⟨i, j⟩ | ⟨i, t⟩ | ⟨j, t⟩)
  all_goals simp only [matchingSlopes, before]; split <;> decide

private theorem matching_coloring {n : ℕ} [DecidableEq (Coord n)]
    {E : Fin n → Fin n → Bool} (π : Equiv.Perm (Fin n)) (hπ : ∀ i, E i (π i) = true) :
    coloring E (dot (matchingSlopes π)) := by
  refine ⟨by simp [dot], dot_proper _ (matchingSlopes_nonzero π), ?_, ?_, ?_⟩
  · intro i j h
    rw [dot_spot, mul_one] at h
    by_cases he : π i = j
    · exact he ▸ hπ i
    · simp [matchingSlopes, edge, he] at h
  · intro i
    simp [dot_spot, row, col, matchingSlopes, before, (π i).isLt, (π.symm i).isLt]
  · intro i j
    constructor
    · rw [dot_triple (hij := by simp [row, edge]) (hik := row_distinct i j) (hjk := by simp [edge, row])]
      exact before_eq (π i) j
    · rw [dot_triple (hij := by simp [col, edge]) (hik := col_distinct i j) (hjk := by simp [edge, col])]
      have eq : π i = j ↔ π.symm j = i := by
        constructor
        · intro h
          simp [← h]
        · intro h
          simp [← h]
      simpa [matchingSlopes, col, edge, eq] using before_eq (π.symm j) i

private theorem matching_selected {n : ℕ} [DecidableEq (Coord n)] (π : Equiv.Perm (Fin n))
    (i j : Fin n) :
    dot (matchingSlopes π) (spot (edge i j) 1) = 1 ↔ π i = j := by
  by_cases h : π i = j <;> simp [dot_spot, matchingSlopes, edge, h]

private theorem same_trajectory {n : ℕ} (x y : Fin (n + 1) → Color) (edgeCode : Fin n → Color)
    (start : x 0 = y 0)
    (movesX : ∀ i, (edgeCode i = 2 ∧ x i.succ = x i.castSucc) ∨
      (edgeCode i = 1 ∧ x i.castSucc = 2 ∧ x i.succ = 1))
    (movesY : ∀ i, (edgeCode i = 2 ∧ y i.succ = y i.castSucc) ∨
      (edgeCode i = 1 ∧ y i.castSucc = 2 ∧ y i.succ = 1)) :
    ∀ i, x i = y i := by
  intro i
  induction i using Fin.induction with
  | zero => exact start
  | succ i ih =>
    rcases movesX i with ⟨hX, eqX⟩ | ⟨hX, _, eqX⟩ <;>
      rcases movesY i with ⟨hY, eqY⟩ | ⟨hY, _, eqY⟩
    · exact eqX.trans (ih.trans eqY.symm)
    · exact ((by decide : (2 : Color) ≠ 1) (hX.symm.trans hY)).elim
    · exact ((by decide : (1 : Color) ≠ 2) (hX.symm.trans hY)).elim
    · exact eqX.trans eqY.symm

private theorem coloring_eq_of_selected {n : ℕ} [DecidableEq (Coord n)]
    {E : Fin n → Fin n → Bool} {c d : (Coord n → Color) → Color}
    (hc : coloring E c) (hd : coloring E d)
    (hsel : ∀ i j, c (spot (edge i j) 1) = 1 ↔ d (spot (edge i j) 1) = 1) :
    c = d := by
  have color_eq : ∀ a b : Color, a ≠ 0 → b ≠ 0 → (a = 1 ↔ b = 1) → a = b := by decide
  have hEdges (i j : Fin n) : slopes c (edge i j) = slopes d (edge i j) := by
    apply color_eq _ _ (slopes_nonzero hc _) (slopes_nonzero hd _)
    rw [slopes, slopes, slope_spot hc.1, slope_spot hd.1]
    exact hsel i j
  have hRows (i : Fin n) (t : Fin (n + 1)) : slopes c (row i t) = slopes d (row i t) := by
    apply same_trajectory _ _ (fun j => slopes c (edge i j)) _ (row_moves hc i) _ t
    · have eqC := (slope_spot hc.1 _).trans (hc.2.2.2.1 i).1
      have eqD := (slope_spot hd.1 _).trans (hd.2.2.2.1 i).1
      exact eqC.trans eqD.symm
    · intro j
      rw [hEdges]
      exact row_moves hd i j
  have hCols (j : Fin n) (t : Fin (n + 1)) : slopes c (col j t) = slopes d (col j t) := by
    apply same_trajectory _ _ (fun i => slopes c (edge i j)) _ (fun i => col_moves hc i j) _ t
    · have eqC := (slope_spot hc.1 _).trans (hc.2.2.2.1 j).2.2.1
      have eqD := (slope_spot hd.1 _).trans (hd.2.2.2.1 j).2.2.1
      exact eqC.trans eqD.symm
    · intro i
      rw [hEdges]
      exact col_moves hd i j
  have hs : slopes c = slopes d := by
    funext coord
    rcases coord with ⟨i, j⟩ | ⟨i, t⟩ | ⟨j, t⟩
    · exact hEdges i j
    · exact hRows i t
    · exact hCols j t
  funext x
  calc
    c x = dot (slopes c) x := affine_of_proper hc.2.1 hc.1 x
    _ = dot (slopes d) x := by rw [hs]
    _ = d x := (affine_of_proper hd.2.1 hd.1 x).symm

theorem correspondence {n : ℕ} [DecidableEq (Coord n)] (E : Fin n → Fin n → Bool) :
    ∃ F : {π : Equiv.Perm (Fin n) // ∀ i, E i (π i) = true} ≃
      {c : (Coord n → Color) → Color // coloring E c},
      ∀ u i j, (F u).val (spot (edge i j) 1) = 1 ↔ u.val i = j := by
  classical
  let fit (p : {π : Equiv.Perm (Fin n) // ∀ i, E i (π i) = true}) :
      {c : (Coord n → Color) → Color // coloring E c} :=
    ⟨dot (matchingSlopes p.val), matching_coloring p.val p.property⟩
  let matching (c : {c : (Coord n → Color) → Color // coloring E c}) :
      {π : Equiv.Perm (Fin n) // ∀ i, E i (π i) = true} :=
    ⟨Classical.choose (matching_of_coloring c.property), (Classical.choose_spec (matching_of_coloring c.property)).1⟩
  have selected (c) (i j) :
      c.val (spot (edge i j) 1) = 1 ↔ (matching c).val i = j :=
    (Classical.choose_spec (matching_of_coloring c.property)).2 i j
  refine ⟨⟨fit, matching, ?_, ?_⟩, fun π i j => matching_selected π.val i j⟩
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact (selected (fit p) i (p.val i)).mp ((matching_selected p.val i (p.val i)).mpr rfl)
  · intro c
    apply Subtype.ext
    apply coloring_eq_of_selected (fit (matching c)).property c.property
    intro i j
    exact (matching_selected (matching c).val i j).trans (selected c i j).symm

end PEqualNP.Outside.L_lib_1689_aux

theorem PEqualNP.Outside.L_lib_1689 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat) (E : Fin n → Fin n → Bool),
    let I := (Fin n × Fin n) ⊕ ((Fin n × Fin (n+1)) ⊕ (Fin n × Fin (n+1)))
    let edge := fun (i j : Fin n) => (Sum.inl (i,j) : I)
    let row := fun (i : Fin n) (t : Fin (n+1)) => (Sum.inr (Sum.inl (i,t)) : I)
    let col := fun (j : Fin n) (t : Fin (n+1)) => (Sum.inr (Sum.inr (j,t)) : I)
    let unit := fun (a z : I) => if z = a then (1 : Fin 3) else 0
    let triple := fun (a b c z : I) =>
      if z = a ∨ z = b then (1 : Fin 3) else if z = c then 2 else 0
    let fits := fun (c : (I → Fin 3) → Fin 3) =>
      c (fun _ => 0) = 0 ∧ (∀ x j, c x ≠ c (Function.update x j (x j+1))) ∧
      (∀ i j, c (unit (edge i j)) = 1 → E i j = true) ∧
      (∀ i, c (unit (row i 0)) = 2 ∧ c (unit (row i (Fin.last n))) = 1 ∧
            c (unit (col i 0)) = 2 ∧ c (unit (col i (Fin.last n))) = 1) ∧
      (∀ i j, c (triple (row i j.castSucc) (edge i j) (row i j.succ)) = 2 ∧
              c (triple (col j i.castSucc) (edge i j) (col j i.succ)) = 2)
    ∃ F : {π : Equiv.Perm (Fin n) // ∀ i, E i (π i) = true} ≃
          {c : (I → Fin 3) → Fin 3 // fits c},
      ∀ u i j, (F u).val (unit (edge i j)) = 1 ↔ u.val i = j := by
  dsimp only
  intro n E
  exact @PEqualNP.Outside.L_lib_1689_aux.correspondence n (fun x y => Classical.propDecidable (x = y)) E
