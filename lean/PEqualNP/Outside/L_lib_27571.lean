import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27571

def E0 : List (ℕ × ℕ) :=
  [(0, 3), (0, 10), (0, 30), (0, 31), (1, 9), (1, 14), (1, 22), (1, 35), (2, 12), (2, 14), (2, 20), (2, 32), (3, 32), (3, 38), (3, 39), (4, 8), (4, 9), (4, 22), (4, 44), (5, 20), (5, 32), (5, 37), (5, 39), (6, 12), (6, 14), (6, 22), (6, 28), (7, 13), (7, 17), (7, 33), (8, 38), (8, 39), (8, 42), (9, 17), (9, 42), (10, 33), (10, 38), (11, 12), (11, 28), (11, 40), (11, 43), (12, 31), (13, 18), (13, 19), (13, 35), (14, 16), (15, 21), (15, 24), (15, 37), (15, 41), (16, 18), (16, 20), (16, 29), (16, 35), (17, 25), (17, 35), (18, 27), (18, 45), (19, 29), (19, 33), (19, 45), (20, 27), (21, 27), (21, 34), (21, 45), (22, 41), (23, 33), (23, 34), (23, 45), (24, 28), (24, 34), (24, 40), (25, 33), (25, 42), (26, 33), (26, 40), (26, 43), (27, 37), (28, 29), (28, 41), (30, 33), (30, 43), (31, 32), (31, 43), (33, 36), (33, 46), (34, 36), (36, 40), (37, 44), (38, 46), (39, 44), (41, 44), (42, 46)]

def hasEdge (u v : ℕ) : Bool :=
  E0.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

lemma hasEdge_symm {u v : ℕ} (h : hasEdge u v = true) : hasEdge v u = true := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma ne_of_hasEdge {col : ℕ → Fin 3} (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2)
    {u v : ℕ} (h : hasEdge u v = true) : col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcol e he
  · exact (hcol e he).symm

def layerList : List (List ℕ) :=
  [ [5, 37, 44, 41, 22, 6, 14, 2, 20],
    [27, 39, 15, 4, 28, 1, 12, 16, 32],
    [3, 21, 8, 24, 9, 11, 35, 31, 18],
    [45, 38, 34, 42, 40, 17, 43, 13, 0],
    [10, 23, 46, 36, 25, 26, 7, 30, 19] ]

def L (r : ℕ) (i : Fin 9) : ℕ :=
  (layerList.getD r []).getD i.val 0

lemma cyc_edges : ∀ i : Fin 9, hasEdge (L 0 i) (L 0 (i + 1)) = true := by decide

lemma up_left_edges : ∀ r : Fin 4, ∀ i : Fin 9,
    hasEdge (L r.val i) (L (r.val + 1) (i - 1)) = true := by decide

lemma up_right_edges : ∀ r : Fin 4, ∀ i : Fin 9,
    hasEdge (L r.val i) (L (r.val + 1) (i + 1)) = true := by decide

lemma apex_edges : ∀ i : Fin 9, hasEdge (L 4 i) 33 = true := by decide

def w (a b : Fin 3) : ℤ :=
  if b = a + 1 then 1 else if a = b + 1 then -1 else 0

lemma w_antisymm (a b : Fin 3) : w b a = - w a b := by
  revert a b; decide

lemma w_odd {a b : Fin 3} (h : a ≠ b) : w a b % 2 = 1 := by
  revert a b h; decide

lemma w_four_cycle {a b c d : Fin 3} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    w a b + w b c + w c d + w d a = 0 := by
  revert a b c d h1 h2 h3 h4; decide

def step (col : ℕ → Fin 3) (u v : ℕ) : ℤ := w (col u) (col v)

lemma step_antisymm (col : ℕ → Fin 3) (u v : ℕ) : step col v u = - step col u v :=
  w_antisymm (col u) (col v)

lemma four_cycle_eq (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2)
    {a b c d : ℕ} (hab : hasEdge a b = true) (hbc : hasEdge b c = true)
    (had : hasEdge a d = true) (hdc : hasEdge d c = true) :
    step col a b + step col b c = step col a d + step col d c := by
  have h1 := ne_of_hasEdge hcol hab
  have h2 := ne_of_hasEdge hcol hbc
  have h3 := ne_of_hasEdge hcol hdc
  have h4 := ne_of_hasEdge hcol had
  have h0 := w_four_cycle h1 h2 h3.symm h4.symm
  simp only [step]
  rw [w_antisymm (col d) (col c), w_antisymm (col a) (col d)] at h0
  omega

def Wcyc (col : ℕ → Fin 3) : ℤ :=
  ∑ i : Fin 9, step col (L 0 i) (L 0 (i + 1))

def Wpair (col : ℕ → Fin 3) (r : ℕ) : ℤ :=
  ∑ i : Fin 9, (step col (L r (i - 1)) (L (r + 1) i) +
                step col (L (r + 1) i) (L r (i + 1)))

lemma Wpair_zero (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) :
    2 * Wcyc col = Wpair col 0 := by
  have hterm : ∀ i : Fin 9,
      step col (L 0 (i - 1)) (L 0 i) + step col (L 0 i) (L 0 (i + 1)) =
      step col (L 0 (i - 1)) (L 1 i) + step col (L 1 i) (L 0 (i + 1)) := by
    intro i
    have h1 := cyc_edges (i - 1)
    rw [sub_add_cancel] at h1
    have h2 := cyc_edges i
    have h3 := up_right_edges 0 (i - 1)
    rw [sub_add_cancel] at h3
    have h4 := hasEdge_symm (up_left_edges 0 (i + 1))
    rw [add_sub_cancel_right] at h4
    exact four_cycle_eq col hcol h1 h2 h3 h4
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
  have hlhs : (∑ i : Fin 9, (step col (L 0 (i - 1)) (L 0 i) + step col (L 0 i) (L 0 (i + 1)))) =
      2 * Wcyc col := by
    rw [Finset.sum_add_distrib]
    have hshift : (∑ i : Fin 9, step col (L 0 (i - 1)) (L 0 i)) = Wcyc col := by
      unfold Wcyc
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 9))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [add_sub_cancel_right]
    rw [hshift]
    unfold Wcyc
    omega
  rw [hlhs] at hsum
  exact hsum

lemma Wpair_succ (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (r : Fin 3) :
    Wpair col r.val = Wpair col (r.val + 1) := by
  have hterm : ∀ i : Fin 9,
      step col (L (r.val + 1) (i - 1)) (L r.val i) +
      step col (L r.val i) (L (r.val + 1) (i + 1)) =
      step col (L (r.val + 1) (i - 1)) (L (r.val + 2) i) +
      step col (L (r.val + 2) i) (L (r.val + 1) (i + 1)) := by
    intro i
    have h1 := hasEdge_symm (up_left_edges ⟨r.val, by omega⟩ i)
    have h2 := up_right_edges ⟨r.val, by omega⟩ i
    have h3 := up_right_edges ⟨r.val + 1, by omega⟩ (i - 1)
    rw [sub_add_cancel] at h3
    have h4 := hasEdge_symm (up_left_edges ⟨r.val + 1, by omega⟩ (i + 1))
    rw [add_sub_cancel_right] at h4
    exact four_cycle_eq col hcol h1 h2 h3 h4
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
  have hlhs : (∑ i : Fin 9, (step col (L (r.val + 1) (i - 1)) (L r.val i) +
      step col (L r.val i) (L (r.val + 1) (i + 1)))) = Wpair col r.val := by
    rw [Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin 9, step col (L (r.val + 1) (i - 1)) (L r.val i)) =
        ∑ i : Fin 9, step col (L (r.val + 1) i) (L r.val (i + 1)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 9))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [add_sub_cancel_right]
    have hs2 : (∑ i : Fin 9, step col (L r.val i) (L (r.val + 1) (i + 1))) =
        ∑ i : Fin 9, step col (L r.val (i - 1)) (L (r.val + 1) i) := by
      rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin 9))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [sub_add_cancel]
    rw [hs1, hs2, add_comm]
    unfold Wpair
    rw [Finset.sum_add_distrib]
  rw [hlhs] at hsum
  exact hsum

lemma Wpair_three (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) :
    Wpair col 3 = 0 := by
  have hterm : ∀ i : Fin 9,
      step col (L 4 (i - 1)) (L 3 i) + step col (L 3 i) (L 4 (i + 1)) =
      step col (L 4 (i - 1)) 33 + step col 33 (L 4 (i + 1)) := by
    intro i
    have h1 := hasEdge_symm (up_left_edges 3 i)
    have h2 := up_right_edges 3 i
    have h3 := apex_edges (i - 1)
    have h4 := hasEdge_symm (apex_edges (i + 1))
    exact four_cycle_eq col hcol h1 h2 h3 h4
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
  have hrhs : (∑ i : Fin 9, (step col (L 4 (i - 1)) 33 + step col 33 (L 4 (i + 1)))) = 0 := by
    rw [Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin 9, step col (L 4 (i - 1)) 33) =
        - ∑ i : Fin 9, step col 33 (L 4 i) := by
      simp_rw [step_antisymm col 33, Finset.sum_neg_distrib]
      congr 1
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 9))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [add_sub_cancel_right]
    have hs2 : (∑ i : Fin 9, step col 33 (L 4 (i + 1))) =
        ∑ i : Fin 9, step col 33 (L 4 i) := by
      rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin 9))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [sub_add_cancel]
    rw [hs1, hs2, neg_add_cancel]
  rw [hrhs] at hsum
  have hlhs : (∑ i : Fin 9, (step col (L 4 (i - 1)) (L 3 i) + step col (L 3 i) (L 4 (i + 1)))) =
      Wpair col 3 := by
    rw [Finset.sum_add_distrib]
    have ha : (∑ i : Fin 9, step col (L 4 (i - 1)) (L 3 i)) =
        ∑ i : Fin 9, step col (L 4 i) (L 3 (i + 1)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 9))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [add_sub_cancel_right]
    have hb : (∑ i : Fin 9, step col (L 3 i) (L 4 (i + 1))) =
        ∑ i : Fin 9, step col (L 3 (i - 1)) (L 4 i) := by
      rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin 9))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [sub_add_cancel]
    rw [ha, hb, add_comm]
    unfold Wpair
    rw [Finset.sum_add_distrib]
  rw [hlhs] at hsum
  exact hsum

lemma sum_fin_mod_two : ∀ (k : ℕ) (f : Fin k → ℤ),
    (∀ i, f i % 2 = 1) → (∑ i, f i) % 2 = (k : ℤ) % 2
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := sum_fin_mod_two k (fun i => f i.succ) (fun i => hf i.succ)
    have h0 := hf 0
    omega

lemma Wcyc_ne_zero (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) :
    Wcyc col ≠ 0 := by
  have hmod : ∀ i : Fin 9, step col (L 0 i) (L 0 (i + 1)) % 2 = 1 :=
    fun i => w_odd (ne_of_hasEdge hcol (cyc_edges i))
  have h9 := sum_fin_mod_two 9 (fun i => step col (L 0 i) (L 0 (i + 1))) hmod
  change Wcyc col % 2 = (9 : ℤ) % 2 at h9
  omega

lemma no_col : ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E0, col e.1 ≠ col e.2 := by
  rintro ⟨col, hcol⟩
  have h0 := Wpair_zero col hcol
  have h1 := Wpair_succ col hcol 0
  have h2 := Wpair_succ col hcol 1
  have h3 := Wpair_succ col hcol 2
  have h4 := Wpair_three col hcol
  have hnz := Wcyc_ne_zero col hcol
  change Wpair col 0 = Wpair col 1 at h1
  change Wpair col 1 = Wpair col 2 at h2
  change Wpair col 2 = Wpair col 3 at h3
  omega

end PEqualNP.Outside.L_lib_27571

theorem PEqualNP.Outside.L_lib_27571 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 10), (0, 30), (0, 31), (1, 9), (1, 14), (1, 22), (1, 35), (2, 12), (2, 14), (2, 20), (2, 32), (3, 32), (3, 38), (3, 39), (4, 8), (4, 9), (4, 22), (4, 44), (5, 20), (5, 32), (5, 37), (5, 39), (6, 12), (6, 14), (6, 22), (6, 28), (7, 13), (7, 17), (7, 33), (8, 38), (8, 39), (8, 42), (9, 17), (9, 42), (10, 33), (10, 38), (11, 12), (11, 28), (11, 40), (11, 43), (12, 31), (13, 18), (13, 19), (13, 35), (14, 16), (15, 21), (15, 24), (15, 37), (15, 41), (16, 18), (16, 20), (16, 29), (16, 35), (17, 25), (17, 35), (18, 27), (18, 45), (19, 29), (19, 33), (19, 45), (20, 27), (21, 27), (21, 34), (21, 45), (22, 41), (23, 33), (23, 34), (23, 45), (24, 28), (24, 34), (24, 40), (25, 33), (25, 42), (26, 33), (26, 40), (26, 43), (27, 37), (28, 29), (28, 41), (30, 33), (30, 43), (31, 32), (31, 43), (33, 36), (33, 46), (34, 36), (36, 40), (37, 44), (38, 46), (39, 44), (41, 44), (42, 46)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rw [hE]
  exact PEqualNP.Outside.L_lib_27571.no_col
