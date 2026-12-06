import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27492

def edges : List (ℕ × ℕ) :=
  [(0, 3), (0, 11), (0, 22), (0, 40), (1, 2), (1, 8), (1, 24), (2, 28), (2, 29), (2, 36), (3, 9), (3, 13), (3, 38), (4, 9), (4, 30), (4, 34), (4, 38), (5, 11), (5, 22), (5, 32), (5, 39), (6, 19), (6, 26), (6, 32), (6, 39), (7, 10), (7, 13), (7, 21), (7, 40), (8, 12), (8, 20), (8, 29), (8, 33), (9, 21), (9, 40), (10, 22), (10, 37), (10, 39), (11, 17), (11, 23), (12, 24), (12, 36), (13, 17), (13, 22), (14, 16), (14, 18), (14, 20), (15, 20), (15, 25), (15, 27), (16, 34), (16, 35), (16, 37), (17, 38), (17, 40), (18, 26), (18, 37), (18, 39), (19, 20), (19, 27), (20, 26), (20, 36), (21, 34), (21, 37), (23, 30), (23, 32), (23, 38), (24, 28), (24, 31), (25, 30), (25, 34), (25, 35), (27, 30), (27, 32), (28, 33), (28, 35), (29, 31), (31, 33), (31, 36)]

def hasEdge (u v : ℕ) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

def okEdge (a b u v : ℕ) : Bool :=
  hasEdge u v || (u == a && v == b) || (u == b && v == a)

lemma hasEdge_ne {col : ℕ → Fin 3} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {u v : ℕ} (h : hasEdge u v = true) : col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcol e he
  · exact (hcol e he).symm

lemma okEdge_ne {col : ℕ → Fin 3} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {a b : ℕ} (hab : col a ≠ col b) {u v : ℕ} (h : okEdge a b u v = true) : col u ≠ col v := by
  simp only [okEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact hasEdge_ne hcol h
  · exact hab
  · exact hab.symm

def step (a b : Fin 3) : ℤ :=
  if a = b then 0 else if b = a + 1 then 1 else -1

def wind2 (c0 c1 c2 c3 c4 : Fin 3) : ℤ :=
  step c0 c2 + step c2 c4 + step c4 c1 + step c1 c3 + step c3 c0

lemma step_tri (u w v : Fin 3) (hwu : w ≠ u) (hwv : w ≠ v) :
    step u w + step w v = -2 * step u v := by
  revert u w v; decide

lemma step_eq_diff (x u v : Fin 3) (hu : u ≠ x) (hv : v ≠ x) :
    step u v = (if v = x + 2 then (1 : ℤ) else 0) - (if u = x + 2 then 1 else 0) := by
  fin_cases x <;> fin_cases u <;> fin_cases v <;> simp_all [step]

lemma wind2_omit (x c0 c1 c2 c3 c4 : Fin 3)
    (h0 : c0 ≠ x) (h1 : c1 ≠ x) (h2 : c2 ≠ x) (h3 : c3 ≠ x) (h4 : c4 ≠ x) :
    wind2 c0 c1 c2 c3 c4 = 0 := by
  unfold wind2
  rw [step_eq_diff x c0 c2 h0 h2, step_eq_diff x c2 c4 h2 h4,
      step_eq_diff x c4 c1 h4 h1, step_eq_diff x c1 c3 h1 h3,
      step_eq_diff x c3 c0 h3 h0]
  omega

def checkCycle : Bool :=
  (List.finRange 3).all fun c0 =>
  (List.finRange 3).all fun c1 =>
  (List.finRange 3).all fun c2 =>
  (List.finRange 3).all fun c3 =>
  (List.finRange 3).all fun c4 =>
    !(c0 != c1 && c1 != c2 && c2 != c3 && c3 != c4 && c4 != c0) ||
    (wind2 c0 c1 c2 c3 c4 != 0)

lemma checkCycle_ok : checkCycle = true := by
  decide

lemma wind2_cycle (c0 c1 c2 c3 c4 : Fin 3)
    (h0 : c0 ≠ c1) (h1 : c1 ≠ c2) (h2 : c2 ≠ c3) (h3 : c3 ≠ c4) (h4 : c4 ≠ c0) :
    wind2 c0 c1 c2 c3 c4 ≠ 0 := by
  have hc := checkCycle_ok
  simp only [checkCycle, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    bne_iff_ne] at hc
  have := hc c0 c1 c2 c3 c4
  tauto

lemma wind2_layer (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Fin 3)
    (h0a : b0 ≠ a4) (h0b : b0 ≠ a1)
    (h1a : b1 ≠ a0) (h1b : b1 ≠ a2)
    (h2a : b2 ≠ a1) (h2b : b2 ≠ a3)
    (h3a : b3 ≠ a2) (h3b : b3 ≠ a4)
    (h4a : b4 ≠ a3) (h4b : b4 ≠ a0) :
    wind2 a0 a1 a2 a3 a4 = wind2 b0 b1 b2 b3 b4 := by
  have t1 := step_tri a0 b1 a2 h1a h1b
  have t2 := step_tri a2 b3 a4 h3a h3b
  have t3 := step_tri a4 b0 a1 h0a h0b
  have t4 := step_tri a1 b2 a3 h2a h2b
  have t5 := step_tri a3 b4 a0 h4a h4b
  have s1 := step_tri b1 a2 b3 h1b.symm h3a.symm
  have s2 := step_tri b3 a4 b0 h3b.symm h0a.symm
  have s3 := step_tri b0 a1 b2 h0b.symm h2a.symm
  have s4 := step_tri b2 a3 b4 h2b.symm h4a.symm
  have s5 := step_tri b4 a0 b1 h4b.symm h1a.symm
  unfold wind2
  omega

def topOk (a b x v0 v1 v2 v3 v4 : ℕ) : Bool :=
  okEdge a b x v0 && okEdge a b x v1 && okEdge a b x v2 && okEdge a b x v3 && okEdge a b x v4

def stepOk (a b u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℕ) : Bool :=
  okEdge a b v0 u4 && okEdge a b v0 u1 &&
  okEdge a b v1 u0 && okEdge a b v1 u2 &&
  okEdge a b v2 u1 && okEdge a b v2 u3 &&
  okEdge a b v3 u2 && okEdge a b v3 u4 &&
  okEdge a b v4 u3 && okEdge a b v4 u0

def botOk (a b v0 v1 v2 v3 v4 : ℕ) : Bool :=
  okEdge a b v0 v1 && okEdge a b v1 v2 && okEdge a b v2 v3 && okEdge a b v3 v4 && okEdge a b v4 v0

lemma topOk_wind2 {col : ℕ → Fin 3} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {a b : ℕ} (hab : col a ≠ col b) {x v0 v1 v2 v3 v4 : ℕ}
    (h : topOk a b x v0 v1 v2 v3 v4 = true) :
    wind2 (col v0) (col v1) (col v2) (col v3) (col v4) = 0 := by
  simp only [topOk, Bool.and_eq_true] at h
  exact wind2_omit (col x) _ _ _ _ _
    (okEdge_ne hcol hab h.1.1.1.1).symm
    (okEdge_ne hcol hab h.1.1.1.2).symm
    (okEdge_ne hcol hab h.1.1.2).symm
    (okEdge_ne hcol hab h.1.2).symm
    (okEdge_ne hcol hab h.2).symm

lemma stepOk_wind2 {col : ℕ → Fin 3} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {a b : ℕ} (hab : col a ≠ col b) {u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℕ}
    (h : stepOk a b u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 = true) :
    wind2 (col u0) (col u1) (col u2) (col u3) (col u4) =
    wind2 (col v0) (col v1) (col v2) (col v3) (col v4) := by
  simp only [stepOk, Bool.and_eq_true] at h
  exact wind2_layer _ _ _ _ _ _ _ _ _ _
    (okEdge_ne hcol hab h.1.1.1.1.1.1.1.1.1)
    (okEdge_ne hcol hab h.1.1.1.1.1.1.1.1.2)
    (okEdge_ne hcol hab h.1.1.1.1.1.1.1.2)
    (okEdge_ne hcol hab h.1.1.1.1.1.1.2)
    (okEdge_ne hcol hab h.1.1.1.1.1.2)
    (okEdge_ne hcol hab h.1.1.1.1.2)
    (okEdge_ne hcol hab h.1.1.1.2)
    (okEdge_ne hcol hab h.1.1.2)
    (okEdge_ne hcol hab h.1.2)
    (okEdge_ne hcol hab h.2)

lemma botOk_wind2 {col : ℕ → Fin 3} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {a b : ℕ} (hab : col a ≠ col b) {v0 v1 v2 v3 v4 : ℕ}
    (h : botOk a b v0 v1 v2 v3 v4 = true) :
    wind2 (col v0) (col v1) (col v2) (col v3) (col v4) ≠ 0 := by
  simp only [botOk, Bool.and_eq_true] at h
  exact wind2_cycle _ _ _ _ _
    (okEdge_ne hcol hab h.1.1.1.1)
    (okEdge_ne hcol hab h.1.1.1.2)
    (okEdge_ne hcol hab h.1.1.2)
    (okEdge_ne hcol hab h.1.2)
    (okEdge_ne hcol hab h.2)

end PEqualNP.Outside.L_lib_27492

theorem PEqualNP.Outside.L_lib_27492 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 11), (0, 22), (0, 40), (1, 2), (1, 8), (1, 24), (2, 28), (2, 29), (2, 36), (3, 9), (3, 13), (3, 38), (4, 9), (4, 30), (4, 34), (4, 38), (5, 11), (5, 22), (5, 32), (5, 39), (6, 19), (6, 26), (6, 32), (6, 39), (7, 10), (7, 13), (7, 21), (7, 40), (8, 12), (8, 20), (8, 29), (8, 33), (9, 21), (9, 40), (10, 22), (10, 37), (10, 39), (11, 17), (11, 23), (12, 24), (12, 36), (13, 17), (13, 22), (14, 16), (14, 18), (14, 20), (15, 20), (15, 25), (15, 27), (16, 34), (16, 35), (16, 37), (17, 38), (17, 40), (18, 26), (18, 37), (18, 39), (19, 20), (19, 27), (20, 26), (20, 36), (21, 34), (21, 37), (23, 30), (23, 32), (23, 38), (24, 28), (24, 31), (25, 30), (25, 34), (25, 35), (27, 30), (27, 32), (28, 33), (28, 35), (29, 31), (31, 33), (31, 36)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hb : ∀ e ∈ PEqualNP.Outside.L_lib_27492.edges, col e.1 ≠ col e.2 := hcol
  have h28_35 : col 28 ≠ col 35 :=
    PEqualNP.Outside.L_lib_27492.hasEdge_ne hb (by decide)
  by_cases h20_28 : col 20 = col 28
  · have h20_35 : col 20 ≠ col 35 := by rw [h20_28]; exact h28_35
    have w1 := PEqualNP.Outside.L_lib_27492.topOk_wind2 hb h20_35
      (show PEqualNP.Outside.L_lib_27492.topOk 20 35 20 14 19 35 26 15 = true by decide)
    have s12 := PEqualNP.Outside.L_lib_27492.stepOk_wind2 hb h20_35
      (show PEqualNP.Outside.L_lib_27492.stepOk 20 35 14 19 35 26 15 27 16 6 25 18 = true by decide)
    have s23 := PEqualNP.Outside.L_lib_27492.stepOk_wind2 hb h20_35
      (show PEqualNP.Outside.L_lib_27492.stepOk 20 35 27 16 6 25 18 37 32 34 39 30 = true by decide)
    have s34 := PEqualNP.Outside.L_lib_27492.stepOk_wind2 hb h20_35
      (show PEqualNP.Outside.L_lib_27492.stepOk 20 35 37 32 34 39 30 23 21 5 4 10 = true by decide)
    have s45 := PEqualNP.Outside.L_lib_27492.stepOk_wind2 hb h20_35
      (show PEqualNP.Outside.L_lib_27492.stepOk 20 35 23 21 5 4 10 7 11 9 22 38 = true by decide)
    have s56 := PEqualNP.Outside.L_lib_27492.stepOk_wind2 hb h20_35
      (show PEqualNP.Outside.L_lib_27492.stepOk 20 35 7 11 9 22 38 17 40 0 3 13 = true by decide)
    have w6 := PEqualNP.Outside.L_lib_27492.botOk_wind2 hb h20_35
      (show PEqualNP.Outside.L_lib_27492.botOk 20 35 17 40 0 3 13 = true by decide)
    omega
  · have w1 := PEqualNP.Outside.L_lib_27492.topOk_wind2 hb h20_28
      (show PEqualNP.Outside.L_lib_27492.topOk 20 28 8 33 1 20 29 12 = true by decide)
    have s12 := PEqualNP.Outside.L_lib_27492.stepOk_wind2 hb h20_28
      (show PEqualNP.Outside.L_lib_27492.stepOk 20 28 33 1 20 29 12 24 28 2 36 31 = true by decide)
    have w2 := PEqualNP.Outside.L_lib_27492.botOk_wind2 hb h20_28
      (show PEqualNP.Outside.L_lib_27492.botOk 20 28 24 28 2 36 31 = true by decide)
    omega
