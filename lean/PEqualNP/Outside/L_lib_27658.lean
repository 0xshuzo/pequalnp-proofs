import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27658

private def edges : List (ℕ × ℕ) :=
  [(0, 26), (0, 39), (0, 51), (1, 9), (1, 15), (1, 41), (1, 50), (1, 51), (2, 30), (2, 41), (2, 51), (3, 13), (3, 20), (3, 33), (3, 39), (4, 5), (4, 10), (4, 27), (4, 39), (4, 44), (4, 48), (5, 8), (5, 9), (5, 52), (6, 9), (6, 14), (6, 45), (7, 33), (7, 39), (7, 48), (7, 51), (8, 37), (8, 40), (8, 45), (9, 18), (9, 37), (9, 40), (9, 42), (9, 43), (10, 29), (10, 45), (11, 12), (11, 29), (11, 31), (11, 48), (12, 19), (12, 22), (12, 53), (13, 30), (13, 51), (14, 21), (14, 32), (14, 37), (15, 29), (15, 48), (16, 27), (16, 45), (16, 48), (17, 25), (17, 51), (17, 53), (18, 23), (18, 27), (18, 45), (19, 20), (19, 33), (19, 38), (20, 51), (21, 34), (21, 45), (22, 33), (22, 51), (23, 29), (23, 40), (23, 43), (23, 54), (24, 25), (24, 26), (24, 51), (25, 41), (25, 50), (26, 30), (26, 41), (26, 47), (27, 29), (27, 52), (28, 31), (28, 44), (28, 48), (28, 49), (29, 42), (29, 47), (30, 39), (31, 43), (31, 54), (32, 34), (32, 35), (32, 36), (32, 40), (34, 42), (34, 47), (35, 37), (35, 45), (36, 45), (36, 47), (38, 51), (38, 53), (40, 46), (42, 45), (43, 44), (43, 46), (43, 49), (43, 52), (44, 45), (45, 46), (45, 49), (45, 50), (45, 51), (45, 52), (45, 54), (47, 52), (48, 54), (50, 53)]

private def hasEdge (u v : ℕ) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private inductive Cert where
  | clash (u v : ℕ)
  | force (v : ℕ) (c : Fin 3) (u1 u2 : ℕ) (k : Cert)
  | split (v : ℕ) (k0 k1 k2 : Cert)

private def checkCert (a : List (Option (Fin 3))) : Cert → Bool
  | .clash u v =>
      hasEdge u v &&
      match a.getD u none, a.getD v none with
      | some c1, some c2 => c1 == c2
      | _, _ => false
  | .force v c u1 u2 k =>
      hasEdge v u1 && hasEdge v u2 &&
      match a.getD u1 none, a.getD u2 none with
      | some c1, some c2 =>
          c1 != c && c2 != c && c1 != c2 &&
          checkCert (a.set v (some c)) k
      | _, _ => false
  | .split v k0 k1 k2 =>
      checkCert (a.set v (some 0)) k0 &&
      checkCert (a.set v (some 1)) k1 &&
      checkCert (a.set v (some 2)) k2

private lemma hasEdge_ne {col : ℕ → Fin 3} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2)
    {u v : ℕ} (h : hasEdge u v = true) : col u ≠ col v := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcol e he
  · exact (hcol e he).symm

private lemma set_agree {col : ℕ → Fin 3} {a : List (Option (Fin 3))} {v : ℕ} {c : Fin 3}
    (ha : ∀ i ci, a.getD i none = some ci → col i = ci) (hv : col v = c) :
    ∀ i ci, (a.set v (some c)).getD i none = some ci → col i = ci := by
  intro i ci hi
  by_cases hlt : i < a.length
  · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set] at hi
    split_ifs at hi with hvi
    · injection hi with h; exact hvi ▸ h ▸ hv
    · exact ha i ci (by rw [List.getD_eq_getElem _ _ hlt]; exact hi)
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi

private lemma fin3_forced (x c c1 c2 : Fin 3) (h1 : x ≠ c1) (h2 : x ≠ c2)
    (hc1 : c1 ≠ c) (hc2 : c2 ≠ c) (h12 : c1 ≠ c2) : x = c := by
  fin_cases x <;> fin_cases c <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

private lemma checkCert_sound {col : ℕ → Fin 3} (hcol : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∀ (cert : Cert) (a : List (Option (Fin 3))),
      (∀ i ci, a.getD i none = some ci → col i = ci) →
      checkCert a cert = true → False := by
  intro cert
  induction cert with
  | clash u v =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      have hne := hasEdge_ne hcol hc.1
      cases hu : a.getD u none with
      | none => rw [hu] at hc; cases hc.2
      | some c1 =>
          cases hv : a.getD v none with
          | none => rw [hu, hv] at hc; cases hc.2
          | some c2 =>
              rw [hu, hv] at hc
              have heq : c1 = c2 := beq_iff_eq.mp hc.2
              exact hne ((ha u c1 hu).trans (heq.trans (ha v c2 hv).symm))
  | force v c u1 u2 k ih =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨he1, he2⟩, hrest⟩
      cases hu1 : a.getD u1 none with
      | none => rw [hu1] at hrest; cases hrest
      | some c1 =>
          cases hu2 : a.getD u2 none with
          | none => rw [hu1, hu2] at hrest; cases hrest
          | some c2 =>
              rw [hu1, hu2] at hrest
              simp only [Bool.and_eq_true, bne_iff_ne] at hrest
              rcases hrest with ⟨⟨⟨hne1, hne2⟩, hne12⟩, hk⟩
              have hv1 : col v ≠ c1 := by rw [← ha u1 c1 hu1]; exact hasEdge_ne hcol he1
              have hv2 : col v ≠ c2 := by rw [← ha u2 c2 hu2]; exact hasEdge_ne hcol he2
              have hcv : col v = c := fin3_forced (col v) c c1 c2 hv1 hv2 hne1 hne2 hne12
              exact ih (a.set v (some c)) (set_agree ha hcv) hk
  | split v k0 k1 k2 ih0 ih1 ih2 =>
      intro a ha hc
      simp only [checkCert, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨h0, h1⟩, h2⟩
      match hv : col v with
      | ⟨0, _⟩ => exact ih0 (a.set v (some 0)) (set_agree ha hv) h0
      | ⟨1, _⟩ => exact ih1 (a.set v (some 1)) (set_agree ha hv) h1
      | ⟨2, _⟩ => exact ih2 (a.set v (some 2)) (set_agree ha hv) h2

private def initAssign : List (Option (Fin 3)) :=
  ((List.replicate 55 none).set 6 (some 0)).set 45 (some 1)

private def mainCert : Cert :=
  (.split 51 (.split 9 (.clash 6 9) (.force 1 2 9 51 (.force 50 0 1 45 (.split 43 (.force 44 2 43 45 (.force 46 2 43 45 (.force 40 0 9 46 (.force 8 2 40 45 (.force 5 0 8 9 (.force 4 1 5 44 (.force 37 0 8 9 (.force 35 2 37 45 (.force 32 1 35 40 (.force 14 2 37 32 (.force 21 0 14 45 (.force 34 2 21 32 (.force 42 0 45 34 (.force 49 2 43 45 (.force 52 2 43 45 (.force 27 0 4 52 (.force 16 2 27 45 (.force 18 2 45 27 (.force 23 1 18 43 (.force 29 2 23 42 (.force 10 0 45 29 (.force 48 0 4 16 (.force 11 1 29 48 (.force 15 1 29 48 (.force 28 1 49 48 (.force 31 2 28 43 (.force 54 0 45 31 (.clash 48 54)))))))))))))))))))))))))))) (.clash 9 43) (.force 44 0 43 45 (.force 46 0 43 45 (.force 40 2 9 46 (.force 8 0 40 45 (.force 5 2 8 9 (.force 4 1 5 44 (.force 37 2 8 9 (.force 14 1 6 37 (.force 32 0 14 40 (.force 35 1 32 37 (.clash 35 45)))))))))))))) (.force 1 1 9 51 (.force 18 0 9 45 (.force 42 0 9 45 (.split 29 (.clash 29 42) (.force 23 2 18 29 (.force 27 2 18 29 (.force 16 0 27 45 (.force 52 0 27 45 (.force 5 1 9 52 (.force 4 0 5 27 (.force 10 2 4 45 (.force 43 1 23 52 (.force 44 2 4 45 (.force 47 2 29 52 (.force 34 1 42 47 (.force 36 0 45 47 (.force 32 2 34 36 (.force 14 1 6 32 (.force 35 0 32 45 (.force 37 0 9 14 (.clash 35 37))))))))))))))))) (.force 10 0 29 45 (.force 15 0 1 29 (.force 23 1 18 29 (.force 27 1 18 29 (.force 4 2 10 27 (.force 40 0 9 23 (.force 8 2 40 45 (.force 43 0 9 23 (.force 44 1 4 43 (.clash 44 45))))))))))))))) (.clash 45 51) (.split 9 (.clash 6 9) (.force 1 0 9 51 (.force 50 2 1 45 (.split 43 (.force 44 2 43 45 (.force 46 2 43 45 (.force 40 0 9 46 (.force 8 2 40 45 (.force 5 0 8 9 (.force 4 1 5 44 (.force 37 0 8 9 (.force 35 2 37 45 (.force 32 1 35 40 (.force 14 2 37 32 (.force 21 0 14 45 (.force 34 2 21 32 (.force 42 0 45 34 (.force 49 2 43 45 (.force 52 2 43 45 (.force 27 0 4 52 (.force 16 2 27 45 (.force 18 2 45 27 (.force 23 1 18 43 (.force 29 2 23 42 (.force 10 0 45 29 (.force 15 1 1 29 (.force 48 0 15 16 (.force 7 1 48 51 (.force 11 1 29 48 (.force 28 1 49 48 (.force 31 2 28 43 (.force 54 0 45 31 (.clash 48 54))))))))))))))))))))))))))))) (.clash 9 43) (.force 44 0 43 45 (.force 46 0 43 45 (.force 40 2 9 46 (.force 8 0 40 45 (.force 5 2 8 9 (.force 4 1 5 44 (.force 37 2 8 9 (.force 14 1 6 37 (.force 32 0 14 40 (.force 35 1 32 37 (.clash 35 45)))))))))))))) (.force 18 0 9 45 (.force 42 0 9 45 (.split 29 (.clash 29 42) (.force 23 2 18 29 (.force 27 2 18 29 (.force 16 0 27 45 (.force 52 0 27 45 (.force 5 1 9 52 (.force 4 0 5 27 (.force 10 2 4 45 (.force 43 1 23 52 (.force 44 2 4 45 (.force 47 2 29 52 (.force 34 1 42 47 (.force 36 0 45 47 (.force 32 2 34 36 (.force 14 1 6 32 (.force 35 0 32 45 (.force 37 0 9 14 (.clash 35 37))))))))))))))))) (.force 10 0 29 45 (.force 23 1 18 29 (.force 27 1 18 29 (.force 4 2 10 27 (.force 40 0 9 23 (.force 8 2 40 45 (.force 43 0 9 23 (.force 44 1 4 43 (.clash 44 45))))))))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27658

theorem PEqualNP.Outside.L_lib_27658 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 26), (0, 39), (0, 51), (1, 9), (1, 15), (1, 41), (1, 50), (1, 51), (2, 30), (2, 41), (2, 51), (3, 13), (3, 20), (3, 33), (3, 39), (4, 5), (4, 10), (4, 27), (4, 39), (4, 44), (4, 48), (5, 8), (5, 9), (5, 52), (6, 9), (6, 14), (6, 45), (7, 33), (7, 39), (7, 48), (7, 51), (8, 37), (8, 40), (8, 45), (9, 18), (9, 37), (9, 40), (9, 42), (9, 43), (10, 29), (10, 45), (11, 12), (11, 29), (11, 31), (11, 48), (12, 19), (12, 22), (12, 53), (13, 30), (13, 51), (14, 21), (14, 32), (14, 37), (15, 29), (15, 48), (16, 27), (16, 45), (16, 48), (17, 25), (17, 51), (17, 53), (18, 23), (18, 27), (18, 45), (19, 20), (19, 33), (19, 38), (20, 51), (21, 34), (21, 45), (22, 33), (22, 51), (23, 29), (23, 40), (23, 43), (23, 54), (24, 25), (24, 26), (24, 51), (25, 41), (25, 50), (26, 30), (26, 41), (26, 47), (27, 29), (27, 52), (28, 31), (28, 44), (28, 48), (28, 49), (29, 42), (29, 47), (30, 39), (31, 43), (31, 54), (32, 34), (32, 35), (32, 36), (32, 40), (34, 42), (34, 47), (35, 37), (35, 45), (36, 45), (36, 47), (38, 51), (38, 53), (40, 46), (42, 45), (43, 44), (43, 46), (43, 49), (43, 52), (44, 45), (45, 46), (45, 49), (45, 50), (45, 51), (45, 52), (45, 54), (47, 52), (48, 54), (50, 53)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27658.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27658.hasEdge 6 45 = true := by decide
  have hne0 : col 6 ≠ col 45 := PEqualNP.Outside.L_lib_27658.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 6 then 0 else if col v = col 45 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27658.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27658.perm_ne (col 6) (col 45) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 6 = 0 := by simp [col']
  have hv0 : col' 45 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 55 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 55
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27658.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27658.set_agree (PEqualNP.Outside.L_lib_27658.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27658.checkCert_sound hcol' PEqualNP.Outside.L_lib_27658.mainCert PEqualNP.Outside.L_lib_27658.initAssign hinit_agree PEqualNP.Outside.L_lib_27658.mainCert_ok
