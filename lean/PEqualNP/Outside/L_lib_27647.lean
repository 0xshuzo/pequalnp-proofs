import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27647

private def edges : List (ℕ × ℕ) :=
  [(0, 25), (0, 31), (0, 36), (0, 40), (1, 27), (1, 33), (1, 38), (1, 44), (2, 7), (2, 16), (2, 26), (2, 41), (2, 47), (2, 49), (3, 18), (3, 23), (3, 43), (4, 22), (4, 41), (4, 50), (4, 51), (5, 8), (5, 14), (5, 33), (5, 42), (5, 43), (5, 49), (6, 18), (6, 23), (6, 52), (7, 29), (7, 49), (7, 50), (7, 51), (8, 28), (8, 43), (8, 53), (9, 12), (9, 19), (9, 33), (9, 42), (10, 13), (10, 16), (10, 28), (10, 37), (10, 53), (11, 26), (11, 31), (11, 36), (11, 45), (12, 23), (12, 24), (12, 25), (13, 23), (13, 24), (13, 37), (14, 20), (14, 27), (14, 34), (14, 38), (15, 41), (15, 44), (15, 51), (16, 23), (16, 27), (16, 52), (17, 22), (17, 34), (17, 38), (17, 41), (17, 52), (18, 21), (18, 39), (19, 21), (19, 24), (19, 39), (20, 32), (20, 44), (21, 33), (21, 52), (22, 44), (23, 25), (23, 42), (23, 47), (23, 50), (24, 53), (25, 44), (26, 32), (26, 37), (26, 44), (27, 32), (27, 46), (28, 33), (28, 52), (29, 40), (29, 44), (30, 38), (30, 41), (30, 44), (30, 50), (31, 35), (31, 48), (32, 34), (32, 45), (32, 53), (34, 44), (35, 40), (35, 44), (36, 42), (36, 44), (37, 42), (39, 43), (39, 53), (40, 49), (43, 49), (44, 46), (44, 47), (44, 48), (44, 50), (45, 46), (45, 48), (47, 49), (47, 51)]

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
  ((List.replicate 54 none).set 44 (some 0)).set 47 (some 1)

private def mainCert : Cert :=
  (.split 23 (.split 2 (.force 49 2 2 47 (.force 7 1 2 49 (.force 29 2 7 44 (.force 50 2 7 44 (.force 30 1 44 50 (.force 41 2 2 30 (.force 15 1 41 44 (.split 5 (.force 43 1 5 49 (.force 3 2 23 43 (.force 8 2 5 43 (.split 14 (.clash 5 14) (.force 20 2 14 44 (.force 34 2 14 44 (.split 32 (.force 27 2 14 32 (.force 1 1 27 44 (.force 16 1 23 27 (.force 33 2 1 5 (.force 46 1 27 44 (.force 45 2 32 46 (.force 48 1 44 45 (.force 53 1 8 32 (.split 10 (.force 28 1 33 10 (.split 17 (.force 38 2 30 17 (.force 52 2 28 17 (.force 6 1 23 52 (.force 18 0 3 6 (.force 21 1 18 52 (.force 39 2 18 53 (.force 19 0 21 39 (.force 9 1 19 33 (.force 12 2 9 23 (.force 24 1 12 19 (.clash 24 53))))))))))) (.force 22 2 17 44 (.split 26 (.clash 2 26) (.force 11 0 26 45 (.force 31 2 11 48 (.force 35 1 31 44 (.force 37 2 10 26 (.force 13 1 23 37 (.force 40 0 49 35 (.force 0 1 31 40 (.force 25 2 0 44 (.force 12 1 23 25 (.force 9 0 12 33 (.force 36 2 0 44 (.force 42 1 23 37 (.split 52 (.force 21 1 33 52 (.force 18 0 3 21 (.force 19 2 9 21 (.force 24 0 53 19 (.force 39 1 18 19 (.clash 39 43)))))) (.clash 16 52) (.force 6 1 23 52 (.force 18 0 3 6 (.force 21 1 18 52 (.force 19 2 9 21 (.force 24 0 53 19 (.force 39 1 18 19 (.clash 39 43)))))))))))))))))))) (.force 37 1 10 26 (.force 13 2 23 37 (.force 24 0 13 53 (.force 42 2 23 37 (.force 36 1 42 44 (.force 11 0 45 36 (.force 31 2 11 48 (.force 0 0 31 36 (.force 35 1 31 44 (.force 40 1 0 49 (.clash 35 40))))))))))))) (.clash 17 34))) (.clash 10 16) (.force 13 1 10 23 (.force 37 0 10 13 (.split 17 (.force 38 2 30 17 (.force 52 2 16 17 (.force 6 1 23 52 (.force 18 0 3 6 (.force 21 1 18 52 (.force 39 2 18 53 (.force 19 0 21 39 (.force 9 1 19 33 (.force 12 2 9 23 (.force 24 0 12 53 (.clash 19 24))))))))))) (.force 22 2 17 44 (.split 26 (.clash 2 26) (.force 11 0 26 45 (.force 31 2 11 48 (.force 35 1 31 44 (.force 40 0 49 35 (.force 0 1 31 40 (.force 25 2 0 44 (.force 12 1 23 25 (.force 9 0 12 33 (.force 36 2 0 44 (.force 42 1 37 36 (.split 52 (.force 21 1 33 52 (.force 18 0 3 21 (.force 19 2 9 21 (.force 24 0 53 19 (.force 28 1 33 52 (.force 39 1 18 19 (.clash 39 43))))))) (.clash 16 52) (.force 6 1 23 52 (.force 18 0 3 6 (.force 21 1 18 52 (.force 19 2 9 21 (.force 24 0 53 19 (.force 39 1 18 19 (.clash 39 43)))))))))))))))))) (.split 42 (.clash 5 42) (.force 9 0 33 42 (.force 36 2 42 44 (.split 52 (.force 21 1 33 52 (.force 18 0 3 21 (.force 19 2 9 21 (.force 24 0 53 19 (.force 28 1 33 52 (.force 39 1 18 19 (.clash 39 43))))))) (.clash 16 52) (.force 6 1 23 52 (.force 18 0 3 6 (.force 21 1 18 52 (.force 19 2 9 21 (.force 24 0 53 19 (.force 39 1 18 19 (.clash 39 43)))))))))) (.force 36 1 42 44 (.force 11 0 45 36 (.force 31 2 11 48 (.force 0 0 31 36 (.force 35 1 31 44 (.force 40 1 0 49 (.clash 35 40)))))))))) (.clash 17 34))))))))))))) (.force 26 2 44 32 (.force 53 0 8 32 (.force 39 2 43 53 (.split 10 (.clash 10 53) (.force 13 2 10 23 (.force 16 2 23 10 (.force 24 1 13 53 (.force 12 2 23 24 (.force 19 0 24 39 (.force 9 1 12 19 (.force 25 1 12 44 (.force 27 0 32 16 (.force 28 0 8 10 (.force 33 2 28 9 (.force 1 1 44 33 (.force 21 1 19 33 (.force 18 0 39 21 (.force 37 0 10 26 (.force 42 2 37 9 (.force 36 1 42 44 (.force 11 0 26 36 (.force 45 2 11 32 (.force 46 1 44 45 (.force 48 1 44 45 (.force 31 2 11 48 (.force 0 0 36 31 (.force 35 1 31 44 (.force 40 1 0 49 (.clash 35 40))))))))))))))))))))))))) (.force 13 1 10 23 (.force 16 1 23 10 (.force 24 2 13 53 (.force 12 1 23 24 (.force 25 2 12 44 (.force 37 0 26 13 (.split 17 (.force 38 2 30 17 (.force 1 1 38 44 (.force 33 2 1 5 (.force 9 0 12 33 (.force 19 1 9 39 (.force 21 0 19 33 (.force 18 1 39 21 (.force 6 2 18 23 (.force 52 0 6 16 (.clash 17 52)))))))))) (.force 22 2 17 44 (.split 27 (.split 33 (.clash 5 33) (.force 1 2 44 33 (.force 28 0 10 33 (.force 38 0 1 30 (.force 52 2 17 28 (.force 6 1 23 52 (.force 18 0 39 6 (.force 21 2 18 33 (.clash 21 52)))))))) (.force 1 1 44 33 (.force 9 0 12 33 (.force 19 1 9 39 (.force 21 0 19 33 (.force 18 1 39 21 (.force 6 2 18 23 (.force 52 0 6 17 (.clash 21 52))))))))) (.clash 14 27) (.force 1 1 27 44 (.force 33 2 1 5 (.force 9 0 12 33 (.force 19 1 9 39 (.force 21 0 19 33 (.force 18 1 39 21 (.force 6 2 18 23 (.force 46 1 27 44 (.force 52 0 6 17 (.clash 21 52)))))))))))) (.clash 17 34)))))))))))) (.clash 20 32)))) (.force 20 1 14 44 (.force 34 1 14 44 (.force 17 0 34 41 (.force 38 1 14 17 (.clash 30 38))))))))) (.force 42 2 5 23 (.force 36 1 42 44 (.force 43 0 5 49 (.force 8 2 5 43 (.split 14 (.force 38 2 14 30 (.force 1 1 38 44 (.force 27 2 1 14 (.force 16 1 23 27 (.force 46 1 27 44 (.split 32 (.force 45 2 32 46 (.force 11 0 36 45 (.force 48 1 44 45 (.force 31 2 11 48 (.force 0 0 31 36 (.force 35 1 31 44 (.force 40 1 0 49 (.clash 35 40)))))))) (.force 20 2 44 32 (.force 26 2 44 32 (.force 11 0 26 36 (.force 34 2 44 32 (.force 45 2 11 46 (.force 48 1 44 45 (.force 31 2 11 48 (.force 0 0 31 36 (.force 35 1 31 44 (.force 40 1 0 49 (.clash 35 40))))))))))) (.clash 27 32))))))) (.clash 5 14) (.force 20 1 14 44 (.force 34 1 14 44 (.force 17 0 34 41 (.force 38 1 14 17 (.clash 30 38)))))))))) (.clash 5 49))))))))) (.clash 2 47) (.force 16 1 2 23 (.force 26 1 2 44 (.force 49 0 2 47 (.force 7 1 2 49 (.force 29 2 7 44 (.force 40 1 29 49 (.force 35 2 40 44 (.force 50 2 7 44 (.force 30 1 44 50 (.force 41 0 2 30 (.force 4 1 41 50 (.force 22 2 4 44 (.force 17 1 22 41 (.force 34 2 17 44 (.force 32 0 26 34 (.force 27 2 16 32 (.force 1 1 27 44 (.force 46 1 27 44 (.force 45 2 32 46 (.force 11 0 26 45 (.force 31 1 11 35 (.force 48 2 31 44 (.clash 45 48)))))))))))))))))))))))) (.clash 23 47) (.force 25 1 23 44 (.force 12 0 23 25 (.force 50 1 23 44 (.force 30 2 44 50 (.split 2 (.force 7 2 2 50 (.force 16 1 2 23 (.force 29 1 7 44 (.force 41 1 2 30 (.force 15 2 41 44 (.force 49 1 2 7 (.clash 47 49))))))) (.clash 2 47) (.force 7 0 2 50 (.force 26 1 2 44 (.force 49 1 2 7 (.clash 47 49))))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27647

theorem PEqualNP.Outside.L_lib_27647 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 25), (0, 31), (0, 36), (0, 40), (1, 27), (1, 33), (1, 38), (1, 44), (2, 7), (2, 16), (2, 26), (2, 41), (2, 47), (2, 49), (3, 18), (3, 23), (3, 43), (4, 22), (4, 41), (4, 50), (4, 51), (5, 8), (5, 14), (5, 33), (5, 42), (5, 43), (5, 49), (6, 18), (6, 23), (6, 52), (7, 29), (7, 49), (7, 50), (7, 51), (8, 28), (8, 43), (8, 53), (9, 12), (9, 19), (9, 33), (9, 42), (10, 13), (10, 16), (10, 28), (10, 37), (10, 53), (11, 26), (11, 31), (11, 36), (11, 45), (12, 23), (12, 24), (12, 25), (13, 23), (13, 24), (13, 37), (14, 20), (14, 27), (14, 34), (14, 38), (15, 41), (15, 44), (15, 51), (16, 23), (16, 27), (16, 52), (17, 22), (17, 34), (17, 38), (17, 41), (17, 52), (18, 21), (18, 39), (19, 21), (19, 24), (19, 39), (20, 32), (20, 44), (21, 33), (21, 52), (22, 44), (23, 25), (23, 42), (23, 47), (23, 50), (24, 53), (25, 44), (26, 32), (26, 37), (26, 44), (27, 32), (27, 46), (28, 33), (28, 52), (29, 40), (29, 44), (30, 38), (30, 41), (30, 44), (30, 50), (31, 35), (31, 48), (32, 34), (32, 45), (32, 53), (34, 44), (35, 40), (35, 44), (36, 42), (36, 44), (37, 42), (39, 43), (39, 53), (40, 49), (43, 49), (44, 46), (44, 47), (44, 48), (44, 50), (45, 46), (45, 48), (47, 49), (47, 51)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27647.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27647.hasEdge 44 47 = true := by decide
  have hne0 : col 44 ≠ col 47 := PEqualNP.Outside.L_lib_27647.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 44 then 0 else if col v = col 47 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27647.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27647.perm_ne (col 44) (col 47) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 44 = 0 := by simp [col']
  have hv0 : col' 47 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 54 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 54
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27647.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27647.set_agree (PEqualNP.Outside.L_lib_27647.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27647.checkCert_sound hcol' PEqualNP.Outside.L_lib_27647.mainCert PEqualNP.Outside.L_lib_27647.initAssign hinit_agree PEqualNP.Outside.L_lib_27647.mainCert_ok
