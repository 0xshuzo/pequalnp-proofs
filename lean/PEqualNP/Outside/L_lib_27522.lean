import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27522

private def edges : List (ℕ × ℕ) :=
  [(0, 9), (0, 10), (0, 11), (0, 12), (0, 21), (0, 25), (0, 26), (0, 34), (0, 37), (0, 38), (1, 2), (1, 14), (1, 27), (1, 35), (1, 38), (2, 6), (2, 13), (2, 32), (2, 33), (2, 41), (3, 4), (3, 17), (3, 27), (3, 42), (4, 13), (4, 28), (4, 29), (4, 32), (4, 41), (4, 42), (5, 19), (5, 28), (5, 33), (5, 41), (6, 13), (6, 19), (6, 28), (6, 30), (6, 38), (7, 13), (7, 17), (7, 19), (7, 27), (7, 29), (7, 33), (8, 9), (8, 12), (8, 15), (8, 21), (8, 22), (9, 14), (9, 17), (9, 18), (9, 30), (9, 38), (10, 23), (10, 40), (11, 16), (11, 18), (11, 20), (11, 39), (12, 20), (12, 39), (13, 31), (14, 29), (14, 32), (15, 20), (15, 26), (15, 36), (15, 37), (16, 23), (16, 34), (16, 40), (17, 29), (18, 23), (18, 26), (18, 36), (19, 22), (19, 30), (19, 40), (20, 22), (20, 34), (20, 40), (21, 36), (22, 37), (23, 25), (23, 41), (24, 28), (24, 33), (25, 36), (25, 39), (27, 35), (27, 42), (31, 35), (31, 38), (31, 42), (33, 35), (40, 42)]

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
  ((List.replicate 43 none).set 4 (some 0)).set 42 (some 1)

private def mainCert : Cert :=
  (.force 3 2 4 42 (.force 27 0 3 42 (.split 7 (.clash 7 27) (.force 13 2 4 7 (.force 17 0 3 7 (.force 29 2 17 7 (.force 31 0 13 42 (.split 9 (.clash 9 17) (.force 14 0 9 29 (.force 38 2 9 31 (.force 0 0 9 38 (.force 1 1 27 38 (.force 2 0 1 13 (.force 6 1 2 38 (.force 28 2 4 6 (.force 33 2 2 7 (.force 35 2 1 31 (.clash 33 35)))))))))) (.force 38 1 9 31 (.force 0 0 9 38 (.force 1 2 27 38 (.force 6 0 13 38 (.force 2 1 13 6 (.force 19 2 6 7 (.force 30 1 6 19 (.force 32 2 2 4 (.force 35 1 1 31 (.force 40 0 19 42 (.force 41 2 2 4 (.split 20 (.clash 20 40) (.force 11 2 0 20 (.force 12 2 0 20 (.force 16 1 11 40 (.force 22 0 19 20 (.force 8 1 12 22 (.force 21 2 0 8 (.force 23 0 16 41 (.force 18 1 11 23 (.force 26 2 0 18 (.force 15 0 20 26 (.force 34 2 0 20 (.force 36 2 15 18 (.clash 21 36))))))))))))) (.force 11 1 0 20 (.force 12 1 0 20 (.force 8 0 9 12 (.force 15 1 8 20 (.force 16 2 11 40 (.force 18 0 9 11 (.force 22 1 8 20 (.force 23 1 41 18 (.force 10 2 40 23 (.force 25 2 0 23 (.force 26 2 18 15 (.force 34 1 0 20 (.force 36 2 15 18 (.clash 25 36))))))))))))))))))))))))))))))) (.force 13 1 4 7 (.force 29 1 4 7 (.force 17 0 7 29 (.split 9 (.clash 9 17) (.split 0 (.force 38 2 0 9 (.force 1 1 27 38 (.force 6 0 13 38 (.force 2 2 13 6 (.force 19 1 6 7 (.force 30 2 6 19 (.force 31 0 42 38 (.force 32 1 2 4 (.force 35 2 1 31 (.force 41 1 2 4 (.split 8 (.force 22 2 8 19 (.force 37 1 0 22 (.force 15 2 8 37 (.force 26 1 0 15 (.split 20 (.force 40 2 42 20 (.force 10 1 0 40 (.split 11 (.clash 0 11) (.force 16 0 11 40 (.force 23 2 41 16 (.force 18 0 26 23 (.force 25 1 0 23 (.force 36 1 15 18 (.clash 25 36)))))) (.force 18 0 26 11 (.force 23 2 41 18 (.force 25 1 0 23 (.force 36 1 15 18 (.clash 25 36)))))))) (.force 11 2 0 20 (.force 12 2 8 20 (.force 18 0 26 11 (.force 23 2 18 41 (.force 10 1 0 23 (.force 25 1 0 23 (.force 34 2 0 20 (.force 36 1 15 18 (.clash 25 36))))))))) (.clash 15 20)))))) (.clash 8 9) (.force 12 1 0 8 (.force 21 1 0 8 (.force 22 0 8 19 (.force 20 2 12 22 (.force 11 1 0 20 (.force 34 1 0 20 (.force 40 0 42 20 (.force 16 2 34 40 (.force 23 0 16 41 (.force 18 2 11 23 (.force 26 1 0 18 (.force 15 0 20 26 (.force 36 1 15 18 (.clash 21 36))))))))))))))))))))))))) (.clash 0 9) (.force 38 0 0 9 (.force 6 2 13 38 (.force 2 0 6 13 (.force 28 1 4 6 (.force 30 0 6 9 (.force 19 1 7 30 (.force 31 2 42 38 (.force 33 1 2 7 (.force 35 1 27 31 (.clash 33 35))))))))))) (.force 14 0 9 29 (.split 0 (.force 38 1 0 9 (.force 1 2 27 38 (.force 2 0 1 13 (.force 6 2 2 38 (.force 28 1 4 6 (.force 33 1 2 7 (.force 35 1 1 27 (.clash 33 35)))))))) (.force 38 0 0 9 (.force 6 2 13 38 (.force 2 0 6 13 (.force 28 1 4 6 (.force 31 2 42 38 (.force 33 1 2 7 (.force 35 1 27 31 (.clash 33 35)))))))) (.clash 0 9))))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27522

theorem PEqualNP.Outside.L_lib_27522 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 9), (0, 10), (0, 11), (0, 12), (0, 21), (0, 25), (0, 26), (0, 34), (0, 37), (0, 38), (1, 2), (1, 14), (1, 27), (1, 35), (1, 38), (2, 6), (2, 13), (2, 32), (2, 33), (2, 41), (3, 4), (3, 17), (3, 27), (3, 42), (4, 13), (4, 28), (4, 29), (4, 32), (4, 41), (4, 42), (5, 19), (5, 28), (5, 33), (5, 41), (6, 13), (6, 19), (6, 28), (6, 30), (6, 38), (7, 13), (7, 17), (7, 19), (7, 27), (7, 29), (7, 33), (8, 9), (8, 12), (8, 15), (8, 21), (8, 22), (9, 14), (9, 17), (9, 18), (9, 30), (9, 38), (10, 23), (10, 40), (11, 16), (11, 18), (11, 20), (11, 39), (12, 20), (12, 39), (13, 31), (14, 29), (14, 32), (15, 20), (15, 26), (15, 36), (15, 37), (16, 23), (16, 34), (16, 40), (17, 29), (18, 23), (18, 26), (18, 36), (19, 22), (19, 30), (19, 40), (20, 22), (20, 34), (20, 40), (21, 36), (22, 37), (23, 25), (23, 41), (24, 28), (24, 33), (25, 36), (25, 39), (27, 35), (27, 42), (31, 35), (31, 38), (31, 42), (33, 35), (40, 42)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27522.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27522.hasEdge 4 42 = true := by decide
  have hne0 : col 4 ≠ col 42 := PEqualNP.Outside.L_lib_27522.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 4 then 0 else if col v = col 42 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27522.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27522.perm_ne (col 4) (col 42) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 4 = 0 := by simp [col']
  have hv0 : col' 42 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 43 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 43
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27522.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27522.set_agree (PEqualNP.Outside.L_lib_27522.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27522.checkCert_sound hcol' PEqualNP.Outside.L_lib_27522.mainCert PEqualNP.Outside.L_lib_27522.initAssign hinit_agree PEqualNP.Outside.L_lib_27522.mainCert_ok
