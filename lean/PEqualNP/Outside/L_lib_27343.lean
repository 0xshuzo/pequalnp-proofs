import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27343

private def edges : List (ℕ × ℕ) :=
  [(0, 4), (0, 6), (0, 14), (0, 21), (1, 3), (1, 9), (1, 26), (1, 28), (2, 14), (2, 23), (2, 24), (2, 25), (3, 10), (3, 26), (4, 18), (4, 23), (4, 24), (5, 6), (5, 21), (5, 28), (6, 15), (6, 16), (7, 8), (7, 15), (7, 16), (7, 22), (8, 12), (8, 20), (9, 20), (9, 26), (9, 28), (10, 19), (10, 28), (11, 13), (11, 23), (11, 25), (11, 27), (12, 13), (12, 22), (12, 25), (13, 28), (14, 16), (14, 18), (15, 28), (16, 24), (17, 19), (17, 20), (17, 26), (18, 22), (18, 25), (19, 28), (21, 23), (21, 27), (22, 24), (27, 28)]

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
  ((List.replicate 29 none).set 0 (some 0)).set 14 (some 1)

private def mainCert : Cert :=
  (.split 2 (.split 4 (.clash 0 4) (.force 23 2 2 4 (.force 21 1 0 23 (.force 24 2 2 4 (.force 16 0 14 24 (.split 6 (.clash 0 6) (.split 7 (.clash 7 16) (.force 22 0 7 24 (.force 18 2 14 22 (.force 25 1 2 18 (.force 11 0 23 25 (.force 12 2 22 25 (.force 8 0 7 12 (.force 13 1 11 12 (.force 27 2 11 21 (.force 28 0 13 27 (.force 5 2 21 28 (.force 15 2 7 28 (.split 1 (.clash 1 28) (.force 9 2 1 28 (.force 20 1 8 9 (.force 26 0 1 9 (.force 3 2 1 26 (.force 10 1 3 28 (.force 17 2 20 26 (.force 19 0 10 17 (.clash 19 28)))))))) (.force 9 1 1 28 (.force 20 2 8 9 (.force 26 0 1 9 (.force 3 1 1 26 (.force 10 2 3 28 (.force 17 1 20 26 (.force 19 0 10 17 (.clash 19 28)))))))))))))))))))) (.force 15 0 6 7 (.split 28 (.clash 15 28) (.split 1 (.force 9 2 1 28 (.force 26 1 1 9 (.force 3 2 1 26 (.force 10 0 3 28 (.force 19 2 10 28 (.force 17 0 19 26 (.force 20 1 9 17 (.force 8 0 7 20 (.split 11 (.force 13 2 11 28 (.force 12 1 8 13 (.force 22 0 24 12 (.force 18 2 14 22 (.force 25 2 11 12 (.clash 18 25)))))) (.force 25 2 2 11 (.force 12 1 8 25 (.force 18 0 14 25 (.force 22 0 24 12 (.clash 18 22))))) (.clash 11 23)))))))))) (.clash 1 28) (.force 9 0 1 28 (.force 26 1 1 9 (.force 3 0 1 26 (.force 10 2 3 28 (.force 19 0 10 28 (.force 17 2 19 26 (.force 20 1 9 17 (.force 8 0 7 20 (.split 11 (.force 13 2 11 28 (.force 12 1 8 13 (.force 22 0 24 12 (.force 18 2 14 22 (.force 25 2 11 12 (.clash 18 25)))))) (.force 25 2 2 11 (.force 12 1 8 25 (.force 18 0 14 25 (.force 22 0 24 12 (.clash 18 22))))) (.clash 11 23))))))))))) (.force 5 0 21 28 (.force 27 0 21 28 (.force 11 1 23 27 (.force 13 0 11 28 (.force 25 2 2 11 (.force 12 1 13 25 (.force 8 0 7 12 (.force 18 0 14 25 (.force 22 0 24 12 (.clash 18 22))))))))))))) (.force 5 0 6 21 (.split 28 (.clash 5 28) (.force 15 0 6 28 (.split 1 (.force 9 2 1 28 (.force 26 1 1 9 (.force 3 2 1 26 (.force 10 0 3 28 (.force 19 2 10 28 (.force 17 0 19 26 (.force 20 1 9 17 (.split 7 (.clash 7 15) (.force 22 0 7 24 (.force 18 2 14 22 (.force 25 1 2 18 (.force 11 0 23 25 (.force 12 2 22 25 (.force 8 0 20 12 (.force 13 1 11 12 (.clash 13 28)))))))) (.force 8 0 7 20 (.split 11 (.force 13 2 11 28 (.force 12 1 8 13 (.force 22 0 24 12 (.force 18 2 14 22 (.force 25 2 11 12 (.clash 18 25)))))) (.force 25 2 2 11 (.force 12 1 8 25 (.force 18 0 14 25 (.force 22 0 24 12 (.clash 18 22))))) (.clash 11 23))))))))))) (.clash 1 28) (.force 9 0 1 28 (.force 26 1 1 9 (.force 3 0 1 26 (.force 10 2 3 28 (.force 19 0 10 28 (.force 17 2 19 26 (.force 20 1 9 17 (.split 7 (.clash 7 15) (.force 22 0 7 24 (.force 18 2 14 22 (.force 25 1 2 18 (.force 11 0 23 25 (.force 12 2 22 25 (.force 8 0 20 12 (.force 13 1 11 12 (.clash 13 28)))))))) (.force 8 0 7 20 (.split 11 (.force 13 2 11 28 (.force 12 1 8 13 (.force 22 0 24 12 (.force 18 2 14 22 (.force 25 2 11 12 (.clash 18 25)))))) (.force 25 2 2 11 (.force 12 1 8 25 (.force 18 0 14 25 (.force 22 0 24 12 (.clash 18 22))))) (.clash 11 23))))))))))))) (.force 27 0 21 28 (.force 11 1 23 27 (.force 13 0 11 28 (.force 25 2 2 11 (.force 12 1 13 25 (.force 18 0 14 25 (.force 22 2 12 18 (.clash 22 24))))))))))))))) (.force 18 0 4 14 (.force 23 1 2 4 (.force 21 2 0 23 (.force 24 1 2 4 (.force 22 2 18 24 (.split 6 (.clash 0 6) (.force 5 0 6 21 (.split 28 (.clash 5 28) (.force 27 0 21 28 (.force 11 2 23 27 (.force 13 0 11 28 (.force 12 1 13 22 (.force 25 1 18 11 (.clash 12 25)))))) (.force 15 0 6 28 (.force 7 1 15 22 (.split 1 (.force 9 1 1 28 (.force 26 2 1 9 (.force 3 1 1 26 (.force 10 0 3 28 (.force 19 1 10 28 (.force 17 0 19 26 (.force 20 2 9 17 (.force 8 0 7 20 (.force 12 1 8 22 (.force 13 0 12 28 (.force 11 2 13 23 (.force 25 1 18 11 (.clash 12 25))))))))))))) (.force 9 0 1 28 (.force 26 2 1 9 (.force 3 0 1 26 (.force 10 1 3 28 (.force 19 0 10 28 (.force 17 1 19 26 (.force 20 2 9 17 (.force 8 0 7 20 (.force 12 1 8 22 (.force 13 0 12 28 (.force 11 2 13 23 (.force 25 1 18 11 (.clash 12 25))))))))))))) (.clash 1 28)))))) (.force 16 0 6 24 (.force 7 1 16 22 (.force 15 0 6 7 (.split 28 (.clash 15 28) (.force 5 0 21 28 (.force 27 0 21 28 (.force 11 2 23 27 (.force 13 0 11 28 (.force 12 1 13 22 (.force 25 1 18 11 (.clash 12 25))))))) (.split 1 (.force 9 1 1 28 (.force 26 2 1 9 (.force 3 1 1 26 (.force 10 0 3 28 (.force 19 1 10 28 (.force 17 0 19 26 (.force 20 2 9 17 (.force 8 0 7 20 (.force 12 1 8 22 (.force 13 0 12 28 (.force 11 2 13 23 (.force 25 1 18 11 (.clash 12 25))))))))))))) (.force 9 0 1 28 (.force 26 2 1 9 (.force 3 0 1 26 (.force 10 1 3 28 (.force 19 0 10 28 (.force 17 1 19 26 (.force 20 2 9 17 (.force 8 0 7 20 (.force 12 1 8 22 (.force 13 0 12 28 (.force 11 2 13 23 (.force 25 1 18 11 (.clash 12 25))))))))))))) (.clash 1 28))))))))))))) (.clash 2 14) (.split 4 (.clash 0 4) (.force 23 0 2 4 (.force 24 0 2 4 (.force 16 2 14 24 (.force 6 1 0 16 (.split 7 (.force 15 2 6 7 (.split 28 (.force 5 2 6 28 (.force 21 1 23 5 (.force 27 2 21 28 (.force 11 1 23 27 (.force 13 2 11 28 (.force 25 0 2 11 (.force 12 1 13 25 (.force 8 2 7 12 (.force 18 2 14 25 (.force 22 2 24 12 (.clash 18 22))))))))))) (.split 1 (.force 9 2 1 28 (.force 26 1 1 9 (.force 3 2 1 26 (.force 10 0 3 28 (.force 19 2 10 28 (.force 17 0 19 26 (.force 20 1 9 17 (.force 8 2 7 20 (.split 11 (.clash 11 23) (.force 25 0 2 11 (.force 12 1 8 25 (.force 18 2 14 25 (.force 22 2 24 12 (.clash 18 22))))) (.force 13 0 11 28 (.force 12 1 8 13 (.force 22 2 24 12 (.force 18 0 14 22 (.force 25 0 11 12 (.clash 18 25))))))))))))))) (.clash 1 28) (.force 9 0 1 28 (.force 26 1 1 9 (.force 3 0 1 26 (.force 10 2 3 28 (.force 19 0 10 28 (.force 17 2 19 26 (.force 20 1 9 17 (.force 8 2 7 20 (.split 11 (.clash 11 23) (.force 25 0 2 11 (.force 12 1 8 25 (.force 18 2 14 25 (.force 22 2 24 12 (.clash 18 22))))) (.force 13 0 11 28 (.force 12 1 8 13 (.force 22 2 24 12 (.force 18 0 14 22 (.force 25 0 11 12 (.clash 18 25)))))))))))))))) (.clash 15 28))) (.force 22 2 7 24 (.force 18 0 14 22 (.force 25 1 2 18 (.force 11 2 23 25 (.force 12 0 22 25 (.force 8 2 7 12 (.force 13 1 11 12 (.split 28 (.force 5 2 6 28 (.force 15 2 7 28 (.force 21 1 23 5 (.force 27 0 11 21 (.clash 27 28))))) (.clash 13 28) (.force 5 0 6 28 (.force 15 0 7 28 (.split 1 (.force 9 1 1 28 (.force 20 0 8 9 (.force 26 2 1 9 (.force 3 1 1 26 (.force 10 0 3 28 (.force 17 1 20 26 (.force 19 2 10 17 (.clash 19 28)))))))) (.force 9 0 1 28 (.force 20 1 8 9 (.force 26 2 1 9 (.force 3 0 1 26 (.force 10 1 3 28 (.force 17 0 20 26 (.force 19 2 10 17 (.clash 19 28)))))))) (.clash 1 28)))))))))))) (.clash 7 16)))))) (.force 18 0 4 14 (.force 25 1 2 18 (.split 6 (.clash 0 6) (.split 11 (.force 23 1 4 11 (.force 21 2 0 23 (.force 5 0 6 21 (.force 27 1 11 21 (.force 28 2 5 27 (.force 13 1 11 28 (.force 15 0 6 28 (.split 1 (.force 9 1 1 28 (.force 26 2 1 9 (.force 3 1 1 26 (.force 10 0 3 28 (.force 19 1 10 28 (.force 17 0 19 26 (.force 20 2 9 17 (.split 7 (.clash 7 15) (.force 8 0 7 20 (.force 12 2 8 25 (.force 22 0 7 12 (.clash 18 22)))) (.force 16 0 14 7 (.force 22 1 7 18 (.force 24 1 4 16 (.clash 22 24)))))))))))) (.force 9 0 1 28 (.force 26 2 1 9 (.force 3 0 1 26 (.force 10 1 3 28 (.force 19 0 10 28 (.force 17 1 19 26 (.force 20 2 9 17 (.split 7 (.clash 7 15) (.force 8 0 7 20 (.force 12 2 8 25 (.force 22 0 7 12 (.clash 18 22)))) (.force 16 0 14 7 (.force 22 1 7 18 (.force 24 1 4 16 (.clash 22 24)))))))))))) (.clash 1 28))))))))) (.clash 11 25) (.split 12 (.force 13 1 11 12 (.split 28 (.force 5 2 6 28 (.force 15 2 6 28 (.force 21 1 0 5 (.force 23 0 11 21 (.force 27 0 11 21 (.clash 27 28)))))) (.clash 13 28) (.force 5 0 6 28 (.force 15 0 6 28 (.split 1 (.force 9 1 1 28 (.force 26 2 1 9 (.force 3 1 1 26 (.force 10 0 3 28 (.force 19 1 10 28 (.force 17 0 19 26 (.force 20 2 9 17 (.force 8 1 12 20 (.force 7 2 8 15 (.force 16 0 14 7 (.force 22 1 7 18 (.force 24 1 4 16 (.clash 22 24))))))))))))) (.force 9 0 1 28 (.force 26 2 1 9 (.force 3 0 1 26 (.force 10 1 3 28 (.force 19 0 10 28 (.force 17 1 19 26 (.force 20 2 9 17 (.force 8 1 12 20 (.force 7 2 8 15 (.force 16 0 14 7 (.force 22 1 7 18 (.force 24 1 4 16 (.clash 22 24))))))))))))) (.clash 1 28)))))) (.clash 12 25) (.force 22 1 12 18 (.force 24 0 4 22 (.force 16 2 14 24 (.force 7 0 16 22 (.force 8 1 7 12 (.force 15 2 6 7 (.split 28 (.force 5 2 6 28 (.force 13 1 12 28 (.force 21 1 0 5 (.force 23 0 11 21 (.force 27 0 11 21 (.clash 27 28)))))) (.force 13 0 12 28 (.force 27 0 11 28 (.split 1 (.force 9 2 1 28 (.force 20 0 8 9 (.force 26 1 1 9 (.force 3 2 1 26 (.force 10 0 3 28 (.force 17 2 20 26 (.force 19 1 10 17 (.clash 19 28)))))))) (.clash 1 28) (.force 9 0 1 28 (.force 20 2 8 9 (.force 26 1 1 9 (.force 3 0 1 26 (.force 10 2 3 28 (.force 17 0 20 26 (.force 19 1 10 17 (.clash 19 28))))))))))) (.clash 15 28)))))))))) (.force 16 0 6 14 (.force 24 1 4 16 (.force 22 2 18 24 (.force 7 1 16 22 (.force 12 0 22 25 (.force 8 2 7 12 (.force 15 0 6 7 (.split 28 (.clash 15 28) (.force 5 0 6 28 (.force 13 2 12 28 (.force 11 0 13 25 (.force 23 1 4 11 (.force 21 2 5 23 (.force 27 1 11 21 (.clash 27 28))))))) (.force 13 1 12 28 (.split 1 (.force 9 1 1 28 (.force 20 0 8 9 (.force 26 2 1 9 (.force 3 1 1 26 (.force 10 0 3 28 (.force 17 1 20 26 (.force 19 2 10 17 (.clash 19 28)))))))) (.force 9 0 1 28 (.force 20 1 8 9 (.force 26 2 1 9 (.force 3 0 1 26 (.force 10 1 3 28 (.force 17 0 20 26 (.force 19 2 10 17 (.clash 19 28)))))))) (.clash 1 28))))))))))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27343

theorem PEqualNP.Outside.L_lib_27343 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 14), (0, 21), (1, 3), (1, 9), (1, 26), (1, 28), (2, 14), (2, 23), (2, 24), (2, 25), (3, 10), (3, 26), (4, 18), (4, 23), (4, 24), (5, 6), (5, 21), (5, 28), (6, 15), (6, 16), (7, 8), (7, 15), (7, 16), (7, 22), (8, 12), (8, 20), (9, 20), (9, 26), (9, 28), (10, 19), (10, 28), (11, 13), (11, 23), (11, 25), (11, 27), (12, 13), (12, 22), (12, 25), (13, 28), (14, 16), (14, 18), (15, 28), (16, 24), (17, 19), (17, 20), (17, 26), (18, 22), (18, 25), (19, 28), (21, 23), (21, 27), (22, 24), (27, 28)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27343.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27343.hasEdge 0 14 = true := by decide
  have hne0 : col 0 ≠ col 14 := PEqualNP.Outside.L_lib_27343.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 0 then 0 else if col v = col 14 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27343.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27343.perm_ne (col 0) (col 14) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 0 = 0 := by simp [col']
  have hv0 : col' 14 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27343.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27343.set_agree (PEqualNP.Outside.L_lib_27343.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27343.checkCert_sound hcol' PEqualNP.Outside.L_lib_27343.mainCert PEqualNP.Outside.L_lib_27343.initAssign hinit_agree PEqualNP.Outside.L_lib_27343.mainCert_ok
