import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27352

private def edges : List (ℕ × ℕ) :=
  [(0, 5), (0, 13), (1, 4), (1, 15), (1, 27), (1, 29), (2, 4), (2, 5), (2, 22), (2, 29), (3, 7), (3, 11), (3, 17), (3, 20), (3, 23), (4, 21), (4, 24), (5, 9), (5, 13), (5, 14), (5, 19), (6, 9), (6, 10), (6, 11), (6, 17), (7, 8), (7, 26), (8, 14), (8, 20), (8, 27), (9, 16), (9, 22), (10, 22), (10, 25), (10, 28), (11, 16), (12, 14), (12, 18), (14, 16), (14, 18), (14, 24), (15, 25), (15, 26), (15, 28), (16, 20), (17, 28), (19, 21), (19, 24), (19, 29), (21, 22), (21, 25), (23, 26), (23, 28), (24, 27), (25, 29), (26, 27)]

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
  ((List.replicate 30 none).set 1 (some 0)).set 4 (some 1)

private def mainCert : Cert :=
  (.split 2 (.split 5 (.clash 2 5) (.split 14 (.force 24 2 4 14 (.force 19 0 5 24 (.force 21 2 4 19 (.force 22 1 2 21 (.force 27 1 1 24 (.force 8 2 14 27 (.split 9 (.split 6 (.clash 6 9) (.split 10 (.force 25 1 10 21 (.force 15 2 1 25 (.force 26 0 15 27 (.force 7 1 8 26 (.force 28 1 10 15 (.force 23 2 26 28 (.force 3 0 7 23 (.force 11 2 3 6 (.force 16 1 14 11 (.force 17 2 3 28 (.force 20 1 3 8 (.clash 16 20)))))))))))) (.clash 6 10) (.split 15 (.clash 1 15) (.force 25 0 21 15 (.force 28 0 10 15 (.force 17 2 6 28 (.split 3 (.force 7 1 3 8 (.force 11 2 3 6 (.force 16 1 14 11 (.force 20 1 3 8 (.clash 16 20))))) (.force 7 0 3 8 (.force 20 0 3 8 (.force 23 2 3 28 (.force 26 2 7 27 (.clash 23 26))))) (.clash 3 17))))) (.force 26 0 15 27 (.force 7 1 8 26 (.split 3 (.force 11 2 3 6 (.force 16 1 14 11 (.force 17 2 3 6 (.force 20 1 3 8 (.clash 16 20))))) (.clash 3 7) (.force 11 0 3 6 (.force 17 0 3 6 (.force 23 1 3 26 (.force 28 1 15 17 (.clash 23 28)))))))))) (.force 10 0 6 22 (.force 25 1 10 21 (.force 15 2 1 25 (.force 26 0 15 27 (.force 7 1 8 26 (.force 28 1 10 15 (.force 17 0 6 28 (.force 3 2 7 17 (.force 23 1 3 26 (.clash 23 28))))))))))) (.clash 5 9) (.force 16 1 9 14 (.force 20 0 8 16 (.split 3 (.clash 3 20) (.force 7 0 3 8 (.force 26 2 7 27 (.force 15 1 1 26 (.force 23 0 3 26 (.force 25 0 15 21 (.force 10 2 22 25 (.force 28 0 10 15 (.clash 23 28)))))))) (.force 11 0 3 16 (.force 6 1 9 11 (.force 17 0 3 6 (.split 10 (.force 25 1 10 21 (.force 15 2 1 25 (.force 26 0 15 27 (.force 7 1 8 26 (.force 23 1 3 26 (.force 28 1 17 15 (.clash 23 28))))))) (.clash 6 10) (.force 28 1 10 17 (.force 15 2 1 28 (.force 23 0 3 28 (.force 26 1 15 23 (.clash 26 27))))))))))))))))))) (.clash 5 14) (.force 24 0 4 14 (.force 19 2 5 24 (.force 21 0 4 19 (.force 29 1 2 19 (.force 25 2 21 29 (.force 15 1 1 25 (.split 8 (.split 9 (.force 16 1 9 14 (.force 20 2 8 16 (.split 3 (.force 11 2 3 16 (.force 6 1 9 11 (.force 10 0 6 25 (.force 17 2 3 6 (.force 28 2 10 15 (.clash 17 28)))))) (.force 7 2 3 8 (.force 26 0 7 15 (.force 23 2 3 26 (.force 28 0 15 23 (.force 10 1 25 28 (.force 6 2 9 10 (.force 11 0 16 6 (.force 17 0 3 6 (.clash 17 28))))))))) (.clash 3 20)))) (.clash 5 9) (.force 22 1 21 9 (.force 10 0 22 25 (.force 6 1 9 10 (.force 28 2 10 15 (.force 17 0 6 28 (.split 3 (.clash 3 17) (.force 7 2 3 8 (.force 20 2 3 8 (.force 23 0 3 28 (.force 26 0 7 15 (.clash 23 26))))) (.force 7 1 3 8 (.force 11 0 3 6 (.force 16 1 14 11 (.force 20 1 3 8 (.clash 16 20)))))))))))) (.force 27 2 24 8 (.force 26 0 15 27 (.force 7 2 8 26 (.split 3 (.force 20 2 3 8 (.split 9 (.force 16 1 9 20 (.force 11 2 3 16 (.force 6 1 9 11 (.force 10 0 6 25 (.force 17 2 3 6 (.force 28 2 10 15 (.clash 17 28))))))) (.clash 5 9) (.force 22 1 21 9 (.force 10 0 22 25 (.force 6 1 9 10 (.force 11 2 3 6 (.force 17 2 3 6 (.force 28 2 10 15 (.clash 17 28))))))))) (.force 23 2 3 26 (.force 28 0 15 23 (.force 10 1 25 28 (.force 17 2 3 28 (.force 6 0 10 17 (.force 9 2 5 6 (.force 11 2 3 6 (.force 22 1 21 9 (.clash 10 22))))))))) (.clash 3 7))))) (.clash 8 14))))))))) (.split 14 (.force 24 2 4 14 (.force 27 1 1 24 (.force 8 2 14 27 (.split 9 (.split 6 (.clash 6 9) (.split 10 (.split 15 (.clash 1 15) (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 24 21 (.force 28 2 10 15 (.force 17 0 6 28 (.force 29 2 2 19 (.clash 25 29))))))) (.force 25 1 10 15 (.force 26 0 15 27 (.force 7 1 8 26 (.force 28 1 10 15 (.force 23 2 26 28 (.force 3 0 7 23 (.force 11 2 3 6 (.force 16 1 14 11 (.force 17 2 3 28 (.force 20 1 3 8 (.clash 16 20)))))))))))) (.clash 6 10) (.force 22 1 9 10 (.split 15 (.clash 1 15) (.force 25 0 10 15 (.force 21 2 22 25 (.force 28 0 10 15 (.force 17 2 6 28 (.split 3 (.force 7 1 3 8 (.force 11 2 3 6 (.force 16 1 14 11 (.force 20 1 3 8 (.clash 16 20))))) (.force 7 0 3 8 (.force 20 0 3 8 (.force 23 2 3 28 (.force 26 2 7 27 (.clash 23 26))))) (.clash 3 17)))))) (.force 26 0 15 27 (.force 7 1 8 26 (.split 3 (.force 11 2 3 6 (.force 16 1 14 11 (.force 17 2 3 6 (.force 20 1 3 8 (.clash 16 20))))) (.clash 3 7) (.force 11 0 3 6 (.force 17 0 3 6 (.force 23 1 3 26 (.force 28 1 15 17 (.clash 23 28))))))))))) (.split 10 (.split 15 (.clash 1 15) (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 24 21 (.force 28 2 10 15 (.force 29 2 2 19 (.clash 25 29)))))) (.force 25 1 10 15 (.force 26 0 15 27 (.force 7 1 8 26 (.force 28 1 10 15 (.force 17 0 6 28 (.force 3 2 7 17 (.force 23 1 3 26 (.clash 23 28))))))))) (.force 22 2 9 10 (.force 21 0 4 22 (.force 19 1 24 21 (.force 25 2 10 21 (.force 15 1 1 25 (.force 29 2 2 19 (.clash 25 29))))))) (.clash 6 10))) (.force 16 2 9 14 (.force 22 2 2 9 (.force 21 0 4 22 (.force 19 1 24 21 (.force 29 2 2 19 (.force 25 1 21 29 (.force 10 0 22 25 (.force 6 2 9 10 (.force 15 2 1 25 (.force 26 0 15 27 (.force 7 1 8 26 (.force 28 1 10 15 (.force 17 0 6 28 (.force 3 2 7 17 (.force 23 1 3 26 (.clash 23 28)))))))))))))))) (.clash 5 9))))) (.split 8 (.split 9 (.force 16 2 9 14 (.force 20 1 8 16 (.split 3 (.force 11 1 3 16 (.force 6 2 9 11 (.force 17 1 3 6 (.split 10 (.force 28 2 10 17 (.force 15 1 1 28 (.force 23 1 3 28 (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 5 21 (.force 29 2 2 19 (.clash 25 29)))))))) (.force 22 2 9 10 (.force 21 0 4 22 (.force 19 1 5 21 (.force 25 2 10 21 (.force 15 1 1 25 (.force 29 2 2 19 (.clash 25 29))))))) (.clash 6 10))))) (.clash 3 20) (.force 7 1 3 8 (.split 6 (.clash 6 9) (.force 11 0 16 6 (.force 17 0 3 6 (.split 10 (.split 15 (.clash 1 15) (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 5 21 (.force 28 2 17 15 (.force 29 2 2 19 (.clash 25 29)))))) (.force 25 1 10 15 (.force 26 0 7 15 (.force 23 1 3 26 (.force 28 1 17 15 (.clash 23 28)))))) (.clash 6 10) (.force 22 1 9 10 (.force 28 1 10 17 (.force 15 2 1 28 (.force 23 0 3 28 (.force 26 0 7 15 (.clash 23 26))))))))) (.split 10 (.split 15 (.clash 1 15) (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 5 21 (.force 28 2 10 15 (.force 29 2 2 19 (.clash 25 29)))))) (.force 25 1 10 15 (.force 26 0 7 15 (.force 23 1 3 26 (.force 28 1 10 15 (.clash 23 28)))))) (.force 22 2 9 10 (.force 21 0 4 22 (.force 19 1 5 21 (.force 25 2 10 21 (.force 15 1 1 25 (.force 29 2 2 19 (.clash 25 29))))))) (.clash 6 10))))))) (.force 22 2 2 9 (.force 21 0 4 22 (.force 19 1 5 21 (.force 29 2 2 19 (.force 25 1 21 29 (.force 10 0 22 25 (.force 6 2 9 10 (.force 15 2 1 25 (.force 28 1 10 15 (.force 17 0 6 28 (.split 3 (.clash 3 17) (.force 7 2 3 8 (.force 11 0 3 6 (.force 16 2 14 11 (.force 20 2 3 8 (.clash 16 20))))) (.force 7 1 3 8 (.force 20 1 3 8 (.force 23 0 3 28 (.force 26 0 7 15 (.clash 23 26)))))))))))))))) (.clash 5 9)) (.clash 8 14) (.force 27 1 1 8 (.split 9 (.force 16 2 9 14 (.split 6 (.clash 6 9) (.force 11 0 6 16 (.split 3 (.clash 3 11) (.force 7 0 3 8 (.force 20 0 3 16 (.force 26 2 7 27 (.force 15 1 1 26 (.force 23 0 3 26 (.force 28 2 15 23 (.force 10 0 6 28 (.force 17 0 6 28 (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 5 21 (.force 29 2 2 19 (.clash 25 29))))))))))))) (.force 17 0 3 6 (.split 10 (.split 15 (.clash 1 15) (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 5 21 (.force 28 2 17 15 (.force 29 2 2 19 (.clash 25 29)))))) (.force 25 1 10 15 (.force 26 0 15 27 (.force 7 1 8 26 (.force 23 1 3 26 (.force 28 1 17 15 (.clash 23 28))))))) (.clash 6 10) (.force 22 1 9 10 (.force 28 1 10 17 (.force 15 2 1 28 (.force 23 0 3 28 (.force 26 1 15 23 (.clash 26 27)))))))))) (.split 10 (.split 15 (.clash 1 15) (.force 25 2 10 15 (.force 21 0 4 25 (.force 19 1 5 21 (.force 28 2 10 15 (.force 29 2 2 19 (.clash 25 29)))))) (.force 25 1 10 15 (.force 26 0 15 27 (.force 7 1 8 26 (.force 28 1 10 15 (.force 17 0 6 28 (.force 3 2 7 17 (.force 23 1 3 26 (.clash 23 28))))))))) (.force 22 2 9 10 (.force 21 0 4 22 (.force 19 1 5 21 (.force 25 2 10 21 (.force 15 1 1 25 (.force 29 2 2 19 (.clash 25 29))))))) (.clash 6 10)))) (.force 22 2 2 9 (.force 21 0 4 22 (.force 19 1 5 21 (.force 29 2 2 19 (.force 25 1 21 29 (.force 10 0 22 25 (.force 6 2 9 10 (.force 15 2 1 25 (.force 26 0 15 27 (.force 7 1 8 26 (.force 28 1 10 15 (.force 17 0 6 28 (.force 3 2 7 17 (.force 23 1 3 26 (.clash 23 28))))))))))))))) (.clash 5 9)))) (.clash 5 14))) (.clash 2 4) (.force 29 1 1 2 (.split 5 (.force 19 2 5 29 (.force 21 0 4 19 (.force 22 1 2 21 (.force 9 2 5 22 (.force 24 0 4 19 (.force 25 2 21 29 (.force 10 0 22 25 (.force 6 1 9 10 (.force 15 1 1 25 (.force 28 2 10 15 (.force 17 0 6 28 (.split 14 (.clash 5 14) (.force 16 0 9 14 (.force 11 2 6 16 (.force 3 1 11 17 (.force 20 2 3 16 (.force 8 0 14 20 (.force 7 2 3 8 (.force 23 0 3 28 (.force 26 0 7 15 (.clash 23 26))))))))) (.split 3 (.clash 3 17) (.force 23 0 3 28 (.force 26 2 15 23 (.force 7 0 3 26 (.force 8 1 7 14 (.force 27 2 24 8 (.clash 26 27)))))) (.force 11 0 3 6 (.force 16 1 14 11 (.force 20 0 3 16 (.force 8 1 14 20 (.force 7 0 3 8 (.force 26 2 7 15 (.force 27 2 24 8 (.clash 26 27))))))))))))))))))))) (.split 14 (.force 24 2 4 14 (.force 19 0 29 24 (.force 21 2 4 19 (.force 25 0 21 29 (.force 27 1 1 24 (.force 8 2 14 27 (.split 9 (.force 22 1 21 9 (.force 10 2 22 25 (.force 6 1 9 10 (.split 15 (.clash 1 15) (.force 28 0 10 15 (.force 17 2 6 28 (.split 3 (.force 7 1 3 8 (.force 11 2 3 6 (.force 16 1 14 11 (.force 20 1 3 8 (.clash 16 20))))) (.force 7 0 3 8 (.force 20 0 3 8 (.force 23 2 3 28 (.force 26 2 7 27 (.clash 23 26))))) (.clash 3 17)))) (.force 26 0 15 27 (.force 7 1 8 26 (.split 3 (.force 11 2 3 6 (.force 16 1 14 11 (.force 17 2 3 6 (.force 20 1 3 8 (.clash 16 20))))) (.clash 3 7) (.force 11 0 3 6 (.force 17 0 3 6 (.force 23 1 3 26 (.force 28 1 15 17 (.clash 23 28)))))))))))) (.clash 5 9) (.force 16 1 9 14 (.force 20 0 8 16 (.split 3 (.clash 3 20) (.force 7 0 3 8 (.force 26 2 7 27 (.force 15 1 25 26 (.force 23 0 3 26 (.force 28 2 15 23 (.force 10 1 25 28 (.force 6 0 9 10 (.force 11 2 16 6 (.force 17 2 3 6 (.clash 17 28)))))))))) (.force 11 0 3 16 (.force 6 1 9 11 (.force 10 2 6 25 (.force 17 0 3 6 (.force 28 1 10 17 (.force 15 2 25 28 (.force 23 0 3 28 (.force 26 1 15 23 (.clash 26 27))))))))))))))))))) (.clash 5 14) (.force 24 0 4 14 (.force 19 2 29 24 (.force 21 0 4 19 (.force 22 1 2 21 (.force 25 2 21 29 (.force 10 0 22 25 (.force 15 1 1 25 (.force 28 2 10 15 (.split 6 (.clash 6 10) (.force 17 0 6 28 (.split 3 (.clash 3 17) (.force 23 0 3 28 (.force 26 2 15 23 (.force 7 0 3 26 (.force 8 1 7 14 (.force 27 2 24 8 (.clash 26 27)))))) (.force 11 0 3 6 (.force 16 1 11 14 (.force 20 0 3 16 (.force 8 1 14 20 (.force 7 0 3 8 (.force 26 2 7 15 (.force 27 2 24 8 (.clash 26 27)))))))))) (.force 9 0 22 6 (.force 16 1 9 14 (.force 11 0 6 16 (.split 3 (.clash 3 11) (.force 17 0 3 28 (.force 23 0 3 28 (.force 26 2 15 23 (.force 7 0 3 26 (.force 8 1 7 14 (.force 27 2 24 8 (.clash 26 27))))))) (.force 20 0 3 16 (.force 8 1 14 20 (.force 7 0 3 8 (.force 26 2 7 15 (.force 27 2 24 8 (.clash 26 27)))))))))))))))))))) (.clash 2 5))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27352

theorem PEqualNP.Outside.L_lib_27352 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 13), (1, 4), (1, 15), (1, 27), (1, 29), (2, 4), (2, 5), (2, 22), (2, 29), (3, 7), (3, 11), (3, 17), (3, 20), (3, 23), (4, 21), (4, 24), (5, 9), (5, 13), (5, 14), (5, 19), (6, 9), (6, 10), (6, 11), (6, 17), (7, 8), (7, 26), (8, 14), (8, 20), (8, 27), (9, 16), (9, 22), (10, 22), (10, 25), (10, 28), (11, 16), (12, 14), (12, 18), (14, 16), (14, 18), (14, 24), (15, 25), (15, 26), (15, 28), (16, 20), (17, 28), (19, 21), (19, 24), (19, 29), (21, 22), (21, 25), (23, 26), (23, 28), (24, 27), (25, 29), (26, 27)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27352.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27352.hasEdge 1 4 = true := by decide
  have hne0 : col 1 ≠ col 4 := PEqualNP.Outside.L_lib_27352.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 1 then 0 else if col v = col 4 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27352.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27352.perm_ne (col 1) (col 4) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 1 = 0 := by simp [col']
  have hv0 : col' 4 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 30 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 30
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27352.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27352.set_agree (PEqualNP.Outside.L_lib_27352.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27352.checkCert_sound hcol' PEqualNP.Outside.L_lib_27352.mainCert PEqualNP.Outside.L_lib_27352.initAssign hinit_agree PEqualNP.Outside.L_lib_27352.mainCert_ok
