import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27348

private def edges : List (ℕ × ℕ) :=
  [(0, 6), (0, 10), (0, 22), (1, 5), (1, 6), (1, 14), (2, 5), (2, 6), (2, 14), (2, 22), (3, 4), (3, 6), (3, 7), (4, 15), (4, 19), (4, 20), (5, 21), (5, 26), (6, 8), (6, 12), (6, 16), (6, 19), (6, 24), (7, 8), (7, 15), (7, 18), (7, 23), (8, 17), (9, 11), (9, 12), (9, 24), (9, 28), (10, 11), (10, 12), (10, 13), (10, 28), (11, 23), (11, 25), (11, 26), (11, 27), (13, 15), (13, 18), (13, 22), (14, 16), (14, 25), (14, 26), (15, 21), (16, 17), (17, 18), (17, 25), (18, 28), (19, 27), (20, 21), (20, 26), (20, 27), (21, 22), (24, 27), (25, 28), (26, 28)]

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
  ((List.replicate 29 none).set 6 (some 0)).set 19 (some 1)

private def mainCert : Cert :=
  (.split 2 (.clash 2 6) (.split 14 (.split 26 (.clash 14 26) (.split 11 (.force 27 2 11 19 (.force 20 0 26 27 (.force 4 2 19 20 (.force 3 1 4 6 (.force 24 1 6 27 (.force 9 2 11 24 (.force 12 1 6 9 (.force 10 2 11 12 (.force 0 1 6 10 (.force 28 0 10 26 (.split 7 (.force 15 1 4 7 (.force 13 0 10 15 (.force 21 2 15 20 (.force 5 0 26 21 (.force 22 2 2 13 (.clash 21 22)))))) (.clash 3 7) (.force 8 1 6 7 (.force 18 1 7 28 (.force 13 0 10 18 (.force 15 1 7 13 (.force 21 2 15 20 (.force 5 0 26 21 (.force 22 2 2 13 (.clash 21 22))))))))))))))))))) (.clash 11 26) (.force 25 1 11 14 (.force 27 0 11 19 (.force 20 2 26 27 (.force 4 0 19 20 (.split 10 (.force 28 2 10 26 (.split 5 (.force 21 1 5 20 (.force 15 2 4 21 (.force 13 1 10 15 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 1 8 18 (.clash 17 25))))))))) (.clash 2 5) (.force 1 1 5 14 (.split 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 1 8 18 (.clash 17 25))))))) (.force 15 1 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22))))) (.force 12 2 10 9 (.force 24 2 27 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 1 8 18 (.clash 17 25))))))) (.force 15 1 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22))))))) (.clash 9 11))))) (.force 0 2 6 10 (.force 12 2 6 10 (.force 22 0 0 2 (.force 13 2 10 22 (.force 15 1 4 13 (.force 21 0 15 20 (.clash 21 22))))))) (.clash 10 11))))))) (.force 5 0 2 26 (.split 11 (.force 27 2 11 19 (.force 24 1 6 27 (.force 9 2 11 24 (.force 12 1 6 9 (.force 10 2 11 12 (.force 0 1 6 10 (.split 28 (.split 4 (.force 20 1 4 27 (.force 21 2 5 20 (.force 15 1 4 21 (.force 13 0 10 15 (.force 22 2 2 13 (.clash 21 22)))))) (.clash 4 19) (.force 3 1 4 6 (.split 7 (.force 15 1 4 7 (.force 13 0 10 15 (.force 21 2 5 15 (.force 22 2 2 13 (.clash 21 22))))) (.clash 3 7) (.force 8 1 6 7 (.force 18 1 7 28 (.force 13 0 10 18 (.force 15 1 7 13 (.force 21 2 5 15 (.force 22 2 2 13 (.clash 21 22)))))))))) (.force 25 2 14 28 (.split 4 (.force 20 1 4 27 (.force 21 2 5 20 (.force 15 1 4 21 (.force 13 0 10 15 (.force 18 2 13 28 (.force 7 0 15 18 (.force 22 2 2 13 (.clash 21 22)))))))) (.clash 4 19) (.force 3 1 4 6 (.split 7 (.force 15 1 4 7 (.force 13 0 10 15 (.force 18 2 13 28 (.force 21 2 5 15 (.force 22 2 2 13 (.clash 21 22)))))) (.clash 3 7) (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 1 7 17 (.clash 18 28)))))))) (.clash 9 28)))))))) (.force 25 2 11 14 (.split 10 (.force 28 1 10 26 (.split 4 (.force 20 1 4 26 (.force 21 2 5 20 (.force 15 1 4 21 (.force 13 2 10 15 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 2 8 18 (.clash 17 25)))))))))) (.clash 4 19) (.force 3 1 4 6 (.split 7 (.force 15 1 4 7 (.force 13 2 10 15 (.force 18 1 7 13 (.clash 18 28)))) (.clash 3 7) (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 1 7 17 (.clash 18 28)))))))) (.clash 10 11) (.force 0 1 6 10 (.force 12 1 6 10 (.split 28 (.force 9 2 12 28 (.force 24 1 6 9 (.split 4 (.force 20 1 4 26 (.force 21 2 5 20 (.force 15 1 4 21 (.force 13 0 10 15 (.force 22 2 2 13 (.clash 21 22)))))) (.clash 4 19) (.force 3 1 4 6 (.split 7 (.force 15 1 4 7 (.force 13 0 10 15 (.force 21 2 5 15 (.force 22 2 2 13 (.clash 21 22))))) (.clash 3 7) (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 1 7 28 (.force 13 0 10 18 (.force 15 1 7 13 (.force 21 2 5 15 (.force 22 2 2 13 (.clash 21 22))))))))))))) (.split 4 (.force 20 1 4 26 (.force 21 2 5 20 (.force 15 1 4 21 (.force 13 0 10 15 (.force 18 2 13 28 (.force 7 0 15 18 (.force 22 2 2 13 (.clash 21 22)))))))) (.clash 4 19) (.force 3 1 4 6 (.split 7 (.force 15 1 4 7 (.force 13 0 10 15 (.force 18 2 13 28 (.force 21 2 5 15 (.force 22 2 2 13 (.clash 21 22)))))) (.clash 3 7) (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 1 7 17 (.clash 18 28))))))) (.clash 10 28)))))) (.clash 11 26)))) (.clash 2 14) (.force 1 1 6 14 (.force 16 1 6 14 (.split 26 (.force 5 2 2 26 (.split 11 (.clash 11 26) (.force 25 0 11 14 (.force 17 2 16 25 (.force 8 1 6 17 (.split 7 (.force 18 1 7 17 (.force 23 2 7 11 (.force 28 2 18 26 (.force 9 0 11 28 (.force 10 0 11 28 (.force 13 2 10 18 (.force 15 1 7 13 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22)))))))))) (.clash 7 8) (.force 3 1 6 7 (.force 23 0 7 11 (.split 10 (.split 28 (.clash 10 28) (.force 18 0 17 28 (.split 4 (.force 15 1 4 7 (.force 13 2 18 15 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22))))) (.clash 3 4) (.force 20 1 4 26 (.force 21 0 5 20 (.force 15 1 7 21 (.force 13 2 18 15 (.force 22 0 2 13 (.clash 21 22)))))))) (.force 9 0 11 28 (.split 4 (.force 15 1 4 7 (.force 13 2 10 15 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22))))) (.clash 3 4) (.force 20 1 4 26 (.force 21 0 5 20 (.force 15 1 7 21 (.force 13 2 10 15 (.force 22 0 2 13 (.clash 21 22))))))))) (.clash 10 11) (.force 0 1 6 10 (.force 12 1 6 10 (.force 28 1 10 26 (.force 18 0 17 28 (.force 13 1 10 18 (.force 15 0 7 13 (.force 4 2 19 15 (.force 20 1 4 26 (.force 21 1 5 15 (.clash 20 21))))))))))))))))) (.force 27 0 11 19 (.split 10 (.split 28 (.clash 10 28) (.force 9 0 11 28 (.force 25 0 14 28 (.force 17 2 16 25 (.force 8 1 6 17 (.force 18 0 17 28 (.force 7 2 8 18 (.force 3 1 6 7 (.split 4 (.force 15 1 4 7 (.force 13 2 18 15 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22))))) (.clash 3 4) (.force 20 1 4 27 (.force 21 0 5 20 (.force 15 1 7 21 (.force 13 2 18 15 (.force 22 0 2 13 (.clash 21 22)))))))))))))) (.split 4 (.split 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 0 8 16 (.clash 17 18))))))) (.force 15 1 4 13 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22))))) (.force 12 2 10 9 (.force 24 2 27 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 0 8 16 (.clash 17 18))))))) (.force 15 1 4 13 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22))))))) (.clash 9 11)) (.clash 4 19) (.force 3 1 4 6 (.force 20 1 4 27 (.force 21 0 5 20 (.force 15 1 4 21 (.force 13 2 10 15 (.force 22 0 2 13 (.clash 21 22))))))))) (.force 0 2 6 10 (.force 12 2 6 10 (.force 22 0 0 2 (.force 13 2 10 22 (.force 21 1 5 22 (.force 15 0 13 21 (.force 4 2 15 19 (.force 3 1 4 6 (.force 7 2 3 15 (.force 8 1 6 7 (.force 20 0 4 21 (.clash 20 26)))))))))))) (.clash 10 11))))) (.split 11 (.force 25 1 11 14 (.force 27 2 11 19 (.force 20 0 26 27 (.force 4 2 19 20 (.force 3 1 4 6 (.force 24 1 6 27 (.force 9 2 11 24 (.force 12 1 6 9 (.force 10 2 11 12 (.force 0 1 6 10 (.force 28 0 10 26 (.split 7 (.force 15 1 4 7 (.force 13 0 10 15 (.force 21 2 15 20 (.force 5 0 26 21 (.force 22 2 2 13 (.clash 21 22)))))) (.clash 3 7) (.force 8 1 6 7 (.force 18 1 7 28 (.force 13 0 10 18 (.force 15 1 7 13 (.force 21 2 15 20 (.force 5 0 26 21 (.force 22 2 2 13 (.clash 21 22)))))))))))))))))))) (.clash 11 26) (.force 27 0 11 19 (.force 20 2 26 27 (.force 4 0 19 20 (.split 10 (.force 28 2 10 26 (.split 5 (.force 21 1 5 20 (.force 15 2 4 21 (.force 13 1 10 15 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 0 8 16 (.clash 17 18))))))))) (.clash 1 5) (.split 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 0 8 16 (.clash 17 18))))))) (.force 15 1 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22))))) (.force 12 2 10 9 (.force 24 2 27 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 0 8 16 (.clash 17 18))))))) (.force 15 1 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22))))))) (.clash 9 11)))) (.force 0 2 6 10 (.force 12 2 6 10 (.force 22 0 0 2 (.force 13 2 10 22 (.force 15 1 4 13 (.force 21 0 15 20 (.clash 21 22))))))) (.clash 10 11)))))) (.clash 14 26))))) (.split 14 (.split 26 (.clash 14 26) (.force 5 0 2 26 (.split 11 (.force 27 2 11 19 (.force 20 0 26 27 (.force 4 2 19 20 (.force 3 1 4 6 (.force 24 1 6 27 (.force 9 2 11 24 (.force 12 1 6 9 (.force 10 2 11 12 (.force 0 1 6 10 (.force 22 0 0 2 (.force 13 1 10 22 (.force 15 0 4 13 (.force 7 2 3 15 (.force 8 1 6 7 (.force 18 0 7 13 (.force 17 2 8 18 (.force 16 1 14 17 (.force 23 1 7 11 (.force 25 1 14 17 (.force 28 1 10 18 (.clash 25 28))))))))))))))))))))) (.clash 11 26) (.force 25 1 11 14 (.force 27 0 11 19 (.force 20 2 26 27 (.force 4 0 19 20 (.force 21 1 5 20 (.force 15 2 4 21 (.force 22 0 2 21 (.force 13 1 15 22 (.force 10 0 11 13 (.force 28 2 10 26 (.force 18 0 13 28 (.force 7 1 15 18 (.force 3 2 6 7 (.force 8 2 6 7 (.force 17 1 8 18 (.clash 17 25)))))))))))))))))) (.split 11 (.force 27 2 11 19 (.force 24 1 6 27 (.force 9 2 11 24 (.force 12 1 6 9 (.force 10 2 11 12 (.force 0 1 6 10 (.force 22 0 0 2 (.force 13 1 10 22 (.split 28 (.force 18 2 13 28 (.split 7 (.force 15 2 7 13 (.force 4 0 15 19 (.force 20 1 4 27 (.force 21 0 15 20 (.clash 21 22))))) (.force 3 2 6 7 (.force 4 0 3 19 (.force 8 2 6 7 (.force 15 2 4 13 (.force 20 1 4 27 (.force 21 0 15 20 (.clash 21 22))))))) (.clash 7 18))) (.force 25 2 14 28 (.split 4 (.force 15 2 4 13 (.force 20 1 4 27 (.force 21 0 15 20 (.clash 21 22)))) (.clash 4 19) (.force 3 1 4 6 (.force 15 0 4 13 (.force 7 2 3 15 (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 0 7 28 (.clash 17 18))))))))) (.clash 9 28)))))))))) (.force 25 2 11 14 (.split 10 (.force 28 1 10 26 (.split 4 (.force 20 1 4 26 (.split 5 (.force 21 2 5 20 (.force 15 1 4 21 (.force 13 2 10 15 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 2 8 18 (.clash 17 25))))))))) (.force 1 2 5 14 (.split 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22)))) (.force 15 1 4 13 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 2 8 18 (.clash 17 25)))))))) (.clash 9 11) (.force 12 1 10 9 (.force 24 1 6 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22)))) (.force 15 1 4 13 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 2 8 18 (.clash 17 25)))))))))))) (.clash 2 5))) (.clash 4 19) (.force 3 1 4 6 (.split 7 (.force 15 1 4 7 (.force 13 2 10 15 (.force 18 1 7 13 (.clash 18 28)))) (.clash 3 7) (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 1 7 17 (.clash 18 28)))))))) (.clash 10 11) (.force 0 1 6 10 (.force 12 1 6 10 (.force 22 0 0 2 (.force 13 1 10 22 (.split 28 (.force 9 2 12 28 (.force 18 2 13 28 (.force 24 1 6 9 (.split 7 (.force 15 2 7 13 (.force 4 0 15 19 (.force 20 1 4 26 (.force 21 0 15 20 (.clash 21 22))))) (.force 3 2 6 7 (.force 4 0 3 19 (.force 8 2 6 7 (.force 15 2 4 13 (.force 20 1 4 26 (.force 21 0 15 20 (.clash 21 22))))))) (.clash 7 18))))) (.split 4 (.force 15 2 4 13 (.force 20 1 4 26 (.force 21 0 15 20 (.clash 21 22)))) (.clash 4 19) (.force 3 1 4 6 (.force 15 0 4 13 (.force 7 2 3 15 (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 0 7 28 (.clash 17 18)))))))) (.clash 10 28)))))))) (.clash 11 26))) (.force 1 2 6 14 (.force 16 2 6 14 (.split 26 (.force 5 1 2 26 (.split 11 (.clash 11 26) (.split 10 (.split 28 (.clash 10 28) (.split 4 (.split 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22)))) (.force 15 1 4 13 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 0 8 16 (.clash 17 18)))))))) (.clash 9 11) (.force 12 1 10 9 (.force 24 1 6 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22)))) (.force 15 1 4 13 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 0 8 16 (.clash 17 18))))))))))) (.clash 4 19) (.force 3 1 4 6 (.force 20 1 4 26 (.split 7 (.force 15 1 4 7 (.force 13 2 10 15 (.force 18 1 7 13 (.clash 18 28)))) (.clash 3 7) (.force 8 1 6 7 (.force 17 0 8 16 (.force 18 1 7 17 (.clash 18 28)))))))) (.force 9 0 11 28 (.force 25 0 14 28 (.force 17 1 16 25 (.force 8 2 6 17 (.force 18 0 17 28 (.force 7 1 8 18 (.force 3 2 6 7 (.force 4 0 3 19 (.force 15 2 4 7 (.force 13 1 18 15 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22)))))))))))))) (.clash 10 11) (.force 0 1 6 10 (.force 12 1 6 10 (.force 22 0 0 2 (.force 13 1 10 22 (.force 21 2 5 22 (.force 15 0 13 21 (.force 4 2 15 19 (.force 3 1 4 6 (.force 7 2 3 15 (.force 8 1 6 7 (.force 17 0 8 16 (.force 18 0 7 13 (.clash 17 18)))))))))))))) (.force 25 0 11 14 (.force 17 1 16 25 (.force 8 2 6 17 (.force 27 0 11 19 (.split 7 (.force 18 2 7 17 (.force 23 1 7 11 (.force 28 1 18 26 (.force 9 0 11 28 (.force 10 0 11 28 (.force 13 1 10 18 (.force 15 2 7 13 (.force 4 0 15 19 (.force 21 0 5 15 (.force 22 0 2 13 (.clash 21 22))))))))))) (.force 3 2 6 7 (.force 4 0 3 19 (.force 15 2 4 7 (.force 21 0 5 15 (.force 22 1 2 21 (.force 0 2 6 22 (.force 13 0 15 22 (.force 10 1 11 13 (.force 12 2 6 10 (.force 18 2 17 13 (.force 23 0 7 11 (.force 28 0 10 18 (.clash 25 28))))))))))))) (.clash 7 8)))))))) (.clash 14 26) (.split 11 (.force 25 2 11 14 (.force 27 2 11 19 (.force 24 1 6 27 (.force 9 2 11 24 (.force 12 1 6 9 (.force 10 2 11 12 (.force 0 1 6 10 (.force 22 0 0 2 (.force 13 1 10 22 (.split 28 (.force 18 2 13 28 (.split 7 (.force 15 2 7 13 (.force 4 0 15 19 (.force 20 1 4 27 (.force 21 0 15 20 (.clash 21 22))))) (.force 3 2 6 7 (.force 4 0 3 19 (.force 8 2 6 7 (.force 15 2 4 13 (.force 20 1 4 27 (.force 21 0 15 20 (.clash 21 22))))))) (.clash 7 18))) (.split 4 (.force 15 2 4 13 (.force 20 1 4 27 (.force 21 0 15 20 (.clash 21 22)))) (.clash 4 19) (.force 3 1 4 6 (.force 15 0 4 13 (.force 7 2 3 15 (.force 8 1 6 7 (.force 17 0 8 25 (.force 18 0 7 28 (.clash 17 18)))))))) (.clash 9 28))))))))))) (.split 10 (.force 28 1 10 26 (.split 4 (.force 20 1 4 26 (.split 5 (.force 21 2 5 20 (.force 15 1 4 21 (.force 13 2 10 15 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 0 8 16 (.clash 17 18))))))))) (.split 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22)))) (.force 15 1 4 13 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 0 8 16 (.clash 17 18)))))))) (.clash 9 11) (.force 12 1 10 9 (.force 24 1 6 9 (.split 13 (.clash 10 13) (.force 15 2 4 13 (.force 21 0 20 15 (.force 22 0 2 13 (.clash 21 22)))) (.force 15 1 4 13 (.force 18 0 13 28 (.force 7 2 15 18 (.force 3 1 6 7 (.force 8 1 6 7 (.force 17 0 8 16 (.clash 17 18))))))))))) (.clash 1 5))) (.clash 4 19) (.force 3 1 4 6 (.split 7 (.force 15 1 4 7 (.force 13 2 10 15 (.force 18 1 7 13 (.clash 18 28)))) (.clash 3 7) (.force 8 1 6 7 (.force 17 0 8 16 (.force 18 1 7 17 (.clash 18 28)))))))) (.clash 10 11) (.force 0 1 6 10 (.force 12 1 6 10 (.force 22 0 0 2 (.force 13 1 10 22 (.split 28 (.force 9 2 12 28 (.force 18 2 13 28 (.force 24 1 6 9 (.force 25 2 14 28 (.split 7 (.force 15 2 7 13 (.force 4 0 15 19 (.force 20 1 4 26 (.force 21 0 15 20 (.clash 21 22))))) (.force 3 2 6 7 (.force 4 0 3 19 (.force 8 2 6 7 (.force 15 2 4 13 (.force 20 1 4 26 (.force 21 0 15 20 (.clash 21 22))))))) (.clash 7 18)))))) (.split 4 (.force 15 2 4 13 (.force 20 1 4 26 (.force 21 0 15 20 (.clash 21 22)))) (.clash 4 19) (.force 3 1 4 6 (.force 15 0 4 13 (.force 7 2 3 15 (.force 8 1 6 7 (.force 17 0 8 16 (.force 18 0 7 28 (.clash 17 18)))))))) (.clash 10 28))))))) (.clash 11 26))))) (.clash 2 14)))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27348

theorem PEqualNP.Outside.L_lib_27348 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 10), (0, 22), (1, 5), (1, 6), (1, 14), (2, 5), (2, 6), (2, 14), (2, 22), (3, 4), (3, 6), (3, 7), (4, 15), (4, 19), (4, 20), (5, 21), (5, 26), (6, 8), (6, 12), (6, 16), (6, 19), (6, 24), (7, 8), (7, 15), (7, 18), (7, 23), (8, 17), (9, 11), (9, 12), (9, 24), (9, 28), (10, 11), (10, 12), (10, 13), (10, 28), (11, 23), (11, 25), (11, 26), (11, 27), (13, 15), (13, 18), (13, 22), (14, 16), (14, 25), (14, 26), (15, 21), (16, 17), (17, 18), (17, 25), (18, 28), (19, 27), (20, 21), (20, 26), (20, 27), (21, 22), (24, 27), (25, 28), (26, 28)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27348.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27348.hasEdge 6 19 = true := by decide
  have hne0 : col 6 ≠ col 19 := PEqualNP.Outside.L_lib_27348.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 6 then 0 else if col v = col 19 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27348.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27348.perm_ne (col 6) (col 19) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 6 = 0 := by simp [col']
  have hv0 : col' 19 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27348.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27348.set_agree (PEqualNP.Outside.L_lib_27348.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27348.checkCert_sound hcol' PEqualNP.Outside.L_lib_27348.mainCert PEqualNP.Outside.L_lib_27348.initAssign hinit_agree PEqualNP.Outside.L_lib_27348.mainCert_ok
