import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27338

private def edges : List (ℕ × ℕ) :=
  [(0, 3), (0, 11), (0, 13), (1, 4), (1, 5), (1, 12), (1, 22), (2, 4), (2, 7), (2, 9), (3, 4), (3, 8), (3, 12), (3, 19), (4, 26), (5, 14), (5, 15), (5, 26), (6, 11), (6, 13), (6, 19), (6, 20), (7, 17), (7, 18), (7, 26), (8, 11), (8, 20), (9, 16), (9, 17), (9, 20), (9, 21), (9, 25), (9, 27), (10, 21), (10, 23), (10, 27), (10, 28), (12, 23), (12, 27), (13, 20), (14, 16), (14, 21), (14, 28), (15, 16), (15, 22), (15, 25), (17, 24), (18, 23), (18, 24), (18, 28), (19, 20), (22, 23), (22, 24), (24, 25), (26, 28)]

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
  ((List.replicate 29 none).set 9 (some 0)).set 25 (some 1)

private def mainCert : Cert :=
  (.split 20 (.clash 9 20) (.split 6 (.force 13 2 6 20 (.force 19 2 6 20 (.split 3 (.force 0 1 3 13 (.force 8 2 3 20 (.force 11 2 0 6 (.clash 8 11)))) (.force 0 0 3 13 (.split 4 (.split 1 (.clash 1 4) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 22 0 1 15 (.force 24 2 22 25 (.force 17 1 9 24 (.split 7 (.force 18 1 7 24 (.force 23 2 18 22 (.force 10 0 21 23 (.force 12 0 3 23 (.force 28 1 10 14 (.clash 18 28)))))) (.clash 7 17) (.force 2 1 9 7 (.force 26 1 5 7 (.force 28 0 14 26 (.force 10 2 21 28 (.force 18 1 24 28 (.force 23 0 10 18 (.clash 22 23))))))))))))))) (.clash 1 5) (.force 15 0 5 25 (.force 22 2 1 15 (.force 24 0 22 25 (.force 26 1 4 5 (.split 7 (.split 12 (.force 23 1 12 22 (.force 18 2 24 23 (.force 28 0 18 26 (.force 10 2 23 28 (.force 14 1 5 28 (.force 16 2 15 14 (.force 21 1 9 10 (.clash 14 21)))))))) (.clash 1 12) (.force 27 1 9 12 (.split 10 (.force 23 1 10 22 (.force 18 2 24 23 (.force 28 1 10 18 (.clash 26 28)))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 26 28))))))) (.clash 7 26) (.force 2 1 9 7 (.force 17 1 7 24 (.force 18 1 7 24 (.force 23 0 18 22 (.force 12 2 3 23 (.force 27 1 9 12 (.force 10 2 23 27 (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 18 28))))))))))))))))) (.force 12 0 1 3 (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.split 10 (.force 28 1 10 14 (.force 26 2 5 28 (.split 7 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25))))) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 28 24 (.force 22 1 15 24 (.force 23 1 12 18 (.clash 22 23))))))) (.clash 7 26)))) (.clash 10 21) (.force 23 1 10 12 (.force 22 0 15 23 (.force 24 2 22 25 (.force 17 1 9 24 (.force 18 0 23 24 (.force 7 2 17 18 (.force 2 1 9 7 (.force 26 1 5 7 (.force 27 1 12 10 (.force 28 1 14 18 (.clash 26 28)))))))))))))))) (.force 26 2 4 5 (.split 7 (.split 14 (.force 28 1 14 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 16 1 14 15 (.force 24 1 18 22 (.clash 24 25)))))))) (.clash 5 14) (.force 16 1 9 14 (.force 21 1 9 14 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25)))))))))) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 1 24 (.force 23 1 12 18 (.clash 22 23))))))) (.clash 7 26))) (.clash 1 5)))) (.clash 3 4) (.force 2 1 4 9 (.split 1 (.force 12 2 1 3 (.force 27 1 9 12 (.split 5 (.clash 1 5) (.force 26 0 4 5 (.force 7 2 2 26 (.force 17 1 7 9 (.split 10 (.force 23 1 10 12 (.force 18 0 7 23 (.force 22 2 1 23 (.force 15 0 25 22 (.force 24 2 25 18 (.clash 22 24)))))) (.clash 10 27) (.force 21 1 9 10 (.force 28 1 10 26 (.force 18 0 7 28 (.force 23 1 12 18 (.force 22 2 1 23 (.force 15 0 25 22 (.force 24 2 25 18 (.clash 22 24)))))))))))) (.force 15 0 5 25 (.split 7 (.force 26 1 5 7 (.split 10 (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 2 15 23 (.force 24 0 22 25 (.force 28 1 10 18 (.clash 26 28)))))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 26 28)))))) (.clash 2 7) (.force 17 1 7 9 (.split 10 (.force 23 1 10 12 (.force 18 0 7 23 (.force 22 2 15 23 (.force 24 2 25 18 (.clash 22 24))))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.force 18 0 7 28 (.force 23 1 12 18 (.force 22 2 15 23 (.force 24 2 25 18 (.clash 22 24))))))))))))))) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 22 0 1 15 (.force 24 2 22 25 (.force 17 1 9 24 (.force 26 1 4 5 (.force 28 0 14 26 (.force 10 2 21 28 (.force 18 1 24 28 (.force 23 0 10 18 (.clash 22 23))))))))))))) (.clash 1 5) (.force 15 0 5 25 (.force 22 2 1 15 (.force 24 0 22 25 (.split 7 (.force 26 1 5 7 (.split 12 (.force 23 1 12 22 (.force 18 2 24 23 (.force 28 0 18 26 (.force 10 2 23 28 (.force 14 1 5 28 (.force 16 2 15 14 (.force 21 1 9 10 (.clash 14 21)))))))) (.clash 1 12) (.force 27 1 9 12 (.split 10 (.force 23 1 10 22 (.force 18 2 24 23 (.force 28 1 10 18 (.clash 26 28)))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 26 28)))))))) (.clash 2 7) (.force 17 1 7 24 (.force 18 1 7 24 (.force 23 0 18 22 (.force 12 2 3 23 (.force 27 1 9 12 (.force 10 2 23 27 (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 18 28))))))))))))))) (.clash 1 4))))) (.clash 3 19)))) (.clash 6 20) (.force 13 0 6 20 (.force 19 0 6 20 (.split 3 (.clash 3 19) (.force 0 2 3 13 (.split 4 (.split 1 (.clash 1 4) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 22 0 1 15 (.force 24 2 22 25 (.force 17 1 9 24 (.split 7 (.force 18 1 7 24 (.force 23 2 18 22 (.force 10 0 21 23 (.force 12 0 3 23 (.force 28 1 10 14 (.clash 18 28)))))) (.clash 7 17) (.force 2 1 9 7 (.force 26 1 5 7 (.force 28 0 14 26 (.force 10 2 21 28 (.force 18 1 24 28 (.force 23 0 10 18 (.clash 22 23))))))))))))))) (.clash 1 5) (.force 15 0 5 25 (.force 22 2 1 15 (.force 24 0 22 25 (.force 26 1 4 5 (.split 7 (.split 12 (.force 23 1 12 22 (.force 18 2 24 23 (.force 28 0 18 26 (.force 10 2 23 28 (.force 14 1 5 28 (.force 16 2 15 14 (.force 21 1 9 10 (.clash 14 21)))))))) (.clash 1 12) (.force 27 1 9 12 (.split 10 (.force 23 1 10 22 (.force 18 2 24 23 (.force 28 1 10 18 (.clash 26 28)))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 26 28))))))) (.clash 7 26) (.force 2 1 9 7 (.force 17 1 7 24 (.force 18 1 7 24 (.force 23 0 18 22 (.force 12 2 3 23 (.force 27 1 9 12 (.force 10 2 23 27 (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 18 28))))))))))))))))) (.force 12 0 1 3 (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.split 10 (.force 28 1 10 14 (.force 26 2 5 28 (.split 7 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25))))) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 28 24 (.force 22 1 15 24 (.force 23 1 12 18 (.clash 22 23))))))) (.clash 7 26)))) (.clash 10 21) (.force 23 1 10 12 (.force 22 0 15 23 (.force 24 2 22 25 (.force 17 1 9 24 (.force 18 0 23 24 (.force 7 2 17 18 (.force 2 1 9 7 (.force 26 1 5 7 (.force 27 1 12 10 (.force 28 1 14 18 (.clash 26 28)))))))))))))))) (.force 26 2 4 5 (.split 7 (.split 14 (.force 28 1 14 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 16 1 14 15 (.force 24 1 18 22 (.clash 24 25)))))))) (.clash 5 14) (.force 16 1 9 14 (.force 21 1 9 14 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25)))))))))) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 1 24 (.force 23 1 12 18 (.clash 22 23))))))) (.clash 7 26))) (.clash 1 5)))) (.clash 3 4) (.force 2 1 4 9 (.split 1 (.force 12 2 1 3 (.force 27 1 9 12 (.split 5 (.clash 1 5) (.force 26 0 4 5 (.force 7 2 2 26 (.force 17 1 7 9 (.split 10 (.force 23 1 10 12 (.force 18 0 7 23 (.force 22 2 1 23 (.force 15 0 25 22 (.force 24 2 25 18 (.clash 22 24)))))) (.clash 10 27) (.force 21 1 9 10 (.force 28 1 10 26 (.force 18 0 7 28 (.force 23 1 12 18 (.force 22 2 1 23 (.force 15 0 25 22 (.force 24 2 25 18 (.clash 22 24)))))))))))) (.force 15 0 5 25 (.split 7 (.force 26 1 5 7 (.split 10 (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 2 15 23 (.force 24 0 22 25 (.force 28 1 10 18 (.clash 26 28)))))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 26 28)))))) (.clash 2 7) (.force 17 1 7 9 (.split 10 (.force 23 1 10 12 (.force 18 0 7 23 (.force 22 2 15 23 (.force 24 2 25 18 (.clash 22 24))))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.force 18 0 7 28 (.force 23 1 12 18 (.force 22 2 15 23 (.force 24 2 25 18 (.clash 22 24))))))))))))))) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 22 0 1 15 (.force 24 2 22 25 (.force 17 1 9 24 (.force 26 1 4 5 (.force 28 0 14 26 (.force 10 2 21 28 (.force 18 1 24 28 (.force 23 0 10 18 (.clash 22 23))))))))))))) (.clash 1 5) (.force 15 0 5 25 (.force 22 2 1 15 (.force 24 0 22 25 (.split 7 (.force 26 1 5 7 (.split 12 (.force 23 1 12 22 (.force 18 2 24 23 (.force 28 0 18 26 (.force 10 2 23 28 (.force 14 1 5 28 (.force 16 2 15 14 (.force 21 1 9 10 (.clash 14 21)))))))) (.clash 1 12) (.force 27 1 9 12 (.split 10 (.force 23 1 10 22 (.force 18 2 24 23 (.force 28 1 10 18 (.clash 26 28)))) (.clash 10 27) (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 26 28)))))))) (.clash 2 7) (.force 17 1 7 24 (.force 18 1 7 24 (.force 23 0 18 22 (.force 12 2 3 23 (.force 27 1 9 12 (.force 10 2 23 27 (.force 21 1 9 10 (.force 14 0 5 21 (.force 28 1 10 14 (.clash 18 28))))))))))))))) (.clash 1 4))))) (.force 0 1 3 13 (.force 8 0 3 20 (.force 11 0 0 6 (.clash 8 11)))))))) (.split 6 (.force 13 1 6 20 (.force 19 1 6 20 (.split 3 (.force 0 2 3 13 (.force 8 1 3 20 (.force 11 1 0 6 (.clash 8 11)))) (.clash 3 19) (.force 0 0 3 13 (.split 4 (.split 1 (.clash 1 4) (.force 12 0 1 3 (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 22 0 1 15 (.force 24 2 22 25 (.force 17 1 9 24 (.split 7 (.force 18 1 7 24 (.force 23 2 22 18 (.force 10 0 21 23 (.force 28 1 10 14 (.clash 18 28))))) (.clash 7 17) (.force 2 1 9 7 (.force 26 1 5 7 (.force 28 0 14 26 (.force 10 2 21 28 (.force 18 1 24 28 (.force 23 1 10 22 (.clash 18 23))))))))))))))) (.clash 1 5) (.force 15 0 5 25 (.force 22 2 1 15 (.force 23 1 12 22 (.force 24 0 22 25 (.force 18 2 23 24 (.force 26 1 4 5 (.force 7 0 18 26 (.force 28 0 18 26 (.force 10 2 23 28 (.force 14 1 5 28 (.force 16 2 15 14 (.force 21 1 9 10 (.clash 14 21))))))))))))))) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.split 10 (.force 28 1 10 14 (.force 26 2 5 28 (.split 7 (.force 18 2 7 28 (.force 23 1 10 18 (.force 12 0 3 23 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25)))))) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 28 24 (.force 22 1 15 24 (.force 23 1 10 18 (.clash 22 23))))))) (.clash 7 26)))) (.clash 10 21) (.force 27 1 9 10 (.force 12 0 3 27 (.force 23 1 10 12 (.force 22 0 15 23 (.force 24 2 22 25 (.force 17 1 9 24 (.force 18 0 23 24 (.force 7 2 17 18 (.force 2 1 9 7 (.force 26 1 5 7 (.force 28 1 14 18 (.clash 26 28))))))))))))))))) (.force 26 2 4 5 (.split 7 (.split 12 (.split 14 (.force 28 1 14 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 16 1 14 15 (.force 24 1 18 22 (.clash 24 25)))))))) (.clash 5 14) (.force 16 1 9 14 (.force 21 1 9 14 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25)))))))))) (.force 27 2 9 12 (.split 10 (.force 23 2 10 12 (.force 18 1 7 23 (.force 28 2 10 18 (.clash 26 28)))) (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 26 28)))) (.clash 10 27))) (.clash 1 12)) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 1 24 (.force 23 0 18 22 (.force 12 1 3 23 (.force 27 2 9 12 (.force 10 1 23 27 (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 18 28))))))))))))) (.clash 7 26))) (.clash 1 5))) (.force 2 2 4 9 (.split 1 (.force 12 1 1 3 (.force 27 2 9 12 (.split 5 (.clash 1 5) (.split 7 (.force 26 2 5 7 (.split 10 (.force 23 2 10 12 (.force 18 1 7 23 (.force 22 1 1 23 (.force 28 2 10 18 (.clash 26 28))))) (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 26 28)))) (.clash 10 27))) (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 23 0 12 18 (.force 10 1 23 27 (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 18 28))))))))) (.clash 2 7)) (.force 15 0 5 25 (.force 26 0 4 5 (.force 7 1 2 26 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 23 0 12 18 (.force 10 1 23 27 (.force 21 2 9 10 (.force 28 0 10 18 (.clash 26 28)))))))))))))) (.clash 1 4) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 26 2 4 5 (.split 7 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 10 18 (.force 12 0 3 23 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 27 1 9 10 (.force 12 0 3 27 (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25)))))))) (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 15 24 (.force 23 0 18 22 (.force 10 2 21 23 (.force 12 1 3 23 (.force 27 1 9 10 (.clash 12 27))))))))) (.clash 2 7))))))) (.split 7 (.force 26 2 5 7 (.split 12 (.split 14 (.force 28 1 14 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 16 1 14 15 (.force 24 1 18 22 (.clash 24 25)))))))) (.clash 5 14) (.force 16 1 9 14 (.force 21 1 9 14 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25)))))))))) (.force 27 2 9 12 (.split 10 (.force 23 2 10 12 (.force 18 1 7 23 (.force 28 2 10 18 (.clash 26 28)))) (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 26 28)))) (.clash 10 27))) (.clash 1 12))) (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 1 24 (.force 23 0 18 22 (.force 12 1 3 23 (.force 27 2 9 12 (.force 10 1 23 27 (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 18 28)))))))))))) (.clash 2 7)) (.clash 1 5)))) (.clash 3 4)))))) (.force 13 0 6 20 (.force 19 0 6 20 (.split 3 (.clash 3 19) (.force 0 2 3 13 (.force 8 0 3 20 (.force 11 0 0 6 (.clash 8 11)))) (.force 0 1 3 13 (.split 4 (.split 1 (.clash 1 4) (.force 12 0 1 3 (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 22 0 1 15 (.force 24 2 22 25 (.force 17 1 9 24 (.split 7 (.force 18 1 7 24 (.force 23 2 22 18 (.force 10 0 21 23 (.force 28 1 10 14 (.clash 18 28))))) (.clash 7 17) (.force 2 1 9 7 (.force 26 1 5 7 (.force 28 0 14 26 (.force 10 2 21 28 (.force 18 1 24 28 (.force 23 1 10 22 (.clash 18 23))))))))))))))) (.clash 1 5) (.force 15 0 5 25 (.force 22 2 1 15 (.force 23 1 12 22 (.force 24 0 22 25 (.force 18 2 23 24 (.force 26 1 4 5 (.force 7 0 18 26 (.force 28 0 18 26 (.force 10 2 23 28 (.force 14 1 5 28 (.force 16 2 15 14 (.force 21 1 9 10 (.clash 14 21))))))))))))))) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.split 10 (.force 28 1 10 14 (.force 26 2 5 28 (.split 7 (.force 18 2 7 28 (.force 23 1 10 18 (.force 12 0 3 23 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25)))))) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 28 24 (.force 22 1 15 24 (.force 23 1 10 18 (.clash 22 23))))))) (.clash 7 26)))) (.clash 10 21) (.force 27 1 9 10 (.force 12 0 3 27 (.force 23 1 10 12 (.force 22 0 15 23 (.force 24 2 22 25 (.force 17 1 9 24 (.force 18 0 23 24 (.force 7 2 17 18 (.force 2 1 9 7 (.force 26 1 5 7 (.force 28 1 14 18 (.clash 26 28))))))))))))))))) (.force 26 2 4 5 (.split 7 (.split 12 (.split 14 (.force 28 1 14 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 16 1 14 15 (.force 24 1 18 22 (.clash 24 25)))))))) (.clash 5 14) (.force 16 1 9 14 (.force 21 1 9 14 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25)))))))))) (.force 27 2 9 12 (.split 10 (.force 23 2 10 12 (.force 18 1 7 23 (.force 28 2 10 18 (.clash 26 28)))) (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 26 28)))) (.clash 10 27))) (.clash 1 12)) (.force 2 2 9 7 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 1 24 (.force 23 0 18 22 (.force 12 1 3 23 (.force 27 2 9 12 (.force 10 1 23 27 (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 18 28))))))))))))) (.clash 7 26))) (.clash 1 5))) (.force 2 2 4 9 (.split 1 (.force 12 1 1 3 (.force 27 2 9 12 (.split 5 (.clash 1 5) (.split 7 (.force 26 2 5 7 (.split 10 (.force 23 2 10 12 (.force 18 1 7 23 (.force 22 1 1 23 (.force 28 2 10 18 (.clash 26 28))))) (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 26 28)))) (.clash 10 27))) (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 23 0 12 18 (.force 10 1 23 27 (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 18 28))))))))) (.clash 2 7)) (.force 15 0 5 25 (.force 26 0 4 5 (.force 7 1 2 26 (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 23 0 12 18 (.force 10 1 23 27 (.force 21 2 9 10 (.force 28 0 10 18 (.clash 26 28)))))))))))))) (.clash 1 4) (.split 5 (.force 15 2 5 25 (.force 16 1 9 15 (.force 14 2 5 16 (.force 21 1 9 14 (.force 26 2 4 5 (.split 7 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 10 18 (.force 12 0 3 23 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 27 1 9 10 (.force 12 0 3 27 (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 15 23 (.force 24 1 18 22 (.clash 24 25)))))))) (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 15 24 (.force 23 0 18 22 (.force 10 2 21 23 (.force 12 1 3 23 (.force 27 1 9 10 (.clash 12 27))))))))) (.clash 2 7))))))) (.split 7 (.force 26 2 5 7 (.split 12 (.split 14 (.force 28 1 14 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 16 1 14 15 (.force 24 1 18 22 (.clash 24 25)))))))) (.clash 5 14) (.force 16 1 9 14 (.force 21 1 9 14 (.split 10 (.force 28 1 10 26 (.force 18 2 7 28 (.force 23 1 12 18 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25))))))) (.clash 10 21) (.force 23 1 10 12 (.force 18 2 7 23 (.force 22 0 1 23 (.force 15 2 25 22 (.force 24 1 18 22 (.clash 24 25)))))))))) (.force 27 2 9 12 (.split 10 (.force 23 2 10 12 (.force 18 1 7 23 (.force 28 2 10 18 (.clash 26 28)))) (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 26 28)))) (.clash 10 27))) (.clash 1 12))) (.force 17 2 7 9 (.force 24 0 17 25 (.force 18 2 7 24 (.force 22 1 1 24 (.force 23 0 18 22 (.force 12 1 3 23 (.force 27 2 9 12 (.force 10 1 23 27 (.force 21 2 9 10 (.force 14 0 5 21 (.force 28 2 10 14 (.clash 18 28)))))))))))) (.clash 2 7)) (.clash 1 5)))) (.clash 3 4)))))) (.clash 6 20)))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27338

theorem PEqualNP.Outside.L_lib_27338 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 11), (0, 13), (1, 4), (1, 5), (1, 12), (1, 22), (2, 4), (2, 7), (2, 9), (3, 4), (3, 8), (3, 12), (3, 19), (4, 26), (5, 14), (5, 15), (5, 26), (6, 11), (6, 13), (6, 19), (6, 20), (7, 17), (7, 18), (7, 26), (8, 11), (8, 20), (9, 16), (9, 17), (9, 20), (9, 21), (9, 25), (9, 27), (10, 21), (10, 23), (10, 27), (10, 28), (12, 23), (12, 27), (13, 20), (14, 16), (14, 21), (14, 28), (15, 16), (15, 22), (15, 25), (17, 24), (18, 23), (18, 24), (18, 28), (19, 20), (22, 23), (22, 24), (24, 25), (26, 28)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27338.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27338.hasEdge 9 25 = true := by decide
  have hne0 : col 9 ≠ col 25 := PEqualNP.Outside.L_lib_27338.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 9 then 0 else if col v = col 25 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27338.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27338.perm_ne (col 9) (col 25) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 9 = 0 := by simp [col']
  have hv0 : col' 25 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27338.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27338.set_agree (PEqualNP.Outside.L_lib_27338.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27338.checkCert_sound hcol' PEqualNP.Outside.L_lib_27338.mainCert PEqualNP.Outside.L_lib_27338.initAssign hinit_agree PEqualNP.Outside.L_lib_27338.mainCert_ok
