import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27347

private def edges : List (ℕ × ℕ) :=
  [(0, 11), (0, 13), (0, 28), (1, 12), (1, 15), (1, 22), (1, 23), (2, 14), (2, 17), (2, 19), (2, 23), (3, 14), (3, 17), (3, 24), (4, 8), (4, 18), (4, 24), (5, 10), (5, 20), (5, 21), (5, 28), (6, 8), (6, 13), (6, 24), (7, 9), (7, 11), (7, 16), (7, 25), (8, 19), (8, 27), (9, 20), (9, 26), (9, 27), (10, 12), (10, 17), (10, 23), (11, 24), (11, 26), (12, 20), (12, 26), (13, 20), (13, 21), (13, 27), (14, 16), (14, 25), (15, 24), (15, 26), (16, 19), (16, 27), (17, 28), (18, 19), (18, 22), (18, 23), (21, 24), (22, 24), (24, 25), (24, 28)]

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
  ((List.replicate 29 none).set 24 (some 0)).set 28 (some 1)

private def mainCert : Cert :=
  (.split 5 (.split 10 (.clash 5 10) (.split 11 (.clash 11 24) (.split 7 (.split 9 (.clash 7 9) (.force 20 2 5 9 (.force 12 0 10 20 (.force 26 2 11 12 (.force 15 1 24 26 (.force 1 2 12 15 (.force 22 1 1 24 (.force 23 0 1 10 (.force 18 2 22 23 (.force 4 1 18 24 (.split 13 (.force 0 2 28 13 (.force 27 2 9 13 (.force 8 0 4 27 (.force 16 1 7 27 (.force 19 2 8 16 (.clash 18 19)))))) (.force 6 2 13 24 (.force 8 0 4 6 (.force 19 1 8 18 (.force 2 2 19 23 (.force 16 2 7 19 (.force 17 0 2 28 (.force 21 2 24 13 (.force 27 2 8 13 (.clash 16 27))))))))) (.clash 13 20))))))))))) (.force 20 1 5 9 (.force 26 0 9 11 (.force 12 2 20 26 (.split 13 (.force 0 2 28 13 (.force 27 1 9 13 (.force 16 2 7 27 (.split 1 (.force 23 2 1 10 (.split 2 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))) (.force 14 0 2 16 (.force 19 0 2 16 (.force 8 2 19 27 (.force 4 1 8 24 (.force 6 1 8 24 (.force 18 2 4 19 (.clash 18 23))))))) (.clash 2 23))) (.force 15 2 1 26 (.force 22 2 1 24 (.split 8 (.force 19 1 8 16 (.force 18 0 19 22 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))) (.clash 8 27) (.force 4 1 8 24 (.force 6 1 8 24 (.force 18 0 4 22 (.force 19 1 16 18 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))))) (.clash 1 12))))) (.clash 13 20) (.force 0 0 28 13 (.force 6 1 13 24 (.force 21 1 24 13 (.split 1 (.force 23 2 1 10 (.split 2 (.force 17 2 2 28 (.force 3 1 17 24 (.force 14 2 2 3 (.force 16 1 7 14 (.force 19 2 2 16 (.force 8 0 6 19 (.force 25 1 24 14 (.force 27 1 8 13 (.clash 16 27))))))))) (.split 8 (.force 19 2 2 8 (.force 16 1 7 19 (.force 27 1 8 13 (.clash 16 27)))) (.clash 6 8) (.force 4 1 8 24 (.force 18 0 4 23 (.force 19 0 2 8 (.clash 18 19))))) (.clash 2 23))) (.force 15 2 1 26 (.force 22 2 1 24 (.split 8 (.force 27 1 8 13 (.force 16 2 7 27 (.force 19 1 8 16 (.force 18 0 19 22 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))))) (.clash 6 8) (.force 4 1 8 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 7 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))))) (.clash 1 12)))))))))) (.clash 7 11) (.force 25 1 7 24 (.split 9 (.force 26 2 9 11 (.force 12 0 10 26 (.force 15 1 24 26 (.force 1 2 12 15 (.force 22 1 1 24 (.force 23 0 1 10 (.force 18 2 22 23 (.force 4 1 18 24 (.split 2 (.clash 2 23) (.force 19 0 2 18 (.force 8 2 4 19 (.force 6 1 8 24 (.force 16 1 7 19 (.force 27 1 8 9 (.clash 16 27)))))) (.force 14 0 2 25 (.force 16 1 7 14 (.force 17 0 2 28 (.force 19 0 18 16 (.force 8 2 4 19 (.force 6 1 8 24 (.force 27 1 8 9 (.clash 16 27))))))))))))))))) (.force 20 2 5 9 (.force 12 0 10 20 (.force 26 2 11 12 (.force 15 1 24 26 (.force 1 2 12 15 (.force 22 1 1 24 (.force 23 0 1 10 (.force 18 2 22 23 (.force 4 1 18 24 (.split 13 (.force 0 2 28 13 (.force 27 2 9 13 (.force 8 0 4 27 (.force 19 1 8 18 (.force 2 2 19 23 (.force 14 0 2 25 (.force 16 1 27 14 (.clash 16 19)))))))) (.force 6 2 13 24 (.force 8 0 4 6 (.force 19 1 8 18 (.force 2 2 19 23 (.force 14 0 2 25 (.force 16 1 7 14 (.clash 16 19))))))) (.clash 13 20))))))))))) (.clash 7 9)))) (.force 0 0 11 28 (.split 13 (.clash 0 13) (.force 6 2 13 24 (.force 20 2 5 13 (.force 12 0 10 20 (.force 21 2 24 13 (.force 26 1 11 12 (.force 9 0 20 26 (.force 7 1 9 11 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.force 25 2 7 24 (.force 27 2 9 13 (.force 16 0 7 27 (.force 14 1 16 25 (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 16 (.force 8 0 27 19 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23)))))))))))))))))))))) (.force 6 1 13 24 (.force 20 1 5 13 (.force 21 1 24 13 (.split 7 (.force 9 2 7 20 (.split 8 (.force 27 1 8 13 (.force 16 2 7 27 (.force 19 1 8 16 (.split 2 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))) (.clash 2 19) (.force 17 0 2 28 (.force 23 0 2 10 (.force 18 2 19 23 (.force 4 1 24 18 (.force 22 1 18 24 (.force 1 2 22 23 (.force 12 0 1 20 (.force 15 1 1 24 (.force 26 1 11 12 (.clash 15 26)))))))))))))) (.clash 6 8) (.force 4 1 8 24 (.split 12 (.force 26 1 11 12 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 7 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))))) (.clash 10 12) (.split 1 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 16 2 7 19 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.force 15 2 1 24 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 7 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))) (.clash 1 12)))))) (.force 25 2 7 24 (.split 8 (.force 27 1 8 13 (.split 9 (.force 26 1 9 11 (.force 15 2 24 26 (.split 1 (.force 12 2 1 26 (.force 23 2 1 10 (.split 2 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))) (.force 14 0 2 25 (.force 16 2 27 14 (.force 19 2 2 8 (.clash 16 19)))) (.clash 2 23)))) (.force 22 2 1 24 (.split 12 (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25)) (.clash 1 12) (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25)))) (.clash 1 15)))) (.clash 7 9) (.split 12 (.force 26 1 11 12 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25)))))) (.clash 10 12) (.split 1 (.force 23 2 1 10 (.split 2 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))) (.force 14 0 2 25 (.force 16 2 27 14 (.force 19 2 2 8 (.clash 16 19)))) (.clash 2 23))) (.force 15 2 1 24 (.force 22 2 1 24 (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25)))) (.clash 1 12))))) (.clash 6 8) (.force 4 1 8 24 (.split 9 (.force 26 1 9 11 (.force 15 2 24 26 (.force 27 1 13 9 (.split 1 (.force 12 2 1 26 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.clash 1 15))))) (.clash 7 9) (.split 12 (.force 26 1 11 12 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))))))) (.clash 10 12) (.split 1 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))) (.force 15 2 1 24 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))))) (.clash 1 12))))))) (.clash 7 11)))))))) (.force 17 0 10 28 (.split 2 (.clash 2 17) (.force 23 0 2 10 (.split 1 (.clash 1 23) (.force 12 0 1 10 (.force 15 2 1 24 (.force 22 2 1 24 (.force 18 1 22 23 (.force 4 2 18 24 (.force 26 1 12 15 (.force 11 2 24 26 (.force 0 0 11 28 (.split 13 (.clash 0 13) (.force 6 2 13 24 (.force 20 2 12 13 (.force 9 0 20 26 (.force 7 1 9 11 (.force 21 2 24 13 (.force 25 2 7 24 (.force 14 0 2 25 (.force 16 2 7 14 (.force 19 0 18 16 (.force 8 1 6 19 (.force 27 2 13 9 (.clash 16 27)))))))))))) (.force 6 1 13 24 (.force 8 0 4 6 (.force 19 2 18 8 (.force 20 1 12 13 (.force 21 1 24 13 (.force 27 1 8 13 (.force 16 0 19 27 (.force 7 1 11 16 (.force 14 2 2 16 (.force 3 1 14 24 (.force 25 0 7 14 (.clash 24 25))))))))))))))))))))) (.force 15 1 1 24 (.force 22 1 1 24 (.force 18 2 22 23 (.force 4 1 18 24 (.force 19 0 2 18 (.force 8 2 4 19 (.force 6 1 8 24 (.split 13 (.force 0 2 13 28 (.force 11 1 0 24 (.force 27 1 8 13 (.force 16 2 19 27 (.force 7 0 11 16 (.force 9 2 7 27 (.force 14 0 2 16 (.force 20 1 13 9 (.force 12 0 10 20 (.force 26 0 9 15 (.clash 12 26))))))))))) (.clash 6 13) (.force 0 0 13 28 (.force 20 1 5 13 (.force 12 0 10 20 (.force 21 1 24 13 (.force 26 2 12 15 (.force 9 0 20 26 (.force 11 1 24 26 (.force 7 2 9 11 (.force 16 1 7 19 (.force 25 1 7 24 (.force 27 1 13 9 (.clash 16 27)))))))))))))))))))))) (.split 11 (.clash 11 24) (.split 7 (.split 9 (.clash 7 9) (.force 20 2 5 9 (.split 13 (.force 0 2 28 13 (.force 27 2 9 13 (.force 16 1 7 27 (.force 14 0 2 16 (.force 19 0 2 16 (.force 8 1 19 27 (.force 4 2 8 24 (.force 6 2 8 24 (.force 18 1 4 19 (.force 22 2 18 24 (.force 23 0 10 18 (.force 1 1 22 23 (.force 12 0 1 20 (.force 15 2 1 24 (.force 26 2 11 12 (.clash 15 26)))))))))))))))) (.force 6 2 13 24 (.force 21 2 24 13 (.split 8 (.force 19 1 2 8 (.force 16 2 7 19 (.force 27 2 8 13 (.clash 16 27)))) (.force 4 2 8 24 (.force 19 0 2 8 (.force 18 1 4 19 (.force 22 2 18 24 (.force 23 0 10 18 (.force 1 1 22 23 (.force 12 0 1 20 (.force 15 2 1 24 (.force 26 2 11 12 (.clash 15 26)))))))))) (.clash 6 8)))) (.clash 13 20))) (.force 20 1 5 9 (.force 12 0 10 20 (.force 26 0 9 11 (.clash 12 26))))) (.clash 7 11) (.force 25 1 7 24 (.force 14 0 2 25 (.force 16 1 7 14 (.force 19 0 2 16 (.split 8 (.clash 8 19) (.force 4 2 8 24 (.force 6 2 8 24 (.force 18 1 4 19 (.force 22 2 18 24 (.force 23 0 10 18 (.force 1 1 22 23 (.force 12 0 1 10 (.force 15 2 1 24 (.force 26 2 11 12 (.clash 15 26)))))))))) (.force 4 1 8 24 (.force 6 1 8 24 (.force 18 2 4 19 (.force 22 1 18 24 (.force 27 0 8 16 (.force 9 1 7 27 (.force 13 2 6 27 (.force 0 0 28 13 (.force 20 2 5 9 (.clash 13 20)))))))))))))))) (.force 0 0 11 28 (.split 13 (.clash 0 13) (.force 6 2 13 24 (.force 20 2 5 13 (.force 21 2 24 13 (.split 7 (.force 9 1 7 20 (.force 26 0 9 11 (.force 12 1 20 26 (.split 1 (.force 23 1 1 10 (.split 8 (.force 19 1 2 8 (.force 16 2 7 19 (.force 27 2 8 13 (.clash 16 27)))) (.force 4 2 8 24 (.force 18 0 4 23 (.force 19 0 2 8 (.clash 18 19)))) (.clash 6 8))) (.clash 1 12) (.force 15 1 1 26 (.force 22 1 1 24 (.split 8 (.force 19 1 2 8 (.force 16 2 7 19 (.force 27 2 8 13 (.clash 16 27)))) (.force 4 2 8 24 (.force 18 0 4 22 (.force 19 0 2 8 (.clash 18 19)))) (.clash 6 8)))))))) (.force 9 0 7 20 (.force 25 2 7 24 (.force 26 1 9 11 (.force 12 0 20 26 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.force 23 0 1 10 (.force 18 1 22 23 (.force 4 2 18 24 (.force 19 0 2 18 (.force 8 1 6 19 (.force 16 2 7 19 (.force 27 2 13 9 (.clash 16 27))))))))))))))) (.clash 7 11))))) (.force 6 1 13 24 (.force 20 1 5 13 (.force 12 0 10 20 (.force 21 1 24 13 (.force 26 1 11 12 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.force 23 0 1 10 (.force 18 1 22 23 (.force 4 2 18 24 (.force 8 0 4 6 (.force 19 1 2 8 (.clash 18 19)))))))))))))))))))) (.clash 5 28) (.force 21 1 5 24 (.split 13 (.force 0 2 13 28 (.force 11 1 0 24 (.force 20 1 5 13 (.split 7 (.force 9 2 7 20 (.force 26 0 9 11 (.force 12 2 20 26 (.force 27 1 9 13 (.force 16 2 7 27 (.split 1 (.split 8 (.force 19 1 8 16 (.split 2 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 17 28)))) (.clash 2 19) (.force 17 0 2 28 (.force 10 1 12 17 (.force 23 1 1 2 (.clash 10 23)))))) (.clash 8 27) (.force 4 1 8 24 (.force 6 1 8 24 (.split 10 (.force 17 2 10 28 (.force 3 1 17 24 (.force 14 0 3 16 (.force 2 1 14 17 (.force 19 0 2 16 (.force 18 2 4 19 (.force 22 1 24 18 (.force 23 2 10 2 (.clash 18 23))))))))) (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 16 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))) (.clash 5 10))))) (.force 15 2 1 26 (.force 22 2 1 24 (.split 8 (.force 19 1 8 16 (.force 18 0 19 22 (.force 23 2 1 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 17 28)))))))) (.clash 8 27) (.force 4 1 8 24 (.force 6 1 8 24 (.force 18 0 4 22 (.force 19 1 16 18 (.force 23 2 1 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 17 28))))))))))))) (.clash 1 12))))))) (.clash 7 11) (.force 9 0 7 20 (.force 25 1 7 24 (.force 26 2 9 11 (.force 12 0 20 26 (.force 10 1 5 12 (.force 15 1 24 26 (.force 1 2 12 15 (.force 22 1 1 24 (.force 23 0 1 10 (.force 18 2 22 23 (.force 4 1 18 24 (.split 2 (.clash 2 23) (.force 19 0 2 18 (.force 8 2 4 19 (.force 6 1 8 24 (.force 16 1 7 19 (.force 27 1 8 13 (.clash 16 27)))))) (.force 14 0 2 25 (.force 16 1 7 14 (.force 17 0 2 28 (.force 19 0 18 16 (.force 8 2 4 19 (.force 6 1 8 24 (.force 27 1 8 13 (.clash 16 27)))))))))))))))))))))))) (.clash 13 21) (.force 0 0 13 28 (.force 6 1 13 24 (.split 8 (.force 27 1 8 13 (.split 9 (.force 20 1 13 9 (.split 7 (.clash 7 9) (.force 11 2 24 7 (.force 25 2 7 24 (.force 26 1 9 11 (.force 15 2 24 26 (.split 1 (.force 12 2 1 26 (.split 10 (.force 17 2 10 28 (.force 3 1 17 24 (.force 14 0 3 25 (.force 2 1 14 17 (.force 16 2 27 14 (.force 19 2 2 8 (.clash 16 19))))))) (.force 23 2 1 10 (.split 2 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))) (.force 14 0 2 25 (.force 16 2 27 14 (.force 19 2 2 8 (.clash 16 19)))) (.clash 2 23))) (.clash 5 10))) (.force 22 2 1 24 (.split 10 (.force 12 2 26 10 (.force 17 2 10 28 (.force 3 1 17 24 (.force 14 0 3 25 (.force 2 1 14 17 (.force 16 2 27 14 (.force 19 2 2 8 (.clash 16 19)))))))) (.split 12 (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25)) (.clash 1 12) (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25))) (.clash 5 10))) (.clash 1 15)))))) (.force 11 1 24 7 (.force 16 0 7 27 (.force 25 1 7 24 (.force 14 2 16 25 (.force 3 1 14 24 (.force 26 2 9 11 (.force 12 0 20 26 (.force 10 1 5 12 (.force 15 1 24 26 (.force 1 2 12 15 (.force 22 1 1 24 (.force 23 0 1 10 (.force 2 1 14 23 (.force 18 2 22 23 (.force 4 1 24 18 (.force 19 2 2 16 (.clash 18 19))))))))))))))))))) (.clash 9 27) (.split 7 (.force 16 2 7 27 (.force 19 1 8 16 (.split 2 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 17 28)))) (.clash 2 19) (.force 17 0 2 28 (.force 10 1 5 17 (.force 23 0 2 10 (.force 18 2 19 23 (.force 4 1 24 18 (.force 22 1 18 24 (.force 1 2 22 23 (.force 12 0 1 10 (.force 15 1 1 24 (.force 20 1 13 12 (.force 26 1 9 12 (.clash 15 26))))))))))))))) (.force 11 2 24 7 (.force 25 2 7 24 (.split 10 (.force 17 2 10 28 (.force 3 1 17 24 (.force 14 0 3 25 (.force 2 1 14 17 (.force 16 2 27 14 (.force 19 2 2 8 (.clash 16 19))))))) (.split 12 (.force 20 1 13 12 (.force 26 1 11 12 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25))))))) (.clash 10 12) (.split 1 (.force 23 2 1 10 (.split 2 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))) (.force 14 0 2 25 (.force 16 2 27 14 (.force 19 2 2 8 (.clash 16 19)))) (.clash 2 23))) (.force 15 2 1 24 (.force 22 2 1 24 (.split 14 (.force 16 2 27 14 (.force 19 1 8 16 (.force 2 2 14 19 (.force 17 0 2 28 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.force 3 2 14 24 (.force 17 0 3 28 (.force 2 2 14 17 (.force 19 1 2 8 (.force 18 0 19 22 (.force 23 0 10 2 (.clash 18 23))))))) (.clash 14 25)))) (.clash 1 12))) (.clash 5 10)))) (.clash 7 9)))) (.clash 6 8) (.force 4 1 8 24 (.split 10 (.force 17 2 10 28 (.force 3 1 17 24 (.split 2 (.force 14 2 2 3 (.force 19 1 2 8 (.force 16 0 14 19 (.force 25 1 14 24 (.force 7 2 16 25 (.force 11 1 24 7 (.force 27 1 13 16 (.force 9 0 7 27 (.force 20 1 13 9 (.force 12 2 10 20 (.force 26 2 9 11 (.clash 12 26)))))))))))) (.force 19 0 2 8 (.force 18 2 4 19 (.force 22 1 18 24 (.force 23 2 2 10 (.clash 18 23))))) (.clash 2 17)))) (.split 11 (.clash 0 11) (.split 7 (.split 9 (.clash 7 9) (.force 20 0 13 9 (.force 12 2 10 20 (.force 26 0 11 12 (.force 27 0 13 9 (.split 1 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 16 2 27 19 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.force 15 2 1 26 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 27 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))) (.clash 1 12)))))) (.force 26 0 9 11 (.force 12 2 10 26 (.split 1 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 16 2 7 19 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.force 15 2 1 26 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 7 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))) (.clash 1 12))))) (.clash 7 11) (.force 25 1 7 24 (.split 9 (.force 20 1 13 9 (.force 26 2 9 11 (.force 12 0 20 26 (.force 15 1 24 26 (.force 1 2 12 15 (.force 22 1 1 24 (.force 23 0 1 10 (.force 18 2 22 23 (.force 27 1 13 9 (.force 16 0 7 27 (.force 14 2 16 25 (.force 2 1 14 23 (.force 3 1 14 24 (.force 19 0 2 18 (.clash 16 19))))))))))))))) (.force 20 0 13 9 (.force 12 2 10 20 (.force 26 0 11 12 (.force 27 0 13 9 (.force 16 1 7 27 (.force 19 0 8 16 (.force 18 2 4 19 (.force 22 1 18 24 (.force 1 0 12 22 (.force 23 2 1 10 (.clash 18 23))))))))))) (.clash 7 9)))) (.split 7 (.split 9 (.clash 7 9) (.force 20 0 13 9 (.force 12 2 10 20 (.force 26 0 9 12 (.force 27 0 13 9 (.split 1 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 16 2 27 19 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.force 15 2 1 26 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 27 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))) (.clash 1 12)))))) (.split 12 (.force 20 1 13 12 (.force 26 1 11 12 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 7 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))))))))) (.clash 10 12) (.split 1 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 16 2 7 19 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.force 15 2 1 24 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 16 2 7 19 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 16 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))) (.clash 1 12)))) (.force 25 2 7 24 (.split 9 (.force 20 1 13 9 (.force 26 1 9 11 (.force 15 2 24 26 (.force 27 1 13 9 (.split 1 (.force 12 2 1 26 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))) (.clash 1 15)))))) (.clash 7 9) (.split 12 (.force 20 1 13 12 (.force 26 1 11 12 (.force 15 2 24 26 (.force 1 1 12 15 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17))))))))))))) (.clash 10 12) (.split 1 (.force 23 2 1 10 (.force 18 0 4 23 (.force 19 1 8 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))) (.force 15 2 1 24 (.force 22 2 1 24 (.force 18 0 4 22 (.force 19 1 8 18 (.force 23 2 10 18 (.force 2 0 19 23 (.force 14 1 2 25 (.force 3 2 14 24 (.force 17 1 2 3 (.clash 10 17)))))))))) (.clash 1 12))))) (.clash 7 11))) (.clash 5 10)))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27347

theorem PEqualNP.Outside.L_lib_27347 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 11), (0, 13), (0, 28), (1, 12), (1, 15), (1, 22), (1, 23), (2, 14), (2, 17), (2, 19), (2, 23), (3, 14), (3, 17), (3, 24), (4, 8), (4, 18), (4, 24), (5, 10), (5, 20), (5, 21), (5, 28), (6, 8), (6, 13), (6, 24), (7, 9), (7, 11), (7, 16), (7, 25), (8, 19), (8, 27), (9, 20), (9, 26), (9, 27), (10, 12), (10, 17), (10, 23), (11, 24), (11, 26), (12, 20), (12, 26), (13, 20), (13, 21), (13, 27), (14, 16), (14, 25), (15, 24), (15, 26), (16, 19), (16, 27), (17, 28), (18, 19), (18, 22), (18, 23), (21, 24), (22, 24), (24, 25), (24, 28)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27347.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27347.hasEdge 24 28 = true := by decide
  have hne0 : col 24 ≠ col 28 := PEqualNP.Outside.L_lib_27347.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 24 then 0 else if col v = col 28 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27347.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27347.perm_ne (col 24) (col 28) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 24 = 0 := by simp [col']
  have hv0 : col' 28 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27347.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27347.set_agree (PEqualNP.Outside.L_lib_27347.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27347.checkCert_sound hcol' PEqualNP.Outside.L_lib_27347.mainCert PEqualNP.Outside.L_lib_27347.initAssign hinit_agree PEqualNP.Outside.L_lib_27347.mainCert_ok
