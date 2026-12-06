import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27355

private def edges : List (ℕ × ℕ) :=
  [(0, 16), (0, 22), (0, 23), (0, 29), (1, 3), (1, 13), (1, 17), (1, 29), (2, 17), (2, 22), (2, 27), (2, 29), (3, 12), (3, 18), (3, 20), (4, 6), (4, 11), (4, 14), (4, 21), (5, 15), (5, 21), (5, 27), (6, 19), (6, 27), (7, 10), (7, 12), (7, 18), (8, 26), (8, 27), (8, 28), (9, 15), (9, 19), (9, 20), (10, 16), (10, 23), (11, 19), (11, 24), (11, 25), (12, 23), (12, 29), (13, 17), (13, 20), (13, 27), (14, 26), (14, 27), (15, 26), (15, 28), (16, 18), (17, 27), (18, 22), (19, 28), (20, 22), (21, 25), (21, 26), (24, 27), (24, 28), (25, 27)]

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
  ((List.replicate 30 none).set 6 (some 0)).set 27 (some 1)

private def mainCert : Cert :=
  (.split 2 (.force 17 2 2 27 (.force 13 0 17 27 (.force 1 1 13 17 (.force 29 2 1 2 (.split 0 (.split 3 (.force 12 1 3 29 (.force 23 2 0 12 (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 15 (.force 28 1 15 24 (.force 19 2 11 28 (.force 9 1 15 19 (.force 20 2 13 9 (.force 22 1 2 20 (.force 18 2 3 22 (.force 7 0 12 18 (.force 10 1 7 23 (.force 16 2 0 10 (.clash 16 18)))))))))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 18 (.clash 3 18) (.force 16 2 0 18 (.force 22 2 2 18 (.force 20 1 13 22 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))))) (.force 7 0 12 18 (.force 10 1 7 23 (.force 16 2 0 10 (.clash 16 18))))))) (.force 19 2 6 11 (.split 18 (.clash 3 18) (.force 16 2 0 18 (.force 22 2 2 18 (.force 20 1 13 22 (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.force 7 0 12 18 (.force 10 1 7 23 (.force 16 2 0 10 (.clash 16 18)))))) (.clash 4 11)))))) (.clash 1 3) (.force 20 1 3 13 (.force 22 2 2 20 (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 12 (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)) (.force 23 2 0 12 (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15))) (.clash 3 12)))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 12 (.split 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))) (.force 7 2 12 18 (.force 16 2 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.clash 3 18)) (.force 23 2 0 12 (.split 18 (.force 7 2 12 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))) (.force 16 2 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))) (.clash 3 18))) (.clash 3 12)))) (.force 19 2 6 11 (.force 9 0 19 20 (.split 12 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))) (.force 23 2 0 12 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26)))))) (.clash 3 12)))) (.clash 4 11))))))) (.force 22 2 0 2 (.force 20 1 13 22 (.split 3 (.force 12 1 3 29 (.force 18 1 3 22 (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.force 19 2 6 11 (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))))) (.clash 4 11)))))) (.clash 1 3) (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 12 (.force 23 2 0 12 (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15))) (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)) (.clash 3 12)))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 12 (.force 23 2 0 12 (.split 18 (.force 16 2 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))) (.force 7 2 12 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))) (.clash 3 18))) (.split 18 (.force 7 2 12 18 (.force 16 2 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))) (.clash 3 18)) (.clash 3 12)))) (.force 19 2 6 11 (.force 9 0 19 20 (.split 12 (.force 23 2 0 12 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26)))))) (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))) (.clash 3 12)))) (.clash 4 11))))))) (.clash 0 29)))))) (.clash 2 27) (.force 17 0 2 27 (.force 13 2 17 27 (.force 1 1 13 17 (.force 29 0 1 2 (.split 0 (.clash 0 29) (.force 22 0 0 2 (.force 20 1 13 22 (.split 3 (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 12 (.clash 3 12) (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)) (.force 23 0 0 12 (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)))))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 12 (.clash 3 12) (.split 18 (.clash 3 18) (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))) (.force 7 0 12 18 (.force 16 0 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))))) (.force 23 0 0 12 (.split 18 (.clash 3 18) (.force 7 0 12 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))) (.force 16 0 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))))))))) (.force 19 2 6 11 (.force 9 0 19 20 (.split 12 (.clash 3 12) (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))) (.force 23 0 0 12 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.clash 4 11)))) (.clash 1 3) (.force 12 1 3 29 (.force 18 1 3 22 (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.force 19 2 6 11 (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))))) (.clash 4 11))))))))) (.split 3 (.force 20 1 3 13 (.force 22 0 2 20 (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 12 (.clash 3 12) (.force 23 0 0 12 (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15))) (.split 15 (.force 9 2 15 20 (.force 19 1 11 9 (.force 28 2 15 19 (.clash 24 28)))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15))))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 12 (.clash 3 12) (.force 23 0 0 12 (.split 18 (.clash 3 18) (.force 16 0 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))) (.force 7 0 12 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))))) (.split 18 (.clash 3 18) (.force 7 0 12 18 (.force 16 0 0 18 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26))))))))))) (.force 19 2 6 11 (.force 9 0 19 20 (.split 12 (.clash 3 12) (.force 23 0 0 12 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26)))))) (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26)))))))) (.clash 4 11)))))) (.clash 1 3) (.force 12 1 3 29 (.force 23 0 0 12 (.split 4 (.clash 4 6) (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.force 21 0 4 25 (.force 5 2 21 27 (.split 15 (.force 28 1 15 24 (.force 19 2 11 28 (.force 9 1 15 19 (.force 20 0 13 9 (.force 22 1 2 20 (.force 18 0 3 22 (.force 7 2 12 18 (.force 10 1 7 23 (.force 16 0 0 10 (.clash 16 18)))))))))) (.force 26 2 15 21 (.force 8 0 26 27 (.force 14 0 27 26 (.force 28 2 8 15 (.clash 24 28))))) (.clash 5 15)))))) (.clash 4 11) (.force 19 1 6 11 (.force 24 0 11 27 (.force 25 0 11 27 (.force 21 2 4 25 (.force 5 0 21 27 (.force 28 2 19 24 (.force 8 0 27 28 (.force 15 1 5 28 (.force 26 2 8 15 (.clash 21 26))))))))))) (.force 14 0 4 27 (.split 11 (.force 24 2 11 27 (.force 25 2 11 27 (.split 18 (.force 7 2 12 18 (.force 10 1 7 23 (.force 16 0 0 10 (.clash 16 18)))) (.force 16 0 0 18 (.force 22 0 2 18 (.force 20 1 13 22 (.split 19 (.clash 6 19) (.force 28 0 19 24 (.force 8 2 27 28 (.force 26 1 8 14 (.force 15 2 26 28 (.force 5 0 15 27 (.force 9 0 15 20 (.force 21 1 25 5 (.clash 21 26)))))))) (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 25 5 (.force 26 1 14 15 (.clash 21 26)))))))))) (.clash 3 18)))) (.force 19 2 6 11 (.split 18 (.force 7 2 12 18 (.force 10 1 7 23 (.force 16 0 0 10 (.clash 16 18)))) (.force 16 0 0 18 (.force 22 0 2 18 (.force 20 1 13 22 (.force 9 0 19 20 (.split 15 (.clash 9 15) (.force 26 2 14 15 (.force 8 0 26 27 (.force 28 2 8 15 (.clash 19 28)))) (.force 5 0 15 27 (.force 21 1 4 5 (.force 26 1 14 15 (.clash 21 26))))))))) (.clash 3 18))) (.clash 4 11)))))))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27355

theorem PEqualNP.Outside.L_lib_27355 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 16), (0, 22), (0, 23), (0, 29), (1, 3), (1, 13), (1, 17), (1, 29), (2, 17), (2, 22), (2, 27), (2, 29), (3, 12), (3, 18), (3, 20), (4, 6), (4, 11), (4, 14), (4, 21), (5, 15), (5, 21), (5, 27), (6, 19), (6, 27), (7, 10), (7, 12), (7, 18), (8, 26), (8, 27), (8, 28), (9, 15), (9, 19), (9, 20), (10, 16), (10, 23), (11, 19), (11, 24), (11, 25), (12, 23), (12, 29), (13, 17), (13, 20), (13, 27), (14, 26), (14, 27), (15, 26), (15, 28), (16, 18), (17, 27), (18, 22), (19, 28), (20, 22), (21, 25), (21, 26), (24, 27), (24, 28), (25, 27)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27355.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27355.hasEdge 6 27 = true := by decide
  have hne0 : col 6 ≠ col 27 := PEqualNP.Outside.L_lib_27355.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 6 then 0 else if col v = col 27 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27355.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27355.perm_ne (col 6) (col 27) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 6 = 0 := by simp [col']
  have hv0 : col' 27 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 30 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 30
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27355.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27355.set_agree (PEqualNP.Outside.L_lib_27355.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27355.checkCert_sound hcol' PEqualNP.Outside.L_lib_27355.mainCert PEqualNP.Outside.L_lib_27355.initAssign hinit_agree PEqualNP.Outside.L_lib_27355.mainCert_ok
