import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27339

private def edges : List (ℕ × ℕ) :=
  [(0, 14), (0, 20), (0, 23), (0, 27), (1, 4), (1, 9), (1, 10), (1, 26), (2, 15), (2, 23), (2, 24), (2, 27), (3, 10), (3, 11), (3, 25), (3, 26), (4, 5), (4, 18), (5, 6), (5, 9), (5, 17), (5, 19), (6, 7), (6, 11), (6, 14), (7, 15), (7, 22), (7, 24), (8, 11), (8, 14), (8, 20), (8, 25), (9, 14), (9, 23), (10, 15), (10, 23), (11, 15), (12, 13), (12, 17), (12, 28), (13, 16), (13, 21), (16, 19), (16, 21), (17, 19), (18, 20), (18, 22), (18, 24), (18, 25), (18, 26), (18, 27), (19, 21), (19, 28), (21, 22), (21, 28)]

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
  ((List.replicate 29 none).set 19 (some 0)).set 21 (some 1)

private def mainCert : Cert :=
  (.force 16 2 19 21 (.force 13 0 16 21 (.force 28 2 19 21 (.force 12 1 13 28 (.force 17 2 12 19 (.force 5 1 17 19 (.split 6 (.split 7 (.clash 6 7) (.split 9 (.split 1 (.clash 1 9) (.split 10 (.force 15 2 7 10 (.force 11 1 6 15 (.force 3 2 10 11 (.force 26 0 1 3 (.split 18 (.clash 18 26) (.force 25 0 3 18 (.force 8 2 11 25 (.force 14 1 9 8 (.force 20 0 8 18 (.force 0 2 14 20 (.force 23 1 0 10 (.force 2 0 15 23 (.force 24 2 2 18 (.force 27 1 0 2 (.clash 18 27)))))))))) (.force 4 0 5 18 (.force 22 0 21 18 (.force 24 0 7 18 (.force 2 1 15 24 (.force 23 2 2 10 (.force 27 0 2 18 (.force 0 1 23 27 (.force 14 2 0 9 (.force 8 0 11 14 (.force 20 2 0 8 (.clash 18 20)))))))))))))))) (.clash 1 10) (.force 15 0 7 10 (.force 23 1 9 10 (.force 2 2 15 23 (.force 24 0 2 7 (.split 18 (.clash 18 24) (.force 27 0 2 18 (.force 0 2 23 27 (.force 14 1 0 9 (.force 20 0 0 18 (.force 8 2 14 20 (.force 11 1 15 8 (.force 3 0 10 11 (.force 25 1 3 8 (.clash 18 25))))))))) (.force 4 0 5 18 (.force 22 0 21 18 (.force 26 0 1 18 (.force 3 1 10 26 (.force 11 2 3 15 (.force 25 0 3 18 (.force 8 1 11 25 (.force 14 2 9 8 (.force 0 0 14 23 (.force 20 2 0 8 (.clash 18 20))))))))))))))))) (.force 4 0 1 5 (.split 18 (.clash 4 18) (.force 26 0 1 18 (.split 3 (.clash 3 26) (.force 10 0 1 3 (.force 11 2 3 6 (.force 15 2 7 10 (.clash 11 15)))) (.force 11 1 3 6 (.force 25 0 3 18 (.force 8 2 11 25 (.force 14 1 9 8 (.force 20 0 8 18 (.force 0 2 14 20 (.force 23 1 0 9 (.force 10 0 3 23 (.force 15 2 11 10 (.force 2 0 15 23 (.force 24 2 2 18 (.force 27 1 0 2 (.clash 18 27))))))))))))))) (.force 22 0 21 18 (.force 24 0 7 18 (.split 2 (.clash 2 24) (.force 23 2 2 9 (.force 27 0 2 18 (.force 0 1 23 27 (.force 14 2 0 9 (.force 20 0 0 18 (.force 8 1 14 20 (.force 11 2 6 8 (.force 15 0 7 11 (.force 10 1 23 15 (.force 3 0 10 11 (.force 25 2 3 8 (.clash 18 25)))))))))))) (.force 15 0 2 7 (.force 10 1 1 15 (.force 23 1 2 9 (.clash 10 23)))))))))) (.clash 5 9) (.force 14 1 6 9 (.split 0 (.force 23 1 0 9 (.split 1 (.force 4 2 1 5 (.force 10 2 1 23 (.force 15 0 7 10 (.force 2 2 15 23 (.force 24 0 2 7 (.force 18 1 4 24 (.force 20 2 0 18 (.force 8 0 14 20 (.force 25 2 8 18 (.force 26 2 1 18 (.force 27 1 0 2 (.clash 18 27)))))))))))) (.split 2 (.force 15 2 2 7 (.force 10 0 23 15 (.force 11 1 6 15 (.force 3 2 10 11 (.force 24 2 2 7 (.force 26 0 1 3 (.force 18 1 24 26 (.force 20 2 0 18 (.force 8 0 14 20 (.force 25 1 3 8 (.clash 18 25))))))))))) (.clash 2 23) (.force 15 0 2 7 (.force 10 2 23 15 (.force 24 0 2 7 (.force 27 1 0 2 (.force 18 2 24 27 (.force 4 0 5 18 (.force 20 1 0 18 (.force 22 0 21 18 (.force 26 0 1 18 (.force 3 1 10 26 (.force 11 2 3 15 (.force 8 0 11 20 (.force 25 2 3 8 (.clash 18 25))))))))))))))) (.clash 1 9))) (.clash 0 14) (.split 1 (.force 4 2 1 5 (.split 18 (.force 20 1 0 18 (.force 22 2 21 18 (.force 24 2 7 18 (.force 27 1 0 18 (.force 2 0 24 27 (.force 15 2 2 7 (.force 10 1 1 15 (.force 11 1 6 15 (.force 23 1 9 2 (.clash 10 23)))))))))) (.force 20 0 0 18 (.force 8 2 14 20 (.force 11 1 6 8 (.force 25 0 8 18 (.force 3 2 11 25 (.force 10 1 1 3 (.force 23 0 9 10 (.force 26 1 1 3 (.clash 18 26))))))))) (.clash 4 18))) (.split 8 (.force 20 1 0 8 (.split 18 (.force 4 2 5 18 (.force 22 2 21 18 (.force 24 2 7 18 (.force 26 2 1 18 (.force 27 1 0 18 (.force 2 0 24 27 (.force 15 2 2 7 (.force 10 0 1 15 (.force 3 1 10 26 (.force 11 2 3 8 (.clash 11 15))))))))))) (.clash 18 20) (.force 4 0 5 18 (.force 22 0 21 18 (.force 24 0 7 18 (.force 25 1 8 18 (.force 26 0 1 18 (.force 3 2 25 26 (.force 10 0 1 3 (.force 11 1 3 8 (.force 15 2 11 10 (.force 2 1 15 24 (.force 23 0 9 2 (.clash 10 23)))))))))))))) (.clash 8 14) (.force 11 1 6 8 (.split 3 (.force 10 2 1 3 (.force 15 0 11 10 (.force 25 1 3 8 (.force 26 2 1 3 (.force 18 0 25 26 (.force 4 2 5 18 (.force 20 1 8 18 (.force 22 2 21 18 (.force 24 2 7 18 (.force 2 1 15 24 (.force 23 0 10 2 (.force 27 0 0 2 (.clash 18 27))))))))))))) (.clash 3 11) (.force 10 0 1 3 (.force 15 2 11 10 (.force 23 1 9 10 (.force 2 0 15 23 (.force 24 2 2 7 (.force 26 0 1 3 (.force 18 1 24 26 (.force 20 0 8 18 (.force 25 0 8 18 (.force 27 1 0 2 (.clash 18 27)))))))))))))) (.clash 1 9))))) (.force 22 0 7 21 (.split 18 (.clash 18 22) (.force 24 0 7 18 (.split 2 (.clash 2 24) (.force 15 0 2 7 (.split 9 (.force 23 2 2 9 (.force 10 1 15 23 (.force 1 2 9 10 (.force 4 0 1 18 (.force 26 0 1 18 (.force 3 2 10 26 (.force 11 1 3 15 (.force 25 0 3 18 (.force 8 2 11 25 (.force 14 1 9 8 (.force 0 0 14 23 (.force 20 1 0 8 (.clash 18 20))))))))))))) (.clash 5 9) (.force 14 1 6 9 (.force 23 0 2 9 (.force 0 2 14 23 (.force 20 0 0 18 (.force 8 2 14 20 (.force 11 1 15 8 (.force 25 0 8 18 (.force 3 2 11 25 (.force 10 1 3 23 (.force 1 0 9 10 (.force 4 2 1 18 (.force 26 1 1 3 (.clash 18 26))))))))))))))) (.force 27 0 2 18 (.split 0 (.clash 0 27) (.force 14 2 0 6 (.force 9 0 5 14 (.force 23 0 0 2 (.clash 9 23)))) (.force 14 1 0 6 (.force 20 0 0 18 (.force 8 2 14 20 (.force 11 1 6 8 (.force 15 0 7 11 (.force 25 0 8 18 (.force 3 2 11 25 (.force 10 1 3 15 (.force 23 0 2 10 (.force 9 2 14 23 (.force 1 0 9 10 (.force 4 2 1 18 (.force 26 1 1 3 (.clash 18 26)))))))))))))))))) (.force 4 0 5 18 (.split 1 (.clash 1 4) (.force 26 0 1 18 (.split 3 (.clash 3 26) (.force 11 2 3 6 (.force 25 0 3 18 (.force 8 1 11 25 (.force 14 2 6 8 (.force 9 0 5 14 (.force 20 0 8 18 (.force 0 1 14 20 (.force 23 2 0 9 (.force 10 0 3 23 (.force 15 1 11 10 (.force 2 0 15 23 (.force 24 1 2 18 (.force 27 2 0 2 (.clash 18 27)))))))))))))) (.force 10 0 1 3 (.force 11 1 3 6 (.force 15 1 7 10 (.clash 11 15)))))) (.force 9 0 1 5 (.split 10 (.force 15 1 7 10 (.force 11 2 6 15 (.force 3 1 10 11 (.force 25 0 3 18 (.force 8 1 11 25 (.force 14 2 9 8 (.force 20 0 8 18 (.force 0 1 14 20 (.force 23 2 0 10 (.force 2 0 15 23 (.force 24 1 2 18 (.force 26 0 18 3 (.force 27 2 0 2 (.clash 18 27)))))))))))))) (.force 15 0 7 10 (.force 23 2 9 10 (.force 2 1 15 23 (.force 24 0 2 18 (.force 27 0 2 18 (.force 0 1 23 27 (.force 14 2 0 9 (.force 20 0 0 18 (.force 8 1 14 20 (.force 11 2 15 8 (.force 3 0 10 11 (.force 25 2 3 8 (.clash 18 25))))))))))))) (.clash 1 10)))))))) (.clash 5 6) (.split 7 (.force 22 2 7 21 (.split 18 (.force 4 2 5 18 (.split 1 (.force 9 2 1 5 (.split 10 (.clash 1 10) (.force 15 2 7 10 (.force 23 0 9 10 (.force 2 1 15 23 (.force 24 2 2 18 (.force 27 2 2 18 (.force 0 1 23 27 (.force 14 0 0 9 (.force 20 2 0 18 (.force 8 1 14 20 (.force 11 0 15 8 (.force 3 2 10 11 (.force 25 0 3 8 (.clash 18 25))))))))))))) (.force 15 1 7 10 (.force 11 0 6 15 (.force 3 1 10 11 (.force 25 2 3 18 (.force 8 1 11 25 (.force 14 0 9 8 (.force 20 2 8 18 (.force 0 1 14 20 (.force 23 0 0 10 (.force 2 2 15 23 (.force 24 1 2 18 (.force 26 2 18 3 (.force 27 0 0 2 (.clash 18 27)))))))))))))))) (.force 26 2 1 18 (.split 3 (.force 10 2 1 3 (.force 11 1 3 6 (.force 15 1 7 10 (.clash 11 15)))) (.force 11 0 3 6 (.force 25 2 3 18 (.force 8 1 11 25 (.force 14 0 6 8 (.force 9 2 5 14 (.force 20 2 8 18 (.force 0 1 14 20 (.force 23 0 0 9 (.force 10 2 3 23 (.force 15 1 11 10 (.force 2 2 15 23 (.force 24 1 2 18 (.force 27 0 0 2 (.clash 18 27)))))))))))))) (.clash 3 26))) (.clash 1 4))) (.force 24 2 7 18 (.split 2 (.force 27 2 2 18 (.split 0 (.force 14 1 0 6 (.force 20 2 0 18 (.force 8 0 14 20 (.force 11 1 6 8 (.force 15 2 7 11 (.force 25 2 8 18 (.force 3 0 11 25 (.force 10 1 3 15 (.force 23 2 2 10 (.force 9 0 14 23 (.force 1 2 9 10 (.force 4 0 1 18 (.force 26 1 1 3 (.clash 18 26)))))))))))))) (.force 14 0 0 6 (.force 9 2 5 14 (.force 23 2 0 2 (.clash 9 23)))) (.clash 0 27))) (.force 15 2 2 7 (.split 9 (.force 14 1 6 9 (.force 23 2 2 9 (.force 0 0 14 23 (.force 20 2 0 18 (.force 8 0 14 20 (.force 11 1 15 8 (.force 25 2 8 18 (.force 3 0 11 25 (.force 10 1 3 23 (.force 1 2 9 10 (.force 4 0 1 18 (.force 26 1 1 3 (.clash 18 26))))))))))))) (.clash 5 9) (.force 23 0 2 9 (.force 10 1 15 23 (.force 1 0 9 10 (.force 4 2 1 18 (.force 26 2 1 18 (.force 3 0 10 26 (.force 11 1 3 15 (.force 25 2 3 18 (.force 8 0 11 25 (.force 14 1 9 8 (.force 0 2 14 23 (.force 20 1 0 8 (.clash 18 20))))))))))))))) (.clash 2 24))) (.clash 18 22))) (.split 9 (.force 14 1 6 9 (.split 0 (.split 1 (.clash 1 9) (.split 8 (.force 11 1 6 8 (.split 3 (.force 10 2 1 3 (.force 15 0 11 10 (.force 23 1 9 10 (.force 2 2 15 23 (.force 24 0 2 7 (.force 26 2 1 3 (.force 18 1 24 26 (.force 20 2 8 18 (.force 25 2 8 18 (.force 27 1 0 2 (.clash 18 27))))))))))) (.clash 3 11) (.force 10 0 1 3 (.force 15 2 11 10 (.force 25 1 3 8 (.force 26 0 1 3 (.force 18 2 25 26 (.force 4 0 5 18 (.force 20 1 8 18 (.force 22 0 21 18 (.force 24 0 7 18 (.force 2 1 15 24 (.force 23 2 10 2 (.force 27 2 0 2 (.clash 18 27))))))))))))))) (.clash 8 14) (.force 20 1 0 8 (.split 18 (.force 4 2 5 18 (.force 22 2 21 18 (.force 24 2 7 18 (.force 25 1 8 18 (.force 26 2 1 18 (.force 3 0 25 26 (.force 10 2 1 3 (.force 11 1 3 8 (.force 15 0 11 10 (.force 2 1 15 24 (.force 23 2 9 2 (.clash 10 23)))))))))))) (.clash 18 20) (.force 4 0 5 18 (.force 22 0 21 18 (.force 24 0 7 18 (.force 26 0 1 18 (.force 27 1 0 18 (.force 2 2 24 27 (.force 15 0 2 7 (.force 10 2 1 15 (.force 3 1 10 26 (.force 11 0 3 8 (.clash 11 15)))))))))))))) (.force 4 0 1 5 (.split 18 (.clash 4 18) (.force 20 2 0 18 (.force 8 0 14 20 (.force 11 1 6 8 (.force 25 2 8 18 (.force 3 0 11 25 (.force 10 1 1 3 (.force 23 2 9 10 (.force 26 1 1 3 (.clash 18 26))))))))) (.force 20 1 0 18 (.force 22 0 21 18 (.force 24 0 7 18 (.force 27 1 0 18 (.force 2 2 24 27 (.force 15 0 2 7 (.force 10 1 1 15 (.force 11 1 6 15 (.force 23 1 9 2 (.clash 10 23))))))))))))) (.clash 0 14) (.force 23 1 0 9 (.split 1 (.clash 1 9) (.split 2 (.force 15 2 2 7 (.force 10 0 23 15 (.force 24 2 2 7 (.force 27 1 0 2 (.force 18 0 24 27 (.force 4 2 5 18 (.force 20 1 0 18 (.force 22 2 21 18 (.force 26 2 1 18 (.force 3 1 10 26 (.force 11 0 3 15 (.force 8 2 11 20 (.force 25 0 3 8 (.clash 18 25)))))))))))))) (.clash 2 23) (.force 15 0 2 7 (.force 10 2 23 15 (.force 11 1 6 15 (.force 3 0 10 11 (.force 24 0 2 7 (.force 26 2 1 3 (.force 18 1 24 26 (.force 20 0 0 18 (.force 8 2 14 20 (.force 25 1 3 8 (.clash 18 25)))))))))))) (.force 4 0 1 5 (.force 10 0 1 23 (.force 15 2 7 10 (.force 2 0 15 23 (.force 24 2 2 7 (.force 18 1 4 24 (.force 20 0 0 18 (.force 8 2 14 20 (.force 25 0 8 18 (.force 26 0 1 18 (.force 27 1 0 2 (.clash 18 27)))))))))))))))) (.clash 5 9) (.split 1 (.force 4 2 1 5 (.split 18 (.force 22 2 21 18 (.force 24 2 7 18 (.split 2 (.force 15 2 2 7 (.force 10 1 1 15 (.force 23 1 2 9 (.clash 10 23)))) (.force 23 0 2 9 (.force 27 2 2 18 (.force 0 1 23 27 (.force 14 0 0 9 (.force 20 2 0 18 (.force 8 1 14 20 (.force 11 0 6 8 (.force 15 2 7 11 (.force 10 1 23 15 (.force 3 2 10 11 (.force 25 0 3 8 (.clash 18 25)))))))))))) (.clash 2 24)))) (.force 26 2 1 18 (.split 3 (.force 11 1 3 6 (.force 25 2 3 18 (.force 8 0 11 25 (.force 14 1 9 8 (.force 20 2 8 18 (.force 0 0 14 20 (.force 23 1 0 9 (.force 10 2 3 23 (.force 15 0 11 10 (.force 2 2 15 23 (.force 24 0 2 18 (.force 27 1 0 2 (.clash 18 27))))))))))))) (.force 10 2 1 3 (.force 11 0 3 6 (.force 15 0 7 10 (.clash 11 15)))) (.clash 3 26))) (.clash 4 18))) (.split 10 (.force 15 2 7 10 (.force 23 1 9 10 (.force 2 0 15 23 (.force 24 2 2 7 (.split 18 (.force 4 2 5 18 (.force 22 2 21 18 (.force 26 2 1 18 (.force 3 1 10 26 (.force 11 0 3 15 (.force 25 2 3 18 (.force 8 1 11 25 (.force 14 0 9 8 (.force 0 2 14 23 (.force 20 0 0 8 (.clash 18 20))))))))))) (.force 27 2 2 18 (.force 0 0 23 27 (.force 14 1 0 9 (.force 20 2 0 18 (.force 8 0 14 20 (.force 11 1 15 8 (.force 3 2 10 11 (.force 25 1 3 8 (.clash 18 25))))))))) (.clash 18 24)))))) (.clash 1 10) (.force 15 0 7 10 (.force 11 1 6 15 (.force 3 0 10 11 (.force 26 2 1 3 (.split 18 (.force 4 2 5 18 (.force 22 2 21 18 (.force 24 2 7 18 (.force 2 1 15 24 (.force 23 0 2 10 (.force 27 2 2 18 (.force 0 1 23 27 (.force 14 0 0 9 (.force 8 2 11 14 (.force 20 0 0 8 (.clash 18 20))))))))))) (.force 25 2 3 18 (.force 8 0 11 25 (.force 14 1 9 8 (.force 20 2 8 18 (.force 0 0 14 20 (.force 23 1 0 10 (.force 2 2 15 23 (.force 24 0 2 18 (.force 27 1 0 2 (.clash 18 27)))))))))) (.clash 18 26))))))) (.clash 1 9))) (.clash 6 7)))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27339

theorem PEqualNP.Outside.L_lib_27339 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 14), (0, 20), (0, 23), (0, 27), (1, 4), (1, 9), (1, 10), (1, 26), (2, 15), (2, 23), (2, 24), (2, 27), (3, 10), (3, 11), (3, 25), (3, 26), (4, 5), (4, 18), (5, 6), (5, 9), (5, 17), (5, 19), (6, 7), (6, 11), (6, 14), (7, 15), (7, 22), (7, 24), (8, 11), (8, 14), (8, 20), (8, 25), (9, 14), (9, 23), (10, 15), (10, 23), (11, 15), (12, 13), (12, 17), (12, 28), (13, 16), (13, 21), (16, 19), (16, 21), (17, 19), (18, 20), (18, 22), (18, 24), (18, 25), (18, 26), (18, 27), (19, 21), (19, 28), (21, 22), (21, 28)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27339.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27339.hasEdge 19 21 = true := by decide
  have hne0 : col 19 ≠ col 21 := PEqualNP.Outside.L_lib_27339.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 19 then 0 else if col v = col 21 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27339.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27339.perm_ne (col 19) (col 21) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 19 = 0 := by simp [col']
  have hv0 : col' 21 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27339.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27339.set_agree (PEqualNP.Outside.L_lib_27339.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27339.checkCert_sound hcol' PEqualNP.Outside.L_lib_27339.mainCert PEqualNP.Outside.L_lib_27339.initAssign hinit_agree PEqualNP.Outside.L_lib_27339.mainCert_ok
