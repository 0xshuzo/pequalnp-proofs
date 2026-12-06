import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27342

private def edges : List (ℕ × ℕ) :=
  [(0, 13), (0, 15), (0, 21), (1, 16), (1, 23), (1, 25), (1, 27), (2, 9), (2, 13), (2, 19), (3, 16), (3, 22), (3, 27), (4, 9), (4, 13), (4, 26), (5, 7), (5, 14), (5, 17), (5, 19), (6, 13), (6, 14), (6, 19), (7, 10), (7, 13), (8, 13), (8, 14), (8, 20), (9, 15), (9, 28), (10, 12), (10, 14), (10, 20), (11, 13), (11, 20), (11, 21), (12, 13), (12, 18), (13, 17), (13, 24), (13, 25), (15, 22), (15, 26), (16, 23), (16, 27), (17, 28), (18, 20), (18, 21), (18, 24), (19, 28), (21, 26), (22, 23), (24, 26), (25, 27), (25, 28)]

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
  ((List.replicate 29 none).set 13 (some 0)).set 17 (some 1)

private def mainCert : Cert :=
  (.split 5 (.split 14 (.clash 5 14) (.force 6 2 13 14 (.force 8 2 13 14 (.force 19 1 5 6 (.force 2 2 13 19 (.split 9 (.force 28 2 9 19 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 23 2 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.split 10 (.force 20 1 8 10 (.force 11 2 13 20 (.force 21 0 0 11 (.force 18 2 20 21 (.force 12 1 13 18 (.force 24 1 13 18 (.force 26 1 15 21 (.clash 24 26)))))))) (.clash 10 14) (.force 7 1 13 10 (.force 12 1 10 13 (.split 18 (.force 20 1 10 18 (.force 11 2 13 20 (.force 21 0 0 11 (.clash 18 21)))) (.clash 12 18) (.force 21 0 0 18 (.force 24 1 13 18 (.force 26 1 15 21 (.clash 24 26))))))))))))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 23 0 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.split 10 (.force 20 1 8 10 (.force 11 2 13 20 (.force 21 0 0 11 (.force 18 2 20 21 (.force 12 1 13 18 (.force 24 1 13 18 (.force 26 1 15 21 (.clash 24 26)))))))) (.clash 10 14) (.force 7 1 13 10 (.force 12 1 10 13 (.split 18 (.force 20 1 10 18 (.force 11 2 13 20 (.force 21 0 0 11 (.clash 18 21)))) (.clash 12 18) (.force 21 0 0 18 (.force 24 1 13 18 (.force 26 1 15 21 (.clash 24 26)))))))))))))))))) (.force 4 2 9 13 (.split 10 (.force 20 1 8 10 (.force 11 2 13 20 (.split 15 (.force 26 1 4 15 (.force 21 0 11 26 (.force 18 2 20 21 (.force 12 1 13 18 (.force 24 1 13 18 (.clash 24 26)))))) (.clash 9 15) (.force 0 1 13 15 (.force 21 0 0 11 (.force 18 2 20 21 (.force 12 1 13 18 (.force 24 1 13 18 (.force 26 1 15 21 (.clash 24 26)))))))))) (.clash 10 14) (.force 7 1 13 10 (.force 12 1 10 13 (.split 15 (.force 26 1 4 15 (.force 24 2 13 26 (.force 18 0 12 24 (.force 20 1 10 18 (.force 11 2 13 20 (.force 21 1 11 18 (.clash 21 26))))))) (.clash 9 15) (.force 0 1 13 15 (.split 18 (.force 20 1 10 18 (.force 11 2 13 20 (.force 21 0 0 11 (.clash 18 21)))) (.clash 12 18) (.force 21 0 0 18 (.force 24 1 13 18 (.force 26 1 15 21 (.clash 24 26))))))))))) (.clash 2 9)))))) (.force 6 1 13 14 (.force 8 1 13 14 (.force 19 2 5 6 (.force 2 1 13 19 (.force 28 0 17 19 (.force 9 2 2 28 (.force 4 1 9 13 (.split 10 (.force 20 2 8 10 (.force 11 1 13 20 (.split 15 (.force 26 2 4 15 (.force 21 0 11 26 (.force 18 1 20 21 (.force 12 2 13 18 (.force 24 2 13 18 (.clash 24 26)))))) (.force 0 2 13 15 (.force 21 0 0 11 (.force 18 1 20 21 (.force 12 2 13 18 (.force 24 2 13 18 (.force 26 2 15 21 (.clash 24 26))))))) (.clash 9 15)))) (.force 7 2 13 10 (.force 12 2 10 13 (.split 15 (.force 26 2 4 15 (.force 24 1 13 26 (.force 18 0 12 24 (.force 20 2 10 18 (.force 11 1 13 20 (.force 21 2 11 18 (.clash 21 26))))))) (.force 0 2 13 15 (.split 18 (.force 20 2 10 18 (.force 11 1 13 20 (.force 21 0 0 11 (.clash 18 21)))) (.force 21 0 0 18 (.force 24 2 13 18 (.force 26 2 15 21 (.clash 24 26)))) (.clash 12 18))) (.clash 9 15)))) (.clash 10 14)))))))))) (.clash 5 17) (.force 7 1 5 13 (.split 10 (.force 14 1 5 10 (.force 6 2 13 14 (.force 8 2 13 14 (.force 20 1 8 10 (.force 11 2 13 20 (.split 18 (.force 21 1 11 18 (.force 0 2 13 21 (.split 15 (.force 26 2 15 21 (.force 4 1 13 26 (.force 9 2 4 15 (.force 2 1 9 13 (.force 19 0 2 6 (.force 24 1 18 26 (.force 28 0 9 17 (.clash 19 28)))))))) (.split 9 (.force 28 2 9 17 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 22 2 3 15 (.force 23 2 1 16 (.clash 22 23)))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 22 0 3 15 (.force 23 0 1 16 (.clash 22 23))))))))) (.clash 9 15) (.force 2 1 9 13 (.force 4 1 9 13 (.force 19 0 2 6 (.force 28 0 9 17 (.clash 19 28)))))) (.clash 0 15)))) (.clash 18 20) (.force 12 1 13 18 (.force 24 1 13 18 (.split 19 (.force 28 2 17 19 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 23 2 1 16 (.force 22 1 3 23 (.split 9 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))) (.force 2 2 9 19 (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 22 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26))))))) (.clash 9 28))))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 23 0 1 16 (.force 22 1 3 23 (.split 9 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))) (.force 2 2 9 19 (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 22 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26))))))) (.clash 9 28)))))))))) (.force 2 2 13 19 (.split 9 (.force 28 2 9 19 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 23 2 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26)))))))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 23 0 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))))))))))) (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 9 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26)))))) (.clash 2 9))) (.clash 5 19)))))))))) (.clash 7 10) (.force 12 1 10 13 (.split 14 (.split 18 (.force 20 1 10 18 (.force 8 2 14 20 (.force 11 2 13 20 (.force 21 1 11 18 (.force 0 2 13 21 (.split 15 (.force 26 2 15 21 (.force 4 1 13 26 (.force 9 2 4 15 (.force 2 1 9 13 (.force 19 0 2 5 (.force 24 1 18 26 (.force 28 0 9 17 (.clash 19 28)))))))) (.split 9 (.force 28 2 9 17 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 22 2 3 15 (.force 23 2 1 16 (.clash 22 23)))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 22 0 3 15 (.force 23 0 1 16 (.clash 22 23))))))))) (.clash 9 15) (.force 2 1 9 13 (.force 4 1 9 13 (.force 19 0 2 5 (.force 28 0 9 17 (.clash 19 28)))))) (.clash 0 15))))))) (.clash 12 18) (.force 24 1 13 18 (.split 19 (.force 28 2 17 19 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 23 2 1 16 (.force 22 1 3 23 (.split 9 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))) (.force 2 2 9 19 (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 22 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26))))))) (.clash 9 28))))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 23 0 1 16 (.force 22 1 3 23 (.split 9 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))) (.force 2 2 9 19 (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 22 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26))))))) (.clash 9 28)))))))))) (.force 2 2 13 19 (.force 6 2 14 19 (.split 9 (.force 28 2 9 19 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 23 2 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26)))))))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 23 0 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))))))))))) (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 9 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26)))))) (.clash 2 9)))) (.clash 5 19)))) (.force 6 2 13 14 (.force 8 2 13 14 (.split 18 (.force 20 1 10 18 (.force 11 2 13 20 (.force 21 1 11 18 (.force 0 2 13 21 (.split 15 (.force 26 2 15 21 (.force 4 1 13 26 (.force 9 2 4 15 (.force 2 1 9 13 (.force 19 0 2 6 (.force 24 1 18 26 (.force 28 0 9 17 (.clash 19 28)))))))) (.split 9 (.force 28 2 9 17 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 22 2 3 15 (.force 23 2 1 16 (.clash 22 23)))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 22 0 3 15 (.force 23 0 1 16 (.clash 22 23))))))))) (.clash 9 15) (.force 2 1 9 13 (.force 4 1 9 13 (.force 19 0 2 6 (.force 28 0 9 17 (.clash 19 28)))))) (.clash 0 15)))))) (.clash 12 18) (.force 24 1 13 18 (.split 19 (.force 28 2 17 19 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 23 2 1 16 (.force 22 1 3 23 (.split 9 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))) (.force 2 2 9 19 (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 22 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26))))))) (.clash 9 28))))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 23 0 1 16 (.force 22 1 3 23 (.split 9 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))) (.force 2 2 9 19 (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 22 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26))))))) (.clash 9 28)))))))))) (.force 2 2 13 19 (.split 9 (.force 28 2 9 19 (.force 25 1 13 28 (.split 1 (.force 27 2 1 25 (.force 16 1 1 27 (.force 3 0 16 27 (.force 23 2 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26)))))))))) (.clash 1 25) (.force 27 0 1 25 (.force 16 1 1 27 (.force 3 2 16 27 (.force 23 0 1 16 (.force 22 1 3 23 (.force 15 2 9 22 (.force 0 1 13 15 (.force 21 0 0 18 (.force 26 1 15 21 (.clash 24 26))))))))))))) (.force 4 2 9 13 (.force 26 0 4 24 (.force 15 2 9 26 (.force 0 1 13 15 (.force 21 0 0 18 (.clash 21 26)))))) (.clash 2 9))) (.clash 5 19)))))) (.clash 5 14))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27342

theorem PEqualNP.Outside.L_lib_27342 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 13), (0, 15), (0, 21), (1, 16), (1, 23), (1, 25), (1, 27), (2, 9), (2, 13), (2, 19), (3, 16), (3, 22), (3, 27), (4, 9), (4, 13), (4, 26), (5, 7), (5, 14), (5, 17), (5, 19), (6, 13), (6, 14), (6, 19), (7, 10), (7, 13), (8, 13), (8, 14), (8, 20), (9, 15), (9, 28), (10, 12), (10, 14), (10, 20), (11, 13), (11, 20), (11, 21), (12, 13), (12, 18), (13, 17), (13, 24), (13, 25), (15, 22), (15, 26), (16, 23), (16, 27), (17, 28), (18, 20), (18, 21), (18, 24), (19, 28), (21, 26), (22, 23), (24, 26), (25, 27), (25, 28)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27342.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27342.hasEdge 13 17 = true := by decide
  have hne0 : col 13 ≠ col 17 := PEqualNP.Outside.L_lib_27342.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 13 then 0 else if col v = col 17 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27342.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27342.perm_ne (col 13) (col 17) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 13 = 0 := by simp [col']
  have hv0 : col' 17 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27342.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27342.set_agree (PEqualNP.Outside.L_lib_27342.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27342.checkCert_sound hcol' PEqualNP.Outside.L_lib_27342.mainCert PEqualNP.Outside.L_lib_27342.initAssign hinit_agree PEqualNP.Outside.L_lib_27342.mainCert_ok
