import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27344

private def edges : List (ℕ × ℕ) :=
  [(0, 8), (0, 23), (0, 26), (0, 28), (1, 11), (1, 14), (1, 22), (1, 24), (2, 3), (2, 4), (2, 16), (2, 27), (3, 5), (3, 15), (4, 5), (4, 8), (5, 10), (5, 19), (5, 25), (5, 26), (5, 28), (6, 10), (6, 12), (6, 13), (6, 14), (6, 15), (6, 17), (6, 19), (6, 21), (6, 22), (7, 9), (7, 14), (7, 23), (7, 24), (8, 16), (8, 19), (9, 13), (9, 17), (9, 20), (10, 27), (11, 12), (11, 18), (11, 21), (12, 24), (13, 18), (15, 27), (15, 28), (16, 25), (16, 26), (17, 24), (18, 20), (18, 22), (20, 21), (20, 23), (25, 27)]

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
  ((List.replicate 29 none).set 6 (some 0)).set 21 (some 1)

private def mainCert : Cert :=
  (.split 11 (.split 1 (.clash 1 11) (.force 14 2 1 6 (.force 22 2 1 6 (.force 18 1 11 22 (.force 13 2 6 18 (.split 7 (.force 9 1 7 13 (.force 17 2 6 9 (.force 24 2 1 7 (.clash 17 24)))) (.force 9 0 7 13 (.force 20 2 9 21 (.force 23 0 7 20 (.split 0 (.clash 0 23) (.split 8 (.split 15 (.clash 6 15) (.split 16 (.clash 8 16) (.split 2 (.force 3 2 2 15 (.force 27 2 2 15 (.force 10 1 6 27 (.force 5 0 3 10 (.force 25 2 5 16 (.clash 25 27)))))) (.clash 2 16) (.force 3 0 2 15 (.force 4 1 2 8 (.force 5 2 3 4 (.force 10 1 5 6 (.force 19 1 5 8 (.force 25 0 5 16 (.force 26 0 16 5 (.force 27 0 2 15 (.clash 25 27)))))))))) (.force 26 0 0 16 (.split 5 (.clash 5 26) (.force 4 2 5 8 (.force 10 2 5 6 (.force 19 2 5 8 (.force 25 0 5 16 (.force 27 0 10 15 (.clash 25 27)))))) (.force 3 0 5 15 (.force 2 1 3 16 (.force 4 0 2 5 (.clash 4 8))))))) (.force 28 0 0 15 (.split 5 (.clash 5 28) (.force 3 0 5 15 (.force 4 2 5 8 (.force 2 1 3 4 (.force 10 2 5 6 (.force 16 2 2 8 (.force 19 2 5 8 (.force 25 0 5 16 (.force 26 0 5 16 (.force 27 0 2 15 (.clash 25 27)))))))))) (.force 4 1 5 8 (.force 10 1 5 6 (.force 19 1 5 8 (.force 26 0 0 5 (.force 27 0 10 15 (.force 2 2 4 27 (.force 16 1 2 26 (.force 25 0 5 16 (.clash 25 27)))))))))))) (.clash 0 8) (.force 19 1 6 8 (.split 5 (.force 4 1 5 8 (.force 26 2 0 5 (.force 28 2 0 5 (.force 15 1 6 28 (.force 3 2 5 15 (.force 2 0 3 4 (.force 16 1 2 26 (.force 25 2 5 16 (.force 27 2 2 15 (.clash 25 27)))))))))) (.clash 5 19) (.force 10 1 5 6 (.force 26 0 0 5 (.force 16 1 8 26 (.force 25 0 5 16 (.force 27 2 10 25 (.force 2 0 16 27 (.force 3 1 2 5 (.force 4 1 2 8 (.force 15 2 3 6 (.clash 15 27))))))))))))) (.split 8 (.split 15 (.clash 6 15) (.force 28 0 0 15 (.split 5 (.clash 5 28) (.force 4 2 5 8 (.force 10 2 5 6 (.force 19 2 5 8 (.force 26 0 0 5 (.force 27 0 10 15 (.force 2 1 4 27 (.force 16 2 2 26 (.force 25 0 5 16 (.clash 25 27))))))))) (.force 3 0 5 15 (.force 4 1 5 8 (.force 2 2 3 4 (.force 10 1 5 6 (.force 16 1 2 8 (.force 19 1 5 8 (.force 25 0 5 16 (.force 26 0 5 16 (.force 27 0 2 15 (.clash 25 27)))))))))))) (.split 16 (.clash 8 16) (.force 26 0 0 16 (.split 5 (.clash 5 26) (.force 3 0 5 15 (.force 2 2 3 16 (.force 4 0 2 5 (.clash 4 8)))) (.force 4 1 5 8 (.force 10 1 5 6 (.force 19 1 5 8 (.force 25 0 5 16 (.force 27 0 10 15 (.clash 25 27)))))))) (.split 2 (.force 3 1 2 15 (.force 27 1 2 15 (.force 10 2 6 27 (.force 5 0 3 10 (.force 25 1 5 16 (.clash 25 27)))))) (.force 3 0 2 15 (.force 4 2 2 8 (.force 5 1 3 4 (.force 10 2 5 6 (.force 19 2 5 8 (.force 25 0 5 16 (.force 26 0 16 5 (.force 27 0 2 15 (.clash 25 27))))))))) (.clash 2 16)))) (.force 19 2 6 8 (.split 5 (.force 4 2 5 8 (.force 26 1 0 5 (.force 28 1 0 5 (.force 15 2 6 28 (.force 3 1 5 15 (.force 2 0 3 4 (.force 16 2 2 26 (.force 25 1 5 16 (.force 27 1 2 15 (.clash 25 27)))))))))) (.force 10 2 5 6 (.force 26 0 0 5 (.force 16 2 8 26 (.force 25 0 5 16 (.force 27 1 10 25 (.force 2 0 16 27 (.force 3 2 2 5 (.force 4 2 2 8 (.force 15 1 3 6 (.clash 15 27)))))))))) (.clash 5 19))) (.clash 0 8)))))) (.clash 7 14)))))) (.force 14 1 1 6 (.force 22 1 1 6 (.force 18 2 11 22 (.force 13 1 6 18 (.force 20 0 18 21 (.force 9 2 13 20 (.force 7 0 9 14 (.force 17 1 6 9 (.force 24 1 1 7 (.clash 17 24))))))))))) (.clash 11 21) (.force 12 1 6 11 (.split 1 (.force 24 2 1 12 (.force 17 1 6 24 (.split 7 (.force 9 2 7 17 (.force 13 1 6 9 (.force 18 0 11 13 (.force 20 1 9 18 (.clash 20 21))))) (.force 14 2 6 7 (.split 9 (.force 20 2 9 21 (.force 23 0 7 20 (.split 0 (.clash 0 23) (.split 8 (.split 15 (.clash 6 15) (.split 16 (.clash 8 16) (.split 2 (.force 3 2 2 15 (.force 27 2 2 15 (.force 10 1 6 27 (.force 5 0 3 10 (.force 25 2 5 16 (.clash 25 27)))))) (.clash 2 16) (.force 3 0 2 15 (.force 4 1 2 8 (.force 5 2 3 4 (.force 10 1 5 6 (.force 19 1 5 8 (.force 25 0 5 16 (.force 26 0 16 5 (.force 27 0 2 15 (.clash 25 27)))))))))) (.force 26 0 0 16 (.split 5 (.clash 5 26) (.force 4 2 5 8 (.force 10 2 5 6 (.force 19 2 5 8 (.force 25 0 5 16 (.force 27 0 10 15 (.clash 25 27)))))) (.force 3 0 5 15 (.force 2 1 3 16 (.force 4 0 2 5 (.clash 4 8))))))) (.force 28 0 0 15 (.split 5 (.clash 5 28) (.force 3 0 5 15 (.force 4 2 5 8 (.force 2 1 3 4 (.force 10 2 5 6 (.force 16 2 2 8 (.force 19 2 5 8 (.force 25 0 5 16 (.force 26 0 5 16 (.force 27 0 2 15 (.clash 25 27)))))))))) (.force 4 1 5 8 (.force 10 1 5 6 (.force 19 1 5 8 (.force 26 0 0 5 (.force 27 0 10 15 (.force 2 2 4 27 (.force 16 1 2 26 (.force 25 0 5 16 (.clash 25 27)))))))))))) (.clash 0 8) (.force 19 1 6 8 (.split 5 (.force 4 1 5 8 (.force 26 2 0 5 (.force 28 2 0 5 (.force 15 1 6 28 (.force 3 2 5 15 (.force 2 0 3 4 (.force 16 1 2 26 (.force 25 2 5 16 (.force 27 2 2 15 (.clash 25 27)))))))))) (.clash 5 19) (.force 10 1 5 6 (.force 26 0 0 5 (.force 16 1 8 26 (.force 25 0 5 16 (.force 27 2 10 25 (.force 2 0 16 27 (.force 3 1 2 5 (.force 4 1 2 8 (.force 15 2 3 6 (.clash 15 27))))))))))))) (.split 8 (.split 15 (.clash 6 15) (.force 28 0 0 15 (.split 5 (.clash 5 28) (.force 4 2 5 8 (.force 10 2 5 6 (.force 19 2 5 8 (.force 26 0 0 5 (.force 27 0 10 15 (.force 2 1 4 27 (.force 16 2 2 26 (.force 25 0 5 16 (.clash 25 27))))))))) (.force 3 0 5 15 (.force 4 1 5 8 (.force 2 2 3 4 (.force 10 1 5 6 (.force 16 1 2 8 (.force 19 1 5 8 (.force 25 0 5 16 (.force 26 0 5 16 (.force 27 0 2 15 (.clash 25 27)))))))))))) (.split 16 (.clash 8 16) (.force 26 0 0 16 (.split 5 (.clash 5 26) (.force 3 0 5 15 (.force 2 2 3 16 (.force 4 0 2 5 (.clash 4 8)))) (.force 4 1 5 8 (.force 10 1 5 6 (.force 19 1 5 8 (.force 25 0 5 16 (.force 27 0 10 15 (.clash 25 27)))))))) (.split 2 (.force 3 1 2 15 (.force 27 1 2 15 (.force 10 2 6 27 (.force 5 0 3 10 (.force 25 1 5 16 (.clash 25 27)))))) (.force 3 0 2 15 (.force 4 2 2 8 (.force 5 1 3 4 (.force 10 2 5 6 (.force 19 2 5 8 (.force 25 0 5 16 (.force 26 0 16 5 (.force 27 0 2 15 (.clash 25 27))))))))) (.clash 2 16)))) (.force 19 2 6 8 (.split 5 (.force 4 2 5 8 (.force 26 1 0 5 (.force 28 1 0 5 (.force 15 2 6 28 (.force 3 1 5 15 (.force 2 0 3 4 (.force 16 2 2 26 (.force 25 1 5 16 (.force 27 1 2 15 (.clash 25 27)))))))))) (.force 10 2 5 6 (.force 26 0 0 5 (.force 16 2 8 26 (.force 25 0 5 16 (.force 27 1 10 25 (.force 2 0 16 27 (.force 3 2 2 5 (.force 4 2 2 8 (.force 15 1 3 6 (.clash 15 27)))))))))) (.clash 5 19))) (.clash 0 8))))) (.clash 7 9) (.force 13 1 6 9 (.force 18 0 11 13 (.force 20 1 9 18 (.clash 20 21)))))) (.clash 7 24)))) (.force 14 2 1 6 (.force 22 2 1 6 (.split 7 (.force 24 2 12 7 (.force 17 1 6 24 (.force 9 2 7 17 (.force 13 1 6 9 (.force 18 0 22 13 (.force 20 1 9 18 (.clash 20 21))))))) (.split 9 (.force 20 2 9 21 (.force 23 0 7 20 (.split 0 (.clash 0 23) (.split 8 (.split 15 (.clash 6 15) (.split 16 (.clash 8 16) (.split 2 (.force 3 2 2 15 (.force 27 2 2 15 (.force 10 1 6 27 (.force 5 0 3 10 (.force 25 2 5 16 (.clash 25 27)))))) (.clash 2 16) (.force 3 0 2 15 (.force 4 1 2 8 (.force 5 2 3 4 (.force 10 1 5 6 (.force 19 1 5 8 (.force 25 0 5 16 (.force 26 0 16 5 (.force 27 0 2 15 (.clash 25 27)))))))))) (.force 26 0 0 16 (.split 5 (.clash 5 26) (.force 4 2 5 8 (.force 10 2 5 6 (.force 19 2 5 8 (.force 25 0 5 16 (.force 27 0 10 15 (.clash 25 27)))))) (.force 3 0 5 15 (.force 2 1 3 16 (.force 4 0 2 5 (.clash 4 8))))))) (.force 28 0 0 15 (.split 5 (.clash 5 28) (.force 3 0 5 15 (.force 4 2 5 8 (.force 2 1 3 4 (.force 10 2 5 6 (.force 16 2 2 8 (.force 19 2 5 8 (.force 25 0 5 16 (.force 26 0 5 16 (.force 27 0 2 15 (.clash 25 27)))))))))) (.force 4 1 5 8 (.force 10 1 5 6 (.force 19 1 5 8 (.force 26 0 0 5 (.force 27 0 10 15 (.force 2 2 4 27 (.force 16 1 2 26 (.force 25 0 5 16 (.clash 25 27)))))))))))) (.clash 0 8) (.force 19 1 6 8 (.split 5 (.force 4 1 5 8 (.force 26 2 0 5 (.force 28 2 0 5 (.force 15 1 6 28 (.force 3 2 5 15 (.force 2 0 3 4 (.force 16 1 2 26 (.force 25 2 5 16 (.force 27 2 2 15 (.clash 25 27)))))))))) (.clash 5 19) (.force 10 1 5 6 (.force 26 0 0 5 (.force 16 1 8 26 (.force 25 0 5 16 (.force 27 2 10 25 (.force 2 0 16 27 (.force 3 1 2 5 (.force 4 1 2 8 (.force 15 2 3 6 (.clash 15 27))))))))))))) (.split 8 (.split 15 (.clash 6 15) (.force 28 0 0 15 (.split 5 (.clash 5 28) (.force 4 2 5 8 (.force 10 2 5 6 (.force 19 2 5 8 (.force 26 0 0 5 (.force 27 0 10 15 (.force 2 1 4 27 (.force 16 2 2 26 (.force 25 0 5 16 (.clash 25 27))))))))) (.force 3 0 5 15 (.force 4 1 5 8 (.force 2 2 3 4 (.force 10 1 5 6 (.force 16 1 2 8 (.force 19 1 5 8 (.force 25 0 5 16 (.force 26 0 5 16 (.force 27 0 2 15 (.clash 25 27)))))))))))) (.split 16 (.clash 8 16) (.force 26 0 0 16 (.split 5 (.clash 5 26) (.force 3 0 5 15 (.force 2 2 3 16 (.force 4 0 2 5 (.clash 4 8)))) (.force 4 1 5 8 (.force 10 1 5 6 (.force 19 1 5 8 (.force 25 0 5 16 (.force 27 0 10 15 (.clash 25 27)))))))) (.split 2 (.force 3 1 2 15 (.force 27 1 2 15 (.force 10 2 6 27 (.force 5 0 3 10 (.force 25 1 5 16 (.clash 25 27)))))) (.force 3 0 2 15 (.force 4 2 2 8 (.force 5 1 3 4 (.force 10 2 5 6 (.force 19 2 5 8 (.force 25 0 5 16 (.force 26 0 16 5 (.force 27 0 2 15 (.clash 25 27))))))))) (.clash 2 16)))) (.force 19 2 6 8 (.split 5 (.force 4 2 5 8 (.force 26 1 0 5 (.force 28 1 0 5 (.force 15 2 6 28 (.force 3 1 5 15 (.force 2 0 3 4 (.force 16 2 2 26 (.force 25 1 5 16 (.force 27 1 2 15 (.clash 25 27)))))))))) (.force 10 2 5 6 (.force 26 0 0 5 (.force 16 2 8 26 (.force 25 0 5 16 (.force 27 1 10 25 (.force 2 0 16 27 (.force 3 2 2 5 (.force 4 2 2 8 (.force 15 1 3 6 (.clash 15 27)))))))))) (.clash 5 19))) (.clash 0 8))))) (.clash 7 9) (.force 13 1 6 9 (.force 17 1 6 9 (.force 18 0 22 13 (.force 20 1 9 18 (.clash 20 21)))))) (.clash 7 14)))) (.clash 1 11))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27344

theorem PEqualNP.Outside.L_lib_27344 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 8), (0, 23), (0, 26), (0, 28), (1, 11), (1, 14), (1, 22), (1, 24), (2, 3), (2, 4), (2, 16), (2, 27), (3, 5), (3, 15), (4, 5), (4, 8), (5, 10), (5, 19), (5, 25), (5, 26), (5, 28), (6, 10), (6, 12), (6, 13), (6, 14), (6, 15), (6, 17), (6, 19), (6, 21), (6, 22), (7, 9), (7, 14), (7, 23), (7, 24), (8, 16), (8, 19), (9, 13), (9, 17), (9, 20), (10, 27), (11, 12), (11, 18), (11, 21), (12, 24), (13, 18), (15, 27), (15, 28), (16, 25), (16, 26), (17, 24), (18, 20), (18, 22), (20, 21), (20, 23), (25, 27)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27344.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27344.hasEdge 6 21 = true := by decide
  have hne0 : col 6 ≠ col 21 := PEqualNP.Outside.L_lib_27344.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 6 then 0 else if col v = col 21 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27344.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27344.perm_ne (col 6) (col 21) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 6 = 0 := by simp [col']
  have hv0 : col' 21 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27344.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27344.set_agree (PEqualNP.Outside.L_lib_27344.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27344.checkCert_sound hcol' PEqualNP.Outside.L_lib_27344.mainCert PEqualNP.Outside.L_lib_27344.initAssign hinit_agree PEqualNP.Outside.L_lib_27344.mainCert_ok
