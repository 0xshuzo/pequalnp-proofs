import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27349

private def edges : List (ℕ × ℕ) :=
  [(0, 8), (0, 22), (0, 27), (1, 18), (1, 21), (1, 23), (1, 28), (2, 5), (2, 15), (2, 16), (2, 23), (3, 4), (3, 10), (3, 11), (3, 15), (3, 19), (3, 20), (4, 10), (4, 13), (4, 14), (5, 7), (5, 10), (6, 10), (6, 14), (6, 20), (7, 9), (7, 16), (7, 19), (7, 21), (7, 23), (8, 11), (8, 15), (8, 18), (8, 28), (9, 23), (9, 24), (9, 25), (9, 26), (10, 26), (11, 17), (12, 13), (12, 16), (12, 26), (12, 27), (13, 14), (13, 20), (15, 19), (15, 27), (16, 24), (16, 25), (17, 18), (17, 19), (17, 21), (19, 26), (21, 24), (22, 23), (22, 25), (22, 28), (23, 24), (24, 26), (25, 27)]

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
  ((List.replicate 29 none).set 7 (some 0)).set 16 (some 1)

private def mainCert : Cert :=
  (.split 23 (.clash 7 23) (.force 9 2 7 23 (.force 24 0 9 23 (.force 25 0 9 16 (.force 22 2 23 25 (.force 26 1 9 24 (.force 19 2 7 26 (.split 3 (.force 10 2 3 26 (.force 4 1 3 10 (.force 5 1 7 10 (.force 15 1 3 19 (.force 27 2 15 25 (.force 12 0 26 27 (.force 13 2 4 12 (.force 14 0 4 13 (.force 6 1 10 14 (.force 20 2 3 6 (.clash 13 20))))))))))) (.force 15 0 3 19 (.force 2 2 15 23 (.force 5 1 2 7 (.split 8 (.clash 8 15) (.force 0 0 8 22 (.force 28 0 8 22 (.force 1 2 23 28 (.force 18 0 1 8 (.force 17 1 18 19 (.force 21 1 1 24 (.clash 17 21))))))) (.force 11 0 3 8 (.force 17 1 11 19 (.force 18 0 8 17 (.force 1 2 18 23 (.force 21 1 1 24 (.clash 17 21)))))))))) (.clash 3 19)))))))) (.force 2 0 16 23 (.force 9 1 7 23 (.force 24 0 16 23 (.force 26 2 9 24 (.force 12 0 16 26 (.force 19 1 7 26 (.force 15 2 2 19 (.force 3 0 15 19 (.force 10 1 3 26 (.force 4 2 3 10 (.force 5 2 7 10 (.force 13 1 4 12 (.force 14 0 4 13 (.force 6 2 10 14 (.force 20 1 3 6 (.clash 13 20)))))))))))))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27349

theorem PEqualNP.Outside.L_lib_27349 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 8), (0, 22), (0, 27), (1, 18), (1, 21), (1, 23), (1, 28), (2, 5), (2, 15), (2, 16), (2, 23), (3, 4), (3, 10), (3, 11), (3, 15), (3, 19), (3, 20), (4, 10), (4, 13), (4, 14), (5, 7), (5, 10), (6, 10), (6, 14), (6, 20), (7, 9), (7, 16), (7, 19), (7, 21), (7, 23), (8, 11), (8, 15), (8, 18), (8, 28), (9, 23), (9, 24), (9, 25), (9, 26), (10, 26), (11, 17), (12, 13), (12, 16), (12, 26), (12, 27), (13, 14), (13, 20), (15, 19), (15, 27), (16, 24), (16, 25), (17, 18), (17, 19), (17, 21), (19, 26), (21, 24), (22, 23), (22, 25), (22, 28), (23, 24), (24, 26), (25, 27)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27349.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27349.hasEdge 7 16 = true := by decide
  have hne0 : col 7 ≠ col 16 := PEqualNP.Outside.L_lib_27349.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 7 then 0 else if col v = col 16 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27349.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27349.perm_ne (col 7) (col 16) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 7 = 0 := by simp [col']
  have hv0 : col' 16 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 29 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 29
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27349.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27349.set_agree (PEqualNP.Outside.L_lib_27349.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27349.checkCert_sound hcol' PEqualNP.Outside.L_lib_27349.mainCert PEqualNP.Outside.L_lib_27349.initAssign hinit_agree PEqualNP.Outside.L_lib_27349.mainCert_ok
