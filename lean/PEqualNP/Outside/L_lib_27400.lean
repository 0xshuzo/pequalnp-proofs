import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27400

private def edges : List (ℕ × ℕ) :=
  [(0, 5), (0, 10), (0, 18), (0, 19), (1, 6), (1, 18), (1, 19), (1, 30), (2, 15), (2, 17), (2, 23), (2, 27), (3, 4), (3, 10), (3, 11), (3, 19), (4, 20), (4, 24), (4, 26), (4, 30), (5, 13), (5, 29), (5, 31), (6, 21), (6, 25), (7, 15), (7, 17), (7, 32), (8, 9), (8, 15), (8, 22), (8, 32), (9, 15), (9, 22), (9, 30), (9, 31), (10, 15), (10, 16), (10, 31), (11, 14), (11, 26), (11, 32), (12, 17), (12, 21), (12, 25), (13, 18), (13, 20), (13, 26), (14, 15), (14, 22), (14, 27), (16, 17), (16, 25), (17, 20), (17, 22), (17, 23), (17, 24), (18, 21), (19, 24), (20, 21), (22, 23), (23, 32), (24, 28), (24, 30), (25, 28), (25, 29), (25, 30), (25, 31), (26, 28), (26, 29), (27, 32)]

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
  ((List.replicate 33 none).set 17 (some 0)).set 22 (some 1)

private def mainCert : Cert :=
  (.force 23 2 17 22 (.force 2 1 17 23 (.split 15 (.force 8 2 15 22 (.force 9 1 8 15 (.clash 9 22))) (.clash 2 15) (.force 7 1 15 17 (.force 8 0 15 22 (.force 9 1 8 15 (.clash 9 22)))))))

private lemma mainCert_ok : checkCert initAssign mainCert = true := by
  decide

private lemma perm_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
    (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_27400

theorem PEqualNP.Outside.L_lib_27400 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 10), (0, 18), (0, 19), (1, 6), (1, 18), (1, 19), (1, 30), (2, 15), (2, 17), (2, 23), (2, 27), (3, 4), (3, 10), (3, 11), (3, 19), (4, 20), (4, 24), (4, 26), (4, 30), (5, 13), (5, 29), (5, 31), (6, 21), (6, 25), (7, 15), (7, 17), (7, 32), (8, 9), (8, 15), (8, 22), (8, 32), (9, 15), (9, 22), (9, 30), (9, 31), (10, 15), (10, 16), (10, 31), (11, 14), (11, 26), (11, 32), (12, 17), (12, 21), (12, 25), (13, 18), (13, 20), (13, 26), (14, 15), (14, 22), (14, 27), (16, 17), (16, 25), (17, 20), (17, 22), (17, 23), (17, 24), (18, 21), (19, 24), (20, 21), (22, 23), (23, 32), (24, 28), (24, 30), (25, 28), (25, 29), (25, 30), (25, 31), (26, 28), (26, 29), (27, 32)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have hbase : ∀ e ∈ PEqualNP.Outside.L_lib_27400.edges, col e.1 ≠ col e.2 := hcol
  have hedge0 : PEqualNP.Outside.L_lib_27400.hasEdge 17 22 = true := by decide
  have hne0 : col 17 ≠ col 22 := PEqualNP.Outside.L_lib_27400.hasEdge_ne hbase hedge0
  let col' : ℕ → Fin 3 := fun v =>
    if col v = col 17 then 0 else if col v = col 22 then 1 else 2
  have hcol' : ∀ e ∈ PEqualNP.Outside.L_lib_27400.edges, col' e.1 ≠ col' e.2 := fun e he =>
    PEqualNP.Outside.L_lib_27400.perm_ne (col 17) (col 22) (col e.1) (col e.2) hne0 (hbase e he)
  have hu0 : col' 17 = 0 := by simp [col']
  have hv0 : col' 22 = 1 := by simp [col', hne0.symm]
  have hbase_agree : ∀ i ci, (List.replicate 33 (none : Option (Fin 3))).getD i none = some ci → col' i = ci := by
    intro i ci hi
    by_cases hlt : i < 33
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate] at hi; cases hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi
  have hinit_agree : ∀ i ci, PEqualNP.Outside.L_lib_27400.initAssign.getD i none = some ci → col' i = ci :=
    PEqualNP.Outside.L_lib_27400.set_agree (PEqualNP.Outside.L_lib_27400.set_agree hbase_agree hu0) hv0
  exact PEqualNP.Outside.L_lib_27400.checkCert_sound hcol' PEqualNP.Outside.L_lib_27400.mainCert PEqualNP.Outside.L_lib_27400.initAssign hinit_agree PEqualNP.Outside.L_lib_27400.mainCert_ok
