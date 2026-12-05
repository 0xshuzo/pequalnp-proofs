import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_24633 : ∀ T : ℕ → (k : ℕ) → (Fin k → Fin k → Bool) → Prop,
  (∀ (k : ℕ) (g : Fin k → Fin k → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
      (∃ f : Fin 4 → Fin k, ∀ i j, i ≠ j → g (f i) (f j) = true) → T 0 k g) →
  (∀ (s1 s2 n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
      (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
      (x1 y1 : Fin n1) (x2 y2 : Fin n2),
      T s1 n1 adj1 → T s2 n2 adj2 →
      (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
      adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
      (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
      (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
      adjH (f1 y1) (f2 y2) = true →
      T (s1 + s2 + 1) m adjH) →
  ∀ j : ℕ, T j (2 * j + 4)
    (fun (u v : Fin (2 * j + 4)) =>
      if u ≠ v ∧ (u.val = 2 * j + 3 ∨ v.val = 2 * j + 3 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val + 1 = 2 * j + 3) ∨ (v.val = 0 ∧ u.val + 1 = 2 * j + 3)) then true else false) := by
  intro T hbase hjoin j
  have hK4 : T 0 4 (fun u v => decide (u ≠ v)) :=
    hbase 4 _ (by decide) (by decide) ⟨id, by decide⟩
  induction j with
  | zero =>
    exact hbase _ _ (by decide) (by decide) ⟨id, by decide⟩
  | succ j ih =>
    refine hjoin j 0 (2 * j + 4) 4 (2 * (j + 1) + 4) _ (fun u v => decide (u ≠ v)) _
      (fun u => ⟨if u.val = 2 * j + 3 then 2 * j + 5 else u.val,
        by have := u.isLt; split <;> omega⟩)
      (fun i => ⟨if i.val = 3 then 2 * j + 5 else 2 * j + 2 + i.val,
        by have := i.isLt; split <;> omega⟩)
      ⟨2 * j + 2, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ih hK4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro u v
      simp only [ne_eq, Fin.ext_iff]
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | simp_all <;> omega
    · intro u; simp
    · simp only [ne_eq, Fin.ext_iff]; split_ifs with h <;> first | rfl | (exfalso; omega) | simp_all <;> omega
    · decide
    · simp only [Fin.ext_iff]; simp
    · intro u v h hn1 hn2
      have hu := u.isLt; have hv := v.isLt
      simp only [ne_eq, Fin.ext_iff] at h hn1 hn2 ⊢
      split_ifs at h ⊢ <;> first | rfl | (exfalso; omega) | simp_all <;> omega
    · intro u v h hn1 hn2
      have hu := u.isLt; have hv := v.isLt
      simp only [ne_eq, Fin.ext_iff] at h hn1 hn2 ⊢
      split_ifs at h ⊢ <;> first | rfl | (exfalso; omega) | simp_all <;> omega
    · simp only [ne_eq, Fin.ext_iff]; split_ifs with h <;> first | rfl | (exfalso; omega) | simp_all <;> omega
