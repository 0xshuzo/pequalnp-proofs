import PEqualNP.Defs
import Mathlib.Data.Fin.Basic

theorem PEqualNP.Outside.L_lib_24556 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (o : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) →
  (∀ u v, adj u v = true → o u v ≠ o v u) →
  (∀ w x y z : Fin n, adj w x = true → adj x y = true → adj y z = true →
      ¬ (o w x = true ∧ o x y = true ∧ o y z = true)) →
  ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  classical
  intro n adj o symm flip noThree
  let edge (u v : Fin n) := adj u v = true ∧ o u v = true
  let one (v : Fin n) := ∃ u, edge u v
  let two (v : Fin n) := ∃ w x, edge w x ∧ edge x v
  let c (v : Fin n) : Fin 3 := if two v then 2 else if one v then 1 else 0
  have rising (u v : Fin n) (e : edge u v) : c u < c v := by
    have noTwo : ¬ two u := by
      rintro ⟨w,x,wx,xu⟩
      exact noThree w x u v wx.1 xu.1 e.1 ⟨wx.2,xu.2,e.2⟩
    have hv : one v := ⟨u,e⟩
    by_cases hu : one u
    · obtain ⟨x,hx⟩ := hu
      have hv2 : two v := ⟨x,u,hx,e⟩
      have hu' : one u := ⟨x,hx⟩
      simp [c,noTwo,hu',hv2]
    · by_cases hv2 : two v <;> simp [c,noTwo,hu,hv,hv2]
  refine ⟨c,?_⟩
  intro u v adjUV
  cases h : o u v with
  | true =>
    intro eq
    have bad : (c u).val < (c v).val := rising u v ⟨adjUV,h⟩
    exact (Nat.lt_irrefl _) (eq ▸ bad)
  | false =>
    have rev : o v u = true := by
      have unequal := flip u v adjUV
      cases rev : o v u <;> simp_all
    intro eq
    have bad : (c v).val < (c u).val := rising v u ⟨(symm u v).symm.trans adjUV,rev⟩
    exact (Nat.lt_irrefl _) (eq ▸ bad)
