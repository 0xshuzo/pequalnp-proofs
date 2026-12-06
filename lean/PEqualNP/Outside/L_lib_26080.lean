import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26080 :
    ∀ (d : ℕ) (pos neg : Fin d → Fin d → Prop),
  ((∃ S : Finset (Fin d), (∃ a : Fin d, a ∈ S ∧ ∃ b : Fin d, b ∉ S ∧ pos a b) ∧
      (∀ a : Fin d, a ∈ S → ∀ b : Fin d, b ∉ S → ¬ neg a b)) ↔
   (∃ a b : Fin d, pos a b ∧ ¬ Relation.ReflTransGen neg a b)) := by
  classical
  intro d pos neg
  constructor
  · rintro ⟨S, ⟨a, ha, b, hb, hp⟩, H⟩
    have closed (u : Fin d) (walk : Relation.ReflTransGen neg a u) : u ∈ S := by
      induction walk with
      | refl => exact ha
      | tail _ last ih =>
        by_contra ht
        exact H _ ih _ ht last
    exact ⟨a, b, hp, fun walk => hb (closed b walk)⟩
  · rintro ⟨a, b, hpos, hnone⟩
    let S := Finset.univ.filter (Relation.ReflTransGen neg a)
    have hS (v : Fin d) : v ∈ S ↔ Relation.ReflTransGen neg a v := by simp [S]
    refine ⟨S, ⟨a, (hS a).mpr .refl, b, fun h => hnone ((hS b).mp h), hpos⟩, ?_⟩
    intro u hu v hv e
    exact hv ((hS v).mpr (.tail ((hS u).mp hu) e))
