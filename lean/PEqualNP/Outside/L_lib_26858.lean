import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26858

abbrev Supported (N : List (List ℕ)) (color : ℕ → Fin 3) (v : ℕ) : Prop :=
  color v = 0 ∨ color v ∈ (N.getD v []).map color

end PEqualNP.Outside.L_lib_26858

open PEqualNP.Outside.L_lib_26858 in
theorem PEqualNP.Outside.L_lib_26858 : (let N : List (List ℕ) := [[1, 3], [0, 3, 4, 5], [0, 1, 7], [1, 4], [0, 1, 2, 6], [0, 3, 4], [0, 1, 2], [0, 1, 5]]
¬ (∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp0, hq0, step, apart⟩
  have obstruction : ∀ a b d e g h : Fin 3,
      ¬ ∀ v : Fin 8, Supported N (fun w => [a, b, 1, d, e, 2, g, h].getD w 0) v := by
    dsimp only [N]
    decide +kernel
  classical
  let color (v : ℕ) : Fin 3 :=
    if ∃ i, p i = v then 1 else if ∃ j, q j = v then 2 else 0
  have red (i : ℕ) : color (p i) = 1 := ite_eq_left ⟨i, rfl⟩
  have blue (j : ℕ) : color (q j) = 2 := by
    have hn : ¬ ∃ i, p i = q j := fun ⟨i, hi⟩ => apart i j hi
    simp only [color, ite_eq_right hn, ite_eq_left (show ∃ k, q k = q j from ⟨j, rfl⟩)]
  have supported (v : ℕ) : Supported N color v := by
    by_cases hp : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := hp
      exact Or.inr (List.mem_map.mpr ⟨_, (step i).1, (red (i + 1)).trans (red i).symm⟩)
    · by_cases hq : ∃ j, q j = v
      · obtain ⟨j, rfl⟩ := hq
        exact Or.inr (List.mem_map.mpr ⟨_, (step j).2, (blue (j + 1)).trans (blue j).symm⟩)
      · exact Or.inl (by simp [color, hp, hq])
  have c2 : color 2 = 1 := by simpa only [hp0] using red 0
  have c5 : color 5 = 2 := by simpa only [hq0] using blue 0
  apply obstruction (color 0) (color 1) (color 3) (color 4) (color 6) (color 7)
  intro v
  have hv := supported v
  fin_cases v <;>
    simpa only [Supported, N, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
      List.map_nil, c2, c5] using hv
