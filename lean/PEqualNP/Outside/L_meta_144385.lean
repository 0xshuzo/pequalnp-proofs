import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144385_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144385_aux

theorem PEqualNP.Outside.L_meta_144385 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328296278209331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_144385_aux.C0, PEqualNP.Outside.L_meta_144385_aux.fan, by decide, by decide +kernel⟩
