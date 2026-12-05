import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153298_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153298_aux

theorem PEqualNP.Outside.L_meta_153298 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71213151941361612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153298_aux.C0, PEqualNP.Outside.L_meta_153298_aux.fan, by decide, by decide +kernel⟩
