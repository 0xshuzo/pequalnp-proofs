import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152037_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152037_aux

theorem PEqualNP.Outside.L_meta_152037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (269504592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152037_aux.C0, PEqualNP.Outside.L_meta_152037_aux.fan, by decide, by decide +kernel⟩
