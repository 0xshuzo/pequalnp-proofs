import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168199_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168199_aux

theorem PEqualNP.Outside.L_meta_168199 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371757306138368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168199_aux.C0, PEqualNP.Outside.L_meta_168199_aux.fan, by decide, by decide +kernel⟩
