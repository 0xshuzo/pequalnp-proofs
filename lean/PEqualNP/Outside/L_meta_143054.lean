import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143054_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143054_aux

theorem PEqualNP.Outside.L_meta_143054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15597806 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143054_aux.C0, PEqualNP.Outside.L_meta_143054_aux.fan, by decide, by decide +kernel⟩
