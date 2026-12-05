import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149833_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149833_aux

theorem PEqualNP.Outside.L_meta_149833 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54044020175536332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_149833_aux.C0, PEqualNP.Outside.L_meta_149833_aux.fan, by decide, by decide +kernel⟩
