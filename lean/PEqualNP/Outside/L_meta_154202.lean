import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154202_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154202_aux

theorem PEqualNP.Outside.L_meta_154202 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437736874452713471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154202_aux.C0, PEqualNP.Outside.L_meta_154202_aux.fan, by decide, by decide +kernel⟩
