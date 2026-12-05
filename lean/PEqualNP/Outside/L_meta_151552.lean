import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151552_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151552_aux

theorem PEqualNP.Outside.L_meta_151552 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073704288175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_151552_aux.C0, PEqualNP.Outside.L_meta_151552_aux.fan, by decide, by decide +kernel⟩
