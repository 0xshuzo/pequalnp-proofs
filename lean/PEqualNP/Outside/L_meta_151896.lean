import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151896_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151896_aux

theorem PEqualNP.Outside.L_meta_151896 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446644731115972005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_151896_aux.C0, PEqualNP.Outside.L_meta_151896_aux.fan, by decide, by decide +kernel⟩
