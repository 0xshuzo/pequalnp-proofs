import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151551_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151551_aux

theorem PEqualNP.Outside.L_meta_151551 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374929476019617536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151551_aux.C0, PEqualNP.Outside.L_meta_151551_aux.fan, by decide, by decide +kernel⟩
