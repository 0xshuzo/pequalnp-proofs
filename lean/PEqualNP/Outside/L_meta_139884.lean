import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139884_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0xccf3ccf3ccf3ccf3 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.or, [2, 3]⟩,⟨.and, [1, 6]⟩,⟨.or, [1, 3]⟩,⟨.not, [8]⟩,⟨.or, [7, 9]⟩], 10⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139884_aux
open PEqualNP.Outside.L_meta_139884_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139884_aux
lemma generated : HasCircuitSize 6 target 6 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139884_aux
theorem PEqualNP.Outside.L_meta_139884 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14768372950565637363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6
) := by
  exact PEqualNP.Outside.L_meta_139884_aux.generated
