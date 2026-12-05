import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139899_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0xaa00aa00ffffffff : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.and, [0, 3]⟩,⟨.not, [5]⟩,⟨.or, [6, 7]⟩], 8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139899_aux
open PEqualNP.Outside.L_meta_139899_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139899_aux
lemma generated : HasCircuitSize 6 target 4 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139899_aux
theorem PEqualNP.Outside.L_meta_139899 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977907719438335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4
) := by
  exact PEqualNP.Outside.L_meta_139899_aux.generated
