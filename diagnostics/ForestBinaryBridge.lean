import PEqualNP.Defs

namespace Forest8577Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def liftGate (g : Gate) : BinaryGate :=
  ⟨fun a b => g.op.eval [a, b], g.inputs[0]?.getD 0, g.inputs[1]?.getD 0⟩

theorem lift_step (g : Gate) (h : g.inputs.length = 2) (w : List Bool) :
    (liftGate g).op (w.getD (liftGate g).left false) (w.getD (liftGate g).right false) =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rcases g with ⟨op, _ | ⟨i, _ | ⟨j, _ | ⟨k, ks⟩⟩⟩⟩ <;> first | rfl | simp at h <;> omega

theorem lift_wires (gs : List Gate) (h : ∀ g ∈ gs, g.inputs.length = 2) (w : List Bool) :
    (BinaryCircuit.mk (gs.map liftGate) 0).wires w = (Circuit.mk gs 0).wires w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (BinaryCircuit.mk (gs.map liftGate) 0).wires
      (w ++ [(liftGate g).op (w.getD (liftGate g).left false) (w.getD (liftGate g).right false)]) =
      (Circuit.mk gs 0).wires (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    rw [lift_step g (h g List.mem_cons_self)]
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) _

theorem hasBinary (n : Nat) (C : Circuit) (h : ∀ g ∈ C.gates, g.inputs.length = 2) :
    HasBinarySize n (circuitFun n C) C.size := by
  refine ⟨⟨C.gates.map liftGate, C.output⟩, ?_, ?_⟩
  · simp [BinaryCircuit.size, Circuit.size]
  · intro x
    exact congrArg (fun w : List Bool => w.getD C.output false) (lift_wires C.gates h (List.ofFn x))

end Forest8577Bridge
