import Mathlib

-- Circuit definitions reproduced from the public PEqualNP project.
namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

end PEqualNP.CircuitLowerBounds

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

/-- The Boolean function `f` on `n` inputs has a circuit with at most `s` gates: some circuit
of AND, OR and NOT gates of fan-in at most two, with at most `s` gates, outputs `f x` on every
input `x`. Inputs are not counted. As in `PEqualNP.CircuitLowerBounds`, an output wire that
does not exist reads `false`, so the constant `false` has size zero. -/
def HasCircuitSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

end PEqualNP.MetaComplexity

namespace PendantExtension
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def attach {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n)
    (x : Fin (n + 1) → Bool) : Bool :=
  f (fun i => x i.castSucc) || (x v.castSucc && x (Fin.last n))

theorem restrictFalse {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n) (y : Fin n → Bool) :
    attach f v (Fin.snoc y false) = f y := by
  simp [attach]

theorem dependsLast {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n)
    (hs : f (fun i => decide (i = v)) = false) :
    ∃ x : Fin (n + 1) → Bool, attach f v (Function.update x (Fin.last n) (!x (Fin.last n))) ≠
      attach f v x := by
  let y : Fin n → Bool := fun i => decide (i = v)
  have hy : f y = false := hs
  have hv : y v = true := by simp [y]
  refine ⟨Fin.snoc y false, ?_⟩
  simp [attach, hy, hv, Fin.castSucc_ne_last]

abbrev EliminationRule := ∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)),
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s


theorem one_more {n k : ℕ} (elim : EliminationRule) (f : (Fin n → Bool) → Bool) (v : Fin n)
    (hs : f (fun i => decide (i = v)) = false)
    (hnc : ∃ y z : Fin n → Bool, f y ≠ f z)
    (base : ∀ s, HasCircuitSize n f s → k + 1 ≤ s)
    (s : ℕ) (h : HasCircuitSize (n + 1) (attach f v) s) : k + 2 ≤ s := by
  by_contra small
  obtain ⟨C, basis, size, eval⟩ := h
  have hsmall : HasCircuitSize (n + 1) (attach f v) (k + 1) :=
    ⟨C, basis, by omega, eval⟩
  have nod : ∃ y z : Fin n → Bool, attach f v (Fin.snoc y false) ≠ attach f v (Fin.snoc z false) := by
    simpa only [restrictFalse] using hnc
  have hred := elim n (attach f v) false k (dependsLast f v hs) nod hsmall
  have hb : HasCircuitSize n f k := by simpa only [restrictFalse] using hred
  have := base k hb
  omega

end PendantExtension
