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

namespace SixLeaf

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def cycle (x : Fin 6 → Bool) : Bool :=
  decide (∃ i j : Fin 6, (i.val + 1) % 6 = j.val ∧ x i = true ∧ x j = true)

def pendant (x : Fin 7 → Bool) : Bool :=
  cycle (fun i => x i.castSucc) || (x 0 && x 6)

def nine : Circuit :=
  ⟨[⟨.or, [1,5]⟩, ⟨.or, [7,6]⟩, ⟨.and, [0,8]⟩,
    ⟨.or, [1,3]⟩, ⟨.and, [2,10]⟩, ⟨.or, [3,5]⟩, ⟨.and, [4,12]⟩,
    ⟨.or, [9,11]⟩, ⟨.or, [14,13]⟩], 15⟩

theorem upper : HasCircuitSize 7 pendant 9 := by
  refine ⟨nine, ?_, by decide, ?_⟩
  · simp [FanInTwo, nine]
  · decide +kernel

theorem without_leaf : ∀ x : Fin 6 → Bool, pendant (Fin.snoc x false) = cycle x := by
  decide +kernel

theorem essential : ∃ x : Fin 7 → Bool,
    pendant (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ pendant x := by
  exact ⟨fun i => decide (i = 0), by decide +kernel⟩

theorem nonconstant : ∃ y z : Fin 6 → Bool,
    pendant (Fin.snoc y false) ≠ pendant (Fin.snoc z false) := by
  exact ⟨fun _ => false, fun _ => true, by simp only [without_leaf]; decide +kernel⟩

abbrev EliminationRule := ∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)),
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s

theorem exact_size
    (elim : EliminationRule)
    (cycle_lower : ∀ s, HasCircuitSize 6 cycle s → 8 ≤ s)
    (s : ℕ) : HasCircuitSize 7 pendant s ↔ 9 ≤ s := by
  constructor
  · intro h
    by_contra small
    obtain ⟨C, basis, size, eval⟩ := h
    have h8 : HasCircuitSize 7 pendant (7 + 1) := ⟨C, basis, by omega, eval⟩
    have h7 := elim 6 pendant false 7 essential nonconstant h8
    have hc : HasCircuitSize 6 cycle 7 := by
      simpa only [without_leaf] using h7
    have := cycle_lower 7 hc
    omega
  · intro hs
    obtain ⟨C, basis, size, eval⟩ := upper
    exact ⟨C, basis, size.trans hs, eval⟩


def pendantGraph := SimpleGraph.fromRel fun i j : Fin 7 =>
  (i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨ (i.val = 0 ∧ j.val = 6)

def edgeFunction (x : Fin 7 → Bool) : Bool :=
  decide (∃ i j : Fin 7, pendantGraph.Adj i j ∧ x i = true ∧ x j = true)

theorem literal_graph : ∀ x : Fin 7 → Bool, edgeFunction x = pendant x := by
  decide +kernel

theorem cover_size : ((Finset.univ : Finset (Finset (Fin 7))).filter
    (fun T => T.card = 3 ∧ ∀ i j : Fin 7, pendantGraph.Adj i j → i ∈ T ∨ j ∈ T)) =
    {{0, 2, 4}} := by
  decide +kernel

theorem from_project_statements
    (elim : EliminationRule)
    (cycle_exact : ∀ n s : ℕ, 5 ≤ n →
      (HasCircuitSize n (fun x : Fin n → Bool => decide (∃ i j : Fin n,
         (i.val + 1) % n = j.val ∧ x i = true ∧ x j = true)) s ↔ n + (n + 1) / 2 ≤ s + 1))
    (s : ℕ) : HasCircuitSize 7 edgeFunction s ↔ 9 ≤ s := by
  have eqf : edgeFunction = pendant := funext literal_graph
  rw [eqf]
  apply exact_size elim
  intro t h
  have hc := (cycle_exact 6 t (by decide)).mp h
  omega

end SixLeaf
