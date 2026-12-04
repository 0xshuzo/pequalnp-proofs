import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.PencilCut

def bit (x : Fin 64) (j : Nat) : Bool := x.val.testBit j

def localHit (x : Fin 64) : Bool :=
  (bit x 0 && (bit x 1 || bit x 2)) || (bit x 3 && (bit x 4 || bit x 5))

def value (x : Fin 64) (p l : Bool) : Bool :=
  (p && (bit x 1 || bit x 4)) ||
  (bit x 0 && (l || bit x 1 || bit x 2)) ||
  (bit x 3 && (l || bit x 4 || bit x 5))

def ports (x : Fin 64) : Bool × Bool × Bool :=
  (localHit x, bit x 0 || bit x 3, bit x 1 || bit x 4)

def readout (s : Bool × Bool × Bool) (p l : Bool) : Bool :=
  s.1 || (l && s.2.1) || (p && s.2.2)

theorem sufficient : ∀ x p l, readout (ports x) p l = value x p l := by decide

def representatives : Fin 5 → Fin 64 := ![0,1,2,17,3]

theorem separated : ∀ i j : Fin 5,
    (∀ p l : Bool, value (representatives i) p l = value (representatives j) p l) → i = j := by
  decide

/-- The five residual functions are exactly 0, l, p, p OR l, and 1. -/
theorem exhaustive : ∀ x : Fin 64, ∃ i : Fin 5, ∀ p l : Bool,
    value x p l = value (representatives i) p l := by decide

/-- Any data sent across the two-petal cut must distinguish these five inputs.
    The encoder and the decoder are arbitrary. -/
theorem states {σ : Type} [Fintype σ] (encode : Fin 64 → σ)
    (decode : σ → Bool → Bool → Bool)
    (correct : ∀ x p l, decode (encode x) p l = value x p l) :
    5 ≤ Fintype.card σ := by
  have inj : Function.Injective (fun i : Fin 5 => encode (representatives i)) := by
    intro i j eqv
    apply separated i j
    intro p l
    rw [← correct (representatives i) p l, ← correct (representatives j) p l]
    exact congrArg (fun s => decode s p l) eqv
  simpa using Fintype.card_le_of_injective _ inj

end PEqualNP.Outside.L_meta_9838.PencilCut
