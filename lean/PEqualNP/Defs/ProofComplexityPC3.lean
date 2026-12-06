import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Definitions of the proof complexity program: polynomial calculus over the three-element field

* `PC3Derivable F B p`: the polynomial `p` has a polynomial calculus derivation from the set
  `F` of polynomials over `ZMod 3` in which every line has unreduced total degree at most `B`.
* `PC3Refutable F B`: the constant `1` is derivable from `F` in degree `B`.
* `color3System G`: the one-variable-per-vertex three-colouring polynomial system of a simple
  graph `G` over `ZMod 3`, with field axioms `X v ^ 3 - X v` and edge axioms
  `(X u - X v) ^ 2 - 1`.
* `genMycielski k r`: the generalized Mycielskian `GM(k, r) = M_{r-1}(C_k)` of the `k`-cycle
  with `r` levels counting the base cycle (i.e. `r - 1` shadow levels) and an apex, on
  `r * k + 1` vertices.

A polynomial `p` stands for the equation `p = 0`.
-/

namespace PEqualNP.ProofComplexity

open MvPolynomial

/-- Polynomial calculus over the field with three elements, with a bound `B` on the total
degree of every unreduced line. The lines are polynomials over `ZMod 3` in the variables `σ`,
and a line `p` stands for the equation `p = 0`. The rules:

* `ax`: a polynomial of `F` of total degree at most `B`;
* `zero`: the zero polynomial;
* `add`: the sum of two derived lines;
* `smul`: a scalar multiple of a derived line over `ZMod 3`;
* `mulX`: the product `X j * p` of a variable and a derived line, when the unreduced product
  `X j * p` has `totalDegree ≤ B` (strict degree rule, before any reduction modulo
  `X v ^ 3 - X v`).

Over `ZMod 3`, `smul` is redundant with `zero` and `add` (since `2 • p = p + p`), and is
included so that the derivable lines visibly form a `ZMod 3`-linear subspace. -/
inductive PC3Derivable {σ : Type} (F : Set (MvPolynomial σ (ZMod 3))) (B : ℕ) :
    MvPolynomial σ (ZMod 3) → Prop
  | ax {p : MvPolynomial σ (ZMod 3)} (hp : p ∈ F) (hdeg : p.totalDegree ≤ B) :
      PC3Derivable F B p
  | zero : PC3Derivable F B 0
  | add {p q : MvPolynomial σ (ZMod 3)} (hp : PC3Derivable F B p) (hq : PC3Derivable F B q) :
      PC3Derivable F B (p + q)
  | smul (c : ZMod 3) {p : MvPolynomial σ (ZMod 3)} (hp : PC3Derivable F B p) :
      PC3Derivable F B (c • p)
  | mulX (j : σ) {p : MvPolynomial σ (ZMod 3)} (hp : PC3Derivable F B p)
      (hdeg : (X j * p).totalDegree ≤ B) : PC3Derivable F B (X j * p)

/-- A polynomial calculus refutation of `F` over `ZMod 3` in degree `B`: a derivation of the
constant `1`, that is, of the contradictory equation `1 = 0`. -/
def PC3Refutable {σ : Type} (F : Set (MvPolynomial σ (ZMod 3))) (B : ℕ) : Prop :=
  PC3Derivable F B 1

/-- The one-variable-per-vertex three-colouring polynomial system of a simple graph `G` over
`ZMod 3`. Each vertex `v` has a single variable `X v` taking values in `ZMod 3`. The system has:

* the field axiom `X v ^ 3 - X v` for every vertex `v`;
* the edge axiom `(X u - X v) ^ 2 - 1` for every edge `G.Adj u v`.

Over `ZMod 3`, `(X u - X v) ^ 2 - 1 = X u ^ 2 + X u * X v + X v ^ 2 - 1`, and for
`a b : ZMod 3`, `(a - b) ^ 2 - 1 = 0` holds if and only if `a ≠ b`. Thus the common zeros
of `color3System G` in `V → ZMod 3` are exactly the proper three-colourings of `G`.

Note: this is the one-variable-per-vertex `ZMod 3` encoding, not the Boolean one-hot
per-vertex-colour encoding (`3` Boolean variables per vertex), so literature degree bounds
for the Boolean encoding do not transfer automatically. -/
def color3System {V : Type} (G : SimpleGraph V) : Set (MvPolynomial V (ZMod 3)) :=
  {p | (∃ v : V, p = X v ^ 3 - X v) ∨
    ∃ u v : V, G.Adj u v ∧ p = (X u - X v) ^ 2 - 1}

/-- Adjacency on a `k`-cycle (for `k ≥ 3` and residues `< k`): `i` and `j` differ by `1`
modulo `k`. -/
def cycleAdj (k i j : ℕ) : Prop :=
  (i + 1) % k = j ∨ (j + 1) % k = i

/-- Adjacency relation of the generalized Mycielskian `GM(k, r) = M_{r-1}(C_k)` on `r * k + 1`
vertices (`r` levels counting the base cycle, i.e. `r - 1` shadow levels, plus an apex):
* vertices `0 .. k - 1` form level `0`, a `k`-cycle;
* for `0 ≤ l < r - 1`, vertex `(l + 1) * k + i` on level `l + 1` is joined to the two
  cycle-neighbours of `i` on level `l`;
* vertex `r * k` is the apex, joined to every vertex on the top level `r - 1`. -/
def genMycielskiAdj (k r : ℕ) (u v : Fin (r * k + 1)) : Prop :=
  u ≠ v ∧
  ((u.val < k ∧ v.val < k ∧ cycleAdj k u.val v.val) ∨
   (u.val < r * k ∧ v.val < r * k ∧
     (u.val / k + 1 = v.val / k ∨ v.val / k + 1 = u.val / k) ∧
     cycleAdj k (u.val % k) (v.val % k)) ∨
   (u.val = r * k ∧ v.val < r * k ∧ v.val / k + 1 = r) ∨
   (v.val = r * k ∧ u.val < r * k ∧ u.val / k + 1 = r))

/-- The generalized Mycielskian `GM(k, r) = M_{r-1}(C_k)` of the `k`-cycle with `r` levels
counting the base cycle (`r - 1` shadow levels) and an apex. `genMycielski 5 2 = M_1(C_5)` is
the 11-vertex Grötzsch graph (20 edges); `genMycielski 7 3 = M_2(C_7)` is the 22-vertex graph
`GM(7, 3)` (42 edges). -/
def genMycielski (k r : ℕ) : SimpleGraph (Fin (r * k + 1)) where
  Adj := genMycielskiAdj k r
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | h3 | h4
    · exact Or.inl ⟨h2, h1, Or.symm h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, Or.symm h3, Or.symm h4⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k r : ℕ) : DecidableRel (genMycielski k r).Adj := fun u v => by
  dsimp [genMycielski, genMycielskiAdj, cycleAdj]
  infer_instance

end PEqualNP.ProofComplexity
