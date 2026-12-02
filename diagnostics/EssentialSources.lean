import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_179.EssentialSources
open PEqualNP.ProofComplexity
abbrev R := Fin 5
abbrev H := Fin 2
abbrev Board := R × H → Bool
abbrev Label := Fin 25

def pairs : List (R × R) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def edge (q : Label) : R × R := pairs.getD ((q.val-5)/2) (0,1)
def side (q : Label) : H := Fin.ofNat 2 (q.val-5)
def row (q : Label) : R := Fin.ofNat 5 q.val
def owners (a b : R) : Board := fun z => decide (if z.2=0 then a=z.1 else b=z.1)
def leftSat (q : Label) (L B : Board) : Bool :=
  if q.val < 5 then L (row q,0) || L (row q,1) || B (row q,0) || B (row q,1)
  else !(L ((edge q).1,side q) && L ((edge q).2,side q))

def required (a b : R) (q : Label) : Bool :=
  if q.val < 5 then decide (a ≠ row q ∧ b ≠ row q)
  else decide (a ≠ (edge q).1 ∧ a ≠ (edge q).2 ∧ b ≠ (edge q).1 ∧ b ≠ (edge q).2)

def fixedLeft (a b : R) (q : Label) : Board := fun z =>
  if q.val < 5 then
    decide (z.1 ≠ a ∧ z.1 ≠ b ∧ z.1 ≠ row q ∧
      ((List.finRange 5).filter (fun r => decide (r < z.1 ∧ r ≠ a ∧ r ≠ b ∧ r ≠ row q))).length = z.2.val)
  else decide (z.1 ≠ a ∧ z.1 ≠ b ∧
    ((z.1 = (edge q).1 ∨ z.1 = (edge q).2) ↔ z.2 = side q))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem private_witness : ∀ a b : R, a ≠ b → ∀ q : Label, required a b q = true →
    ∀ j : Label, leftSat j (fixedLeft a b q) (owners a b) = decide (j ≠ q) := by
  decide +kernel

theorem compulsory (C : LinClause (R × H)) (sources : Finset Label)
    (sound : ∀ L B : Board, (∀ j ∈ sources, leftSat j L B = true) → LinClauseSat B C)
    (a b : R) (distinct : a ≠ b) (bad : ¬LinClauseSat (owners a b) C) :
    ∀ q : Label, required a b q = true → q ∈ sources := by
  intro q hq
  by_contra absent
  apply bad (sound (fixedLeft a b q) (owners a b) ?_)
  intro j hj
  have different : j ≠ q := by
    rintro rfl
    exact absent hj
  simpa [different] using private_witness a b distinct q hq j

def coverage (a b c d : R) (mask : Fin 16) : List (R × R) :=
  ((([(a,c),(a,d),(b,c),(b,d)] : List (R × R)).zipIdx.filter
    (fun p => decide (p.1.1 ≠ p.1.2) && mask.val.testBit p.2)).map Prod.fst).eraseDups

def price (covered : List (R × R)) : Nat :=
  ((List.finRange 25).filter (fun j => covered.any (fun p => required p.1 p.2 j))).length

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem charge : ∀ a b c d : R, ∀ mask : Fin 16,
    let pairs := coverage a b c d mask
    9 * pairs.length ≤ 2 * price pairs := by decide +kernel

theorem sharing (sourceSum sites outputs decoder raw shared : Nat)
    (coverage_twice : 180 ≤ 2 * sourceSum)
    (producer : sourceSum ≤ sites + outputs + shared)
    (suffix : outputs + 19 ≤ decoder) (inputs : 45 ≤ raw)
    (bound : raw + sites + decoder ≤ 123) : 31 ≤ shared := by omega

end PEqualNP.Outside.L_pcx_179.EssentialSources
