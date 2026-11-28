import PEqualNP.Defs
namespace PEqualNP.Outside.HelperLedger9829
open Finset
abbrev I := Fin 11
def total (z : I → Nat) := ∑ i, z i
def earn (a b c : Nat) := max (max (a+c-1) (b+c-1)) (a+b+c-2)
def hits (a b : I → Nat) (i : I) : Nat := if 0 < a i ∧ 0 < b i then 1 else 0

theorem chargeOne (z : I → Nat) : total (fun i => z i - 1) ≤ total z - 1 := by
  have aux (T : Finset I) : (∑ i ∈ T, (z i-1)) ≤ (∑ i ∈ T, z i)-1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [sum_insert hj]
      omega
  exact aux univ

theorem monotoneTotal {a b : I → Nat} (h : ∀ i, a i ≤ b i) : total a ≤ total b :=
  Finset.sum_le_sum (fun i _ => h i)
theorem addTotal (a b : I → Nat) : total (fun i => a i+b i) = total a + total b :=
  Finset.sum_add_distrib

private theorem zeroC {a b c : Nat} (hc : c=0) :
    earn a b c ≤ (a-1)+(b-1) := by
  subst c
  unfold earn
  apply max_le
  · apply max_le <;> omega
  · omega
private theorem basic (a b c : Nat) : earn a b c ≤ a+b+c-1 := by
  unfold earn
  apply max_le
  · apply max_le <;> omega
  · omega

theorem noSharedColumn (a b c : I → Nat) (ha : ∀ i, c i = 0) :
    total (fun i => earn (a i) (b i) (c i)) ≤
    total (fun i => a i-1) + total (fun i => b i-1) := by
  rw [← addTotal]
  exact monotoneTotal fun i => zeroC (ha i)

theorem allMass (a b c : I → Nat) :
    total (fun i => earn (a i) (b i) (c i)) ≤ total a + total b + total c - 1 := by
  have x := (monotoneTotal (fun i => basic (a i) (b i) (c i))).trans
    (chargeOne (fun i => a i+b i+c i))
  simpa only [addTotal] using x

theorem pureOne (w a b c : I → Nat) (upper : ∀ i, w i ≤ a i + b i + c i - 1)
    (unitA : ∀ i, a i ≤ 1) : total w ≤ total b + total c := by
  rw [← addTotal]
  apply monotoneTotal
  intro i
  have := upper i
  have := unitA i
  omega

theorem pureTwo (w a b c : I → Nat) (upper : ∀ i, w i ≤ a i + b i + c i - 1)
    (ua : ∀ i, a i ≤ 1) (ub : ∀ i, b i ≤ 1) (pair : total (hits a b) ≤ 1) :
    total w ≤ total c + 1 := by
  have hl : total w ≤ total (fun i => c i + hits a b i) := by
    apply monotoneTotal
    intro i
    have := upper i
    have aa := ua i
    have bb := ub i
    unfold hits
    split <;> omega
  rw [addTotal] at hl
  omega

theorem pureThree (a b c : I → Nat) (ua : ∀ i, a i ≤ 1)
    (ub : ∀ i, b i ≤ 1) (uc : ∀ i, c i ≤ 1)
    (ac : total (hits a c) ≤ 1) (bc : total (hits b c) ≤ 1) :
    total (fun i => earn (a i) (b i) (c i)) ≤ 2 := by
  have he : total (fun i => earn (a i) (b i) (c i)) ≤
      total (fun i => hits a c i + hits b c i) := by
    apply monotoneTotal
    intro i
    have ha := ua i
    have hb := ub i
    have hc := uc i
    simp only [earn,max_le_iff,hits]
    split <;> split <;> omega
  rw [addTotal] at he
  omega

private theorem debit (a : I → Nat) (A : Nat) (mass : A ≠ 1 → total a ≤ A)
    (unitA : A = 1 → ∀ i, a i ≤ 1) : total (fun i => a i-1) ≤ A-1 := by
  by_cases h : A=1
  · have e : (fun i => a i-1) = (fun _ : I => 0) := by
      funext i
      have := unitA h i
      omega
    rw [e]
    simp [total]
  · have := chargeOne a
    have := mass h
    omega

/-- Complete accounting for two independently available common helper bits.
A,B,C are the cardinalities of the three nonzero singleton-response classes.
The cost inequalities express the two individual support floors, combined
support floor, and connected combined floor when one raw point affects both. -/
theorem mixed (a b c : I → Nat) (A B C cost : Nat)
    (ma : A ≠ 1 → total a ≤ A) (mb : B ≠ 1 → total b ≤ B) (mc : C ≠ 1 → total c ≤ C)
    (ua : A = 1 → ∀ i, a i ≤ 1) (ub : B = 1 → ∀ i, b i ≤ 1) (uc : C = 1 → ∀ i, c i ≤ 1)
    (ab : A=1 → B=1 → total (hits a b) ≤ 1)
    (ac : A=1 → C=1 → total (hits a c) ≤ 1)
    (bc : B=1 → C=1 → total (hits b c) ≤ 1)
    (zero : C=0 → ∀ i, c i = 0)
    (left : A+C ≤ cost+1) (right : B+C ≤ cost+1)
    (unionCost : A+B+C ≤ cost+2) (joined : 0<C → A+B+C ≤ cost+1) :
    total (fun i => earn (a i) (b i) (c i)) ≤ cost := by
  let w : I → Nat := fun i => earn (a i) (b i) (c i)
  have up : ∀ i, w i ≤ a i+b i+c i-1 := fun i => basic _ _ _
  change total w ≤ cost
  by_cases cz : C=0
  · have he := noSharedColumn a b c (zero cz)
    have ax := debit a A ma ua
    have bx := debit b B mb ub
    change total w ≤ _ at he
    omega
  have j := joined (by omega)
  by_cases aa : A=1 <;> by_cases bb : B=1 <;> by_cases cc : C=1
  · have he := pureThree a b c (ua aa) (ub bb) (uc cc) (ac aa cc) (bc bb cc)
    change total w ≤ _ at he
    omega
  · have he := pureTwo w a b c up (ua aa) (ub bb) (ab aa bb)
    have := mc cc
    omega
  · have he := pureTwo w a c b (by intro i; have := up i; omega) (ua aa) (uc cc) (ac aa cc)
    have := mb bb
    omega
  · have he := pureOne w a b c up (ua aa)
    have h1 := mb bb
    have h2 := mc cc
    omega
  · have he := pureTwo w b c a (by intro i; have := up i; omega) (ub bb) (uc cc) (bc bb cc)
    have := ma aa
    omega
  · have he := pureOne w b a c (by intro i; have := up i; omega) (ub bb)
    have h1 := ma aa
    have h2 := mc cc
    omega
  · have he := pureOne w c a b (by intro i; have := up i; omega) (uc cc)
    have h1 := ma aa
    have h2 := mb bb
    omega
  · have he := allMass a b c
    change total w ≤ _ at he
    have h1 := ma aa
    have h2 := mb bb
    have h3 := mc cc
    omega
end PEqualNP.Outside.HelperLedger9829
