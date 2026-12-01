import Mathlib
namespace HeavyKernel
open Finset LinearMap Module
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem positiveBlock (d v : I → ℚ) (pos : ∀ i, 0 < d i) (O : Finset I)
    (support : ∀ i ∈ O, v i=0)
    (eqn : ∀ i ∉ O, d i * v i + (∑ j, v j) = 0) : v=0 := by
  let S : ℚ := ∑ j,v j
  have localEq (i : I) : d i*(v i)^2 + (v i)*S = 0 := by
    by_cases hi : i ∈ O
    · simp [support i hi]
    · have h : d i * v i + S = 0 := eqn i hi
      linear_combination (v i)*h
  have total : (∑ i, d i*(v i)^2) + S^2 = 0 := by
    calc
      _ = (∑ i, d i*(v i)^2) + (∑ i, v i*S) := by
        rw [← Finset.sum_mul, pow_two]
      _ = ∑ i, (d i*(v i)^2 + v i*S) := (Finset.sum_add_distrib).symm
      _ = 0 := by simp [localEq]
  funext i
  have nonneg (j : I) : 0 ≤ d j*(v j)^2 := mul_nonneg (pos j).le (sq_nonneg _)
  have bd : d i*(v i)^2 ≤ ∑ j,d j*(v j)^2 :=
    Finset.single_le_sum (f:=fun j => d j*(v j)^2) (fun j _ => nonneg j) (mem_univ i)
  have z : d i*(v i)^2=0 := by linarith [sq_nonneg S,nonneg i]
  have z2 := (mul_eq_zero.mp z).resolve_left (ne_of_gt (pos i))
  change v i=0
  nlinarith only [z2]

theorem coverBound {K : Type*} [AddCommGroup K] [Module ℚ K] [FiniteDimensional ℚ K]
    (encode : K →ₗ[ℚ] (I → ℚ)) (inj : Function.Injective encode)
    (d : I → ℚ) (pos : ∀ i, 0<d i) (O : Finset I)
    (equations : ∀ x : K, (∀ i ∈ O, encode x i=0) →
      ∀ i ∉ O, d i * encode x i + (∑ j,encode x j)=0) :
    finrank ℚ K ≤ O.card := by
  let g : K →ₗ[ℚ] (O → ℚ) :=
    { toFun := fun x j => encode x j.val
      map_add' := by intro x y; funext j; simp
      map_smul' := by intro t x; funext j; simp }
  have ker0 : ker g = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have gh : g x=0 := hx
    have hv (i : I) (hi : i∈O) : encode x i=0 := congrFun gh ⟨i,hi⟩
    have z := positiveBlock d (encode x) pos O hv (equations x hv)
    have xz : x=0 := inj (z.trans (map_zero encode).symm)
    simpa [xz]
  have dim := g.finrank_range_add_finrank_ker
  rw [ker0] at dim
  have eq : finrank ℚ (range g) = finrank ℚ K := by simpa using dim
  rw [←eq]
  have bd := LinearMap.finrank_range_le g
  simpa [Module.finrank_pi] using bd
end HeavyKernel
