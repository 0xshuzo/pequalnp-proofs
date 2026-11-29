import Mathlib
namespace HeavyColumns
open LinearMap Module Finset
open scoped BigOperators
abbrev Space (n : Nat) := Fin n → ℚ
def energy {n : Nat} (x : Space n) : ℚ := ∑ i, x i ^ 2
theorem zero {n : Nat} {v : Space n} (h : energy v ≤ 0) : v=0 := by
  funext i
  have one : v i ^ 2 ≤ energy v := Finset.single_le_sum (f := fun j => v j^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change v i=0; nlinarith
theorem restrictLow {n m : Nat} (N E : Space n →ₗ[ℚ] Space m)
    (isom : ∀ x, 5*energy x ≤ energy (N x))
    (small : ∀ x, energy (E x) ≤ 4*energy x) : n ≤ finrank ℚ (range (N+E)) := by
  have ker0 : ker (N+E)=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have e : N x + E x=0 := hx
    have he : N x= -(E x) := eq_neg_of_add_eq_zero_left e
    have ev : energy (N x)=energy (E x) := by rw [he]; simp [energy]
    exact zero (by linarith [isom x,small x])
  have dim := (N+E).finrank_range_add_finrank_ker
  rw [ker0] at dim
  simpa [Module.finrank_pi] using dim.ge

theorem restrictHigh {n m : Nat} (N E : Space n →ₗ[ℚ] Space m) (mean : Space n →ₗ[ℚ] ℚ)
    (isom : ∀ x, mean x=0 → energy (N x)=5*energy x)
    (large : ∀ x, 6*energy x ≤ energy (E x)) : n ≤ finrank ℚ (range (N+E))+1 := by
  let T := ker (N+E)
  let f : T →ₗ[ℚ] ℚ := mean.comp T.subtype
  have ker0 : ker f=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have e : N x.val + E x.val=0 := x.property
    have he : N x.val= -(E x.val) := eq_neg_of_add_eq_zero_left e
    have ev : energy (N x.val)=energy (E x.val) := by rw [he]; simp [energy]
    have z : x.val=0 := zero (by linarith [isom x.val (show mean x.val=0 from hx),large x.val])
    exact Subtype.ext z
  have dim := f.finrank_range_add_finrank_ker
  rw [ker0] at dim
  have fdim : finrank ℚ T ≤ 1 := by
    have le := Submodule.finrank_mono (show range f ≤ (⊤ : Submodule ℚ ℚ) from le_top)
    have le1 : finrank ℚ (range f) ≤ 1 := by simpa using le
    have eqn : finrank ℚ (range f) = finrank ℚ T := by simpa using dim
    rwa [←eqn]
  have original := (N+E).finrank_range_add_finrank_ker
  have fp : finrank ℚ (Space n)=n := by rw [Module.finrank_pi,Fintype.card_fin]
  change finrank ℚ (range (N+E)) + finrank ℚ T = _ at original
  omega
end HeavyColumns
