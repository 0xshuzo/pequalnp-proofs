import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_230_aux.GraphTwo
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev Form (E : Type*) [AddCommGroup E] [Module ℂ E] := E →ₗ[ℂ] E →ₗ[ℂ] ℂ

theorem onBasis {f : V →ₗ[ℂ] ℂ} (b : Module.Basis (Fin 3) ℂ V)
    (h : ∀ i, f (b i) = 0) (v : V) : f v = 0 := by
  calc
    f v = f (∑ i, b.repr v i • b i) := congrArg f (b.sum_repr v).symm
    _ = 0 := by simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

theorem vanish (d c : Module.Basis (Fin 3) ℂ V) (T : V →ₗ[ℂ] V)
    (t0 : T (d 0) = c 0) (t1 : T (d 1) = c 1) (t2 : T (d 2) = 0)
    (A : Form V) (sym : ∀ x y, A x y = A y x)
    (alt : ∀ x, A x (T x) = 0)
    (p : A (d 0) (T (d 1)) = 0) (q : A (c 2) (c 2) = 0) :
    A = 0 := by
  have polar (x y : V) : A x (T y) + A y (T x) = 0 := by
    have H := alt (x+y)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at H
    linear_combination H
  have h00 := alt (d 0)
  have h11 := alt (d 1)
  have h10 := polar (d 1) (d 0)
  have h20 := polar (d 2) (d 0)
  have h21 := polar (d 2) (d 1)
  rw [t1] at p
  simp only [t0,t1,t2,map_zero,p,add_zero] at h00 h11 h10 h20 h21
  have z0 (v : V) : A v (c 0) = 0 := by
    rw [sym v (c 0)]
    apply onBasis d
    intro i
    fin_cases i <;> rw [sym] <;> assumption
  have z1 (v : V) : A v (c 1) = 0 := by
    rw [sym v (c 1)]
    apply onBasis d
    intro i
    fin_cases i <;> rw [sym] <;> assumption
  have z2 (v : V) : A v (c 2) = 0 := by
    rw [sym v (c 2)]
    apply onBasis c
    intro i
    fin_cases i
    · exact z0 _
    · exact z1 _
    · exact q
  ext u v
  apply onBasis c
  intro i
  fin_cases i
  · exact z0 _
  · exact z1 _
  · exact z2 _

theorem twoParameterBound (d c : Module.Basis (Fin 3) ℂ V) (T : V →ₗ[ℂ] V)
    (t0 : T (d 0) = c 0) (t1 : T (d 1) = c 1) (t2 : T (d 2) = 0)
    (S : Submodule ℂ (Form V))
    (sym : ∀ A ∈ S, ∀ x y, A x y = A y x)
    (alt : ∀ A ∈ S, ∀ x, A x (T x) = 0) :
    Module.finrank ℂ S ≤ 2 := by
  let pick : S →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun A => ![A.1 (d 0) (T (d 1)), A.1 (c 2) (c 2)]
      map_add' := by intro A B; funext i; fin_cases i <;> simp
      map_smul' := by intro s A; funext i; fin_cases i <;> simp }
  have inj : Function.Injective pick := by
    intro U W heq
    apply sub_eq_zero.mp
    let A : S := U-W
    have h : pick A = 0 := by
      change pick (U-W) = 0
      exact (pick.map_sub U W).trans (sub_eq_zero.mpr heq)
    have p : A.1 (d 0) (T (d 1)) = 0 := congrFun h 0
    have q : A.1 (c 2) (c 2) = 0 := congrFun h 1
    change A = 0
    apply Subtype.ext
    exact vanish d c T t0 t1 t2 A.1 (sym _ A.2) (alt _ A.2) p q
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end
end PEqualNP.Outside.L_gct_230_aux.GraphTwo
