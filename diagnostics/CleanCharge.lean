import Mathlib
namespace CleanCharge
open LinearMap Module Submodule
variable {K U V X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem injected {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] (f : A →ₗ[K] B)
    (inj : Function.Injective f) : finrank K A ≤ finrank K B := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj] at h
  have le := Submodule.finrank_mono (show LinearMap.range f ≤ (⊤ : Submodule K B) from le_top)
  have eqn : finrank K (LinearMap.range f) = finrank K A := by simpa using h
  rw [eqn] at le
  simpa using le

theorem clean (A E : U →ₗ[K] V) (rows : V →ₗ[K] X) (cols : Y →ₗ[K] U)
    (hr : ∀ x, rows (E x) = 0) (hc : ∀ y, E (cols y) = 0) :
    finrank K (range E) + finrank K (range (rows.comp A)) + finrank K (range (A.comp cols)) ≤
    finrank K (range (A+E)) + finrank K (range A) := by
  let W := range (A+E) ⊔ range A
  have inA (x : U) : A x ∈ W := (show range A ≤ W from le_sup_right) ⟨x,rfl⟩
  have inE (x : U) : E x ∈ W := by
    have u : (A+E) x ∈ W := (show range (A+E) ≤ W from le_sup_left) ⟨x,rfl⟩
    simpa using W.sub_mem u (inA x)
  let g : W →ₗ[K] X := rows.comp W.subtype
  let lift : range E →ₗ[K] ker g :=
    { toFun := fun z => ⟨⟨z.val,by obtain ⟨x,e⟩ := z.property; rw [←e]; exact inE x⟩,by
                            change rows z.val=0; obtain ⟨x,e⟩ := z.property; rw [←e]; exact hr x⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective lift := by
    intro a b eqn; exact Subtype.ext (congrArg (fun t : ker g => (t.val.val : V)) eqn)
  have kerg := injected lift inj
  have image : range (rows.comp A) ≤ range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨A x,inA x⟩,rfl⟩
  have bot : range (A.comp cols) ≤ range (A+E) ⊓ range A := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨cols y,by simp [hc]⟩,⟨cols y,rfl⟩⟩
  have im := Submodule.finrank_mono image
  have co := Submodule.finrank_mono bot
  have dim := g.finrank_range_add_finrank_ker
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (range (A+E)) (range A)
  change finrank K W + _ = _ at sum
  omega
end CleanCharge
