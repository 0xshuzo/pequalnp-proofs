import PEqualNP.Defs

namespace CylinderGate

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Free columns are eliminated by taking a quotient before the switched
    rows are submitted to the span gate. -/
theorem freeColumns (F : Submodule (ZMod 2) V) (active : Set V) (target : V) :
    F.mkQ target ∈ Submodule.span (ZMod 2) (F.mkQ '' active) ↔
    ∃ c ∈ F, target-c ∈ Submodule.span (ZMod 2) active := by
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨v,hv,e⟩
    have hk : target-v ∈ LinearMap.ker F.mkQ := by
      change F.mkQ (target-v)=0
      rw [map_sub,e,sub_self]
    rw [Submodule.ker_mkQ] at hk
    refine ⟨target-v,hk,?_⟩
    simpa using hv
  · rintro ⟨c,hc,h⟩
    refine ⟨target-c,h,?_⟩
    have hk : c ∈ LinearMap.ker F.mkQ := by rwa [Submodule.ker_mkQ]
    change F.mkQ c=0 at hk
    rw [map_sub,hk,sub_zero]

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]

def coord (i : I) : I → ZMod 2 := fun j => if j=i then 1 else 0

theorem supportSpace (A : Set I) (x : I → ZMod 2) :
    x ∈ Submodule.span (ZMod 2) (coord '' A) ↔ ∀ i ∉ A, x i=0 := by
  classical
  constructor
  · intro h i ni
    let K : Submodule (ZMod 2) (I → ZMod 2) :=
      { carrier := {v | v i=0}
        zero_mem' := rfl
        add_mem' := by intro a b ha hb; change a i+b i=0; rw [ha,hb,add_zero]
        smul_mem' := by intro a b hb; change a*b i=0; rw [hb,mul_zero] }
    have sub : Submodule.span (ZMod 2) (coord '' A) ≤ K := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change (if i=j then (1 : ZMod 2) else 0)=0
      have hij : i ≠ j := by
        rintro rfl
        exact ni hj
      exact if_neg hij
    exact sub h
  · intro h
    have eq : (∑ j : I, x j • coord j) = x := by
      funext i
      simp [Finset.sum_apply,Pi.smul_apply,coord]
    rw [← eq]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    · rw [h i hi,zero_smul]
      exact Submodule.zero_mem _

/-- A fixed preprocessing matrix and positive rows indexed by A. The target
    can use arbitrary fixed combinations from that matrix, whose off-A
    entries must reproduce the target exactly. -/
theorem cylinder {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    (L : D →ₗ[ZMod 2] (I → ZMod 2)) (A : Set I) (target : I → ZMod 2) :
    L.range.mkQ target ∈ Submodule.span (ZMod 2) (L.range.mkQ '' (coord '' A)) ↔
    ∃ c : D, ∀ i ∉ A, L c i=target i := by
  rw [freeColumns]
  constructor
  · rintro ⟨_,⟨c,rfl⟩,h⟩
    have x := (supportSpace A _).mp h
    exact ⟨c,fun i ni => (sub_eq_zero.mp (x i ni)).symm⟩
  · rintro ⟨c,h⟩
    refine ⟨L c,⟨c,rfl⟩,(supportSpace A _).mpr ?_⟩
    intro i hi
    exact sub_eq_zero.mpr (h i hi).symm

end CylinderGate
