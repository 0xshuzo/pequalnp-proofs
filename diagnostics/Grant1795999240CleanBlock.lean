import Mathlib
namespace CleanBlock
open Finset LinearMap Module Submodule
theorem factor_of_rank_le {n m K : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (h : A.rank ≤ K) :
    ∃ (rowVec : Fin K → Fin n → ℝ) (colVec : Fin K → Fin m → ℝ),
      ∀ i j, A i j = ∑ k : Fin K, rowVec k i * colVec k j := by
  let r := A.rank
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range A.mulVecLin)
    (rfl : Module.finrank ℝ (LinearMap.range A.mulVecLin) = r)
  have hcol : ∀ j : Fin m, (fun i => A i j) ∈ LinearMap.range A.mulVecLin := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec_single]
  let rowVec : Fin K → Fin n → ℝ := fun k i =>
    if hk : k.val < r then (b ⟨k.val, hk⟩).val i else 0
  let colVec : Fin K → Fin m → ℝ := fun k j =>
    if hk : k.val < r then b.repr ⟨fun i => A i j, hcol j⟩ ⟨k.val, hk⟩ else 0
  refine ⟨rowVec, colVec, fun i j => ?_⟩
  have hrepr : ∑ t : Fin r, (b.repr ⟨fun i => A i j, hcol j⟩ t) • (b t) =
      ⟨fun i => A i j, hcol j⟩ := b.sum_repr ⟨fun i => A i j, hcol j⟩
  have heval : A i j = ∑ t : Fin r, (b t).val i * b.repr ⟨fun i => A i j, hcol j⟩ t := by
    have h1 := congrArg (fun (v : LinearMap.range A.mulVecLin) => v.val i) hrepr
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [heval]
  symm
  have hfilt : ∑ k : Fin K, rowVec k i * colVec k j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin K => k.val < r), rowVec k i * colVec k j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hnk
    rw [Finset.mem_filter] at hnk
    have hge : ¬ k.val < r := fun hk => hnk ⟨Finset.mem_univ k, hk⟩
    simp [rowVec, colVec, hge]
  rw [hfilt]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro k1 _ k2 _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro t _
    refine ⟨⟨t.val, Nat.lt_of_lt_of_le t.isLt h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
  · intro k hk
    have hlt : k.val < r := (Finset.mem_filter.mp hk).2
    simp only [rowVec, colVec, hlt, dite_true]
    rfl


abbrev X := Fin 17 → ℝ
abbrev Y := Fin 14 → ℝ
abbrev W := X × Y

theorem activeRank (F : W →ₗ[ℝ] W) (A : Matrix (Fin 17) (Fin 17) ℝ)
    (budget : finrank ℝ (range F) ≤ 17)
    (bottom : ∀ x : W, (F x).2 = (25:ℝ) • x.2)
    (corner : ∀ x : X, (F (x,0)).1 = A.mulVecLin x) : A.rank ≤ 3 := by
  let g : range F →ₗ[ℝ] Y := (LinearMap.snd ℝ X Y).comp (range F).subtype
  have onto : Function.Surjective g := by
    intro y
    let z : W := (0,(1/25:ℝ) • y)
    refine ⟨⟨F z, ⟨z,rfl⟩⟩,?_⟩
    change (F z).2=y
    rw [bottom]
    simp [z,smul_smul]
  have im : finrank ℝ (range g)=14 := by
    rw [LinearMap.range_eq_top.mpr onto]
    simp [Y,Module.finrank_pi]
  have member (y : range A.mulVecLin) : ((y.val,0) : W) ∈ range F := by
    obtain ⟨x,hx⟩ := y.property
    refine ⟨(x,0), Prod.ext ?_ ?_⟩
    · exact (corner x).trans hx
    · simp [bottom]
  let lift : range A.mulVecLin →ₗ[ℝ] ker g :=
    { toFun := fun y => ⟨⟨(y.val,0),member y⟩,rfl⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective lift := by
    intro a b h
    exact Subtype.ext (congrArg (fun t : ker g => t.val.val.1) h)
  have h := lift.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj] at h
  have he : finrank ℝ (range lift) = A.rank := by simpa [Matrix.rank] using h
  have bound := Submodule.finrank_mono (show range lift ≤ (⊤ : Submodule ℝ (ker g)) from le_top)
  rw [he] at bound
  have l : A.rank ≤ finrank ℝ (ker g) := by simpa using bound
  have d := g.finrank_range_add_finrank_ker
  omega
theorem coordinates (F : W →ₗ[ℝ] W) (A : Matrix (Fin 17) (Fin 17) ℝ)
    (budget : finrank ℝ (range F) ≤ 17) (bottom : ∀ x : W, (F x).2=(25:ℝ) • x.2)
    (corner : ∀ x : X, (F (x,0)).1 = A.mulVecLin x) :
    ∃ x y : Fin 17 → Fin 3 → ℝ, ∀ i j, ∑ t, x i t*y j t = A i j := by
  obtain ⟨u,v,rep⟩ := factor_of_rank_le A (activeRank F A budget bottom corner)
  exact ⟨fun i t => u t i,fun j t => v t j,fun i j => (rep i j).symm⟩
end CleanBlock
