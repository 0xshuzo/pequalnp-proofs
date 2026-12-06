import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2315_aux

open InnerProductSpace
open scoped Matrix

private abbrev Pt (m : ℕ) := Fin m → ℝ

private noncomputable def form {m : ℕ} {J : Type} (A : Matrix J (Fin m) ℤ) (j : J) : Pt m →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (A j i:ℝ)*x i
  map_add' x y := by
    change (∑ i,(A j i:ℝ)*(x i+y i))=(∑ i,(A j i:ℝ)*x i)+(∑ i,(A j i:ℝ)*y i)
    simp only [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i,(A j i:ℝ)*(a*x i))=a*(∑ i,(A j i:ℝ)*x i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private def region {m : ℕ} {J : Type} (A : Matrix J (Fin m) ℤ) (b : J→ℤ) : Set (Pt m) :=
  {x | ∀ j, form A j x ≤ (b j:ℝ)}

private theorem region_closed {m : ℕ} {J : Type} (A : Matrix J (Fin m) ℤ) (b : J→ℤ) :
    IsClosed (region A b) := by
  rw [show region A b=⋂ j, {x : Pt m | form A j x ≤ (b j:ℝ)} by ext x; simp [region]]
  exact isClosed_iInter (fun j => isClosed_le (form A j).continuous_of_finiteDimensional continuous_const)

private theorem region_convex {m : ℕ} {J : Type} (A : Matrix J (Fin m) ℤ) (b : J→ℤ) :
    Convex ℝ (region A b) := by
  intro x hx y hy p q hp hq hsum j
  change form A j (p • x+q • y) ≤ (b j:ℝ)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ p*(b j:ℝ)+q*(b j:ℝ) := add_le_add (mul_le_mul_of_nonneg_left (hx j) hp)
      (mul_le_mul_of_nonneg_left (hy j) hq)
    _ = _ := by rw [←add_mul,hsum,one_mul]

private theorem region_compact {m : ℕ} {J : Type} (A : Matrix J (Fin m) ℤ) (b : J→ℤ)
    (hb : ∀ x∈region A b, ∀ i, 0 ≤ x i ∧ x i ≤ 1) : IsCompact (region A b) :=
  (isCompact_Icc : IsCompact (Set.Icc (0 : Pt m) 1)).of_isClosed_subset
    (region_closed _ _) (fun x hx => ⟨fun i => (hb x hx i).1,fun i => (hb x hx i).2⟩)

private theorem uniform_small {J : Type} [Fintype J] (f : J→ℝ) (h : ∀ j, 0 < f j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε≤f j := by
  classical
  let S := insert 1 (Finset.univ.image f)
  let hs : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε := S.min' hs
  refine ⟨ε,?_,fun j => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))⟩
  have he := S.min'_mem hs
  rcases Finset.mem_insert.mp he with he|he
  · change 0 < S.min' hs
    rw [he]
    norm_num
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    change 0 < S.min' hs
    rw [←hj]
    exact h j

private theorem active_null {m : ℕ} {J : Type} [Fintype J] (A : Matrix J (Fin m) ℤ) (b : J→ℤ)
    {x : Pt m} (hx : x∈(region A b).extremePoints ℝ) (v : Pt m)
    (hv : ∀ j, form A j x=(b j:ℝ) → form A j v=0) : v=0 := by
  classical
  have close (j : J) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t|≤δ → form A j (x+t•v)≤(b j:ℝ) := by
    have h₀ : form A j x ≤ (b j:ℝ) := hx.1 j
    by_cases h : form A j x=(b j:ℝ)
    · refine ⟨1,zero_lt_one,fun t _ => ?_⟩
      simp [map_add,h,hv j h]
    · let p := (b j:ℝ)-form A j x
      let q := |form A j v|+1
      have hp : 0 < p := sub_pos.mpr (lt_of_le_of_ne h₀ h)
      have hq : 0 < q := by dsimp [q]; positivity
      refine ⟨p/q,div_pos hp hq,fun t ht => ?_⟩
      have hh : |t*form A j v| ≤ p := by
        rw [abs_mul]
        calc
          |t| * |form A j v| ≤ (p/q)*q :=
            mul_le_mul ht (by dsimp [q]; linarith) (abs_nonneg _) (div_nonneg hp.le hq.le)
          _ = p := div_mul_cancel₀ _ hq.ne'
      rw [map_add,map_smul,smul_eq_mul]
      have hT := (le_abs_self _).trans hh
      dsimp [p] at hT
      linarith
  choose d hd hc using close
  obtain ⟨ε,hε,hh⟩ := uniform_small d hd
  have hplus : x+ε•v∈region A b := fun j => hc j ε ((abs_of_pos hε).symm ▸ hh j)
  have hminus : x+(-ε)•v∈region A b := fun j => hc j (-ε) (by rw [abs_neg,abs_of_pos hε]; exact hh j)
  have hseg : x∈openSegment ℝ (x+ε•v) (x+(-ε)•v) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i
    change (1/2:ℝ)*(x i+ε*v i)+(1/2:ℝ)*(x i+(-ε)*v i)=x i
    ring
  have he := hx.2 hplus hminus hseg
  have hV : ε•v=0 := add_left_cancel (he.trans (add_zero x).symm)
  exact (smul_eq_zero.mp hV).resolve_left hε.ne'

private abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)
private def eu {m : ℕ} (x : Pt m) : Eu m := WithLp.toLp 2 x

private theorem eu_form {m : ℕ} {J : Type} (A : Matrix J (Fin m) ℤ) (j : J) (z : Eu m) :
    inner ℝ (eu (fun i => (A j i:ℝ))) z = form A j z.ofLp := by
  simp [PiLp.inner_apply,eu,form,Real.inner_apply,mul_comm]

private theorem active_span {m : ℕ} {J : Type} [Fintype J] (A : Matrix J (Fin m) ℤ) (b : J→ℤ)
    {x : Pt m} (hx : x∈(region A b).extremePoints ℝ) :
    let r := fun j : {j : J // form A j x=(b j:ℝ)} => eu (fun i => (A j.val i:ℝ))
    Submodule.span ℝ (Set.range r)=⊤ := by
  dsimp only
  let K := Submodule.span ℝ (Set.range (fun j : {j : J // form A j x=(b j:ℝ)} => eu (fun i => (A j.val i:ℝ))))
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have hh : z.ofLp=0 := by
    apply active_null A b hx
    intro j hj
    have h := (Submodule.mem_orthogonal K z).mp hz _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    simpa only [eu_form] using h
  exact WithLp.ofLp_injective 2 hh

private theorem det_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ j, (∑ i, (M j i)^2) ≤ 4) : |M.det| ≤ (2:ℝ)^m := by
  classical
  let f (j : Fin m) := eu (M j)
  let c := EuclideanSpace.basisFun (Fin m) ℝ
  have hd : Module.finrank ℝ (Eu m)=Fintype.card (Fin m) := by simp
  let b := gramSchmidtOrthonormalBasis hd f
  have hC : c.toBasis.toMatrix f=M.transpose := by
    ext i j
    rfl
  have hm : c.toBasis.toMatrix b * b.toBasis.toMatrix f=c.toBasis.toMatrix f :=
    c.toBasis.toMatrix_mul_toMatrix b.toBasis _
  have he : |(c.toBasis.toMatrix b).det|=1 := by
    rw [←Module.Basis.det_apply,←Real.norm_eq_abs]
    exact c.det_to_matrix_orthonormalBasis b
  have h : |M.det|=∏ i, |inner ℝ (b i) (f i)| := by
    rw [←Matrix.det_transpose,←hC,←hm,Matrix.det_mul,abs_mul,he,one_mul,←Module.Basis.det_apply]
    change |(gramSchmidtOrthonormalBasis hd f).toBasis.det f|=_
    rw [gramSchmidtOrthonormalBasis_det,Finset.abs_prod]
  rw [h]
  have hh : ∀ j, ‖f j‖ ≤ 2 := by
    intro j
    have hs : ‖f j‖^2 ≤ 4 := by rw [EuclideanSpace.real_norm_sq_eq]; exact hM j
    nlinarith [norm_nonneg (f j)]
  calc
    _ ≤ ∏ _i : Fin m, (2:ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => (abs_real_inner_le_norm _ _).trans (by simpa using hh i))
    _ = _ := by simp

private theorem abs_cast (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]

private theorem extreme_integral {m : ℕ} {J : Type} [Fintype J] (A : Matrix J (Fin m) ℤ) (b : J→ℤ)
    (hA : ∀ j, (∑ i, (A j i:ℝ)^2) ≤ 4) {x : Pt m} (hx : x∈(region A b).extremePoints ℝ)
    (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ e : ℕ, 0 < e ∧ e≤2^m ∧ ∃ t : Fin m→ℕ, ∀ i, t i≤e ∧ (t i:ℝ)=(e:ℝ)*x i := by
  classical
  let T := {j : J // form A j x=(b j:ℝ)}
  let r (j : T) := eu (fun i => (A j.val i:ℝ))
  have hs : Submodule.span ℝ (Set.range r)=⊤ := active_span A b hx
  obtain ⟨K,a,hi,hspan,hl⟩ := exists_linearIndependent' ℝ r
  letI : Fintype K := Fintype.ofInjective a hi
  let B : Module.Basis K ℝ (Eu m) := Module.Basis.mk hl (by rw [hspan,hs])
  have hk : Fintype.card K=m := by simpa using (Module.finrank_eq_card_basis B).symm
  let f : Fin m ≃ K := (Fintype.equivFinOfCardEq hk).symm
  let S : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => A (a (f i)).val j)
  let SR := S.map (Int.castRingHom ℝ)
  let b₀ (i : Fin m) := b (a (f i)).val
  have hLI : LinearIndependent ℝ SR.row := by
    have hh := (linearIndependent_equiv f).mpr hl
    let L := WithLp.linearEquiv 2 ℝ (Pt m)
    exact hh.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  have hdet : SR.det≠0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det SR).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hLI))
  have hDet : SR.det=(S.det:ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix S).det=(Int.castRingHom ℝ) S.det
    exact (RingHom.map_det (Int.castRingHom ℝ) S).symm
  have hS : S.det≠0 := fun h => hdet (by rw [hDet,h]; simp)
  let e := S.det.natAbs
  have he : 0 < e := Int.natAbs_pos.mpr hS
  have hB : e ≤ 2^m := by
    have hh := det_bound SR (fun j => hA (a (f j)).val)
    rw [hDet,←abs_cast] at hh
    exact_mod_cast hh
  let p := Matrix.cramer S b₀
  have hb₀ : SR *ᵥ x=(fun i => (b₀ i:ℝ)) := funext (fun i => (a (f i)).property)
  have hp : (fun i => (p i:ℝ))=SR.det • x := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    rw [Matrix.mulVec_smul,hb₀,hDet]
    have h := congrArg (fun t : Fin m→ℤ => fun i => (t i:ℝ)) (Matrix.mulVec_cramer S b₀)
    ext i
    have hh := congrFun h i
    simpa [Matrix.mulVec,dotProduct,SR,Pi.smul_apply,smul_eq_mul] using hh
  have hf (i : Fin m) : (p i:ℝ)=(S.det:ℝ)*x i := by
    simpa [hDet,Pi.smul_apply,smul_eq_mul] using congrFun hp i
  let g (i : Fin m) : ℤ := if S.det<0 then -p i else p i
  have hg (i : Fin m) : (g i:ℝ)=(e:ℝ)*x i := by
    dsimp [g,e]
    rw [abs_cast]
    by_cases h : S.det<0
    · have hh : (S.det:ℝ)<0 := by exact_mod_cast h
      rw [if_pos h,Int.cast_neg,hf,abs_of_neg hh,neg_mul]
    · have hh : 0≤(S.det:ℝ) := by exact_mod_cast le_of_not_gt h
      rw [if_neg h,hf,abs_of_nonneg hh]
  have hgn (i : Fin m) : 0≤g i := by
    have h : 0≤(g i:ℝ) := by
      rw [hg]
      exact mul_nonneg (Nat.cast_nonneg e : (0:ℝ)≤e) (hb i).1
    exact_mod_cast h
  let t (i : Fin m) := (g i).toNat
  have ht (i : Fin m) : (t i:ℝ)=(e:ℝ)*x i := by
    rw [←hg]
    exact_mod_cast Int.toNat_of_nonneg (hgn i)
  refine ⟨e,he,hB,t,fun i => ⟨?_,ht i⟩⟩
  have hh : (t i:ℝ)≤(e:ℝ) := by
    rw [ht]
    simpa using mul_le_mul_of_nonneg_left (hb i).2 (Nat.cast_nonneg e : (0:ℝ)≤e)
  exact_mod_cast hh

private noncomputable def grid (m B : ℕ) : Set (Pt m) :=
  Set.range (fun p : (j : Fin B) × (Fin m→Fin (j.val+2)) =>
    fun i => ((p.2 i).val:ℝ)/((p.1.val+1:ℕ):ℝ))

private theorem grid_finite (m B : ℕ) : (grid m B).Finite := Set.finite_range _

private theorem grid_mem {m B : ℕ} {x : Pt m} {e : ℕ} {t : Fin m→ℕ}
    (he : 0 < e) (hB : e≤B) (h : ∀ i,t i≤e ∧ (t i:ℝ)=(e:ℝ)*x i) : x∈grid m B := by
  let j : Fin B := ⟨e-1,by omega⟩
  have hj : j.val+1=e := by dsimp [j]; omega
  refine ⟨⟨j,fun i => ⟨t i,by have := (h i).1; omega⟩⟩,?_⟩
  funext i
  change (t i:ℝ)/((j.val+1:ℕ):ℝ)=x i
  rw [hj,div_eq_iff (by exact_mod_cast he.ne'),(h i).2,mul_comm]

private theorem grid_pull {m B : ℕ} {x : Pt m} (h : x∈grid m B) :
    ∃ e : ℕ, 0 < e ∧ e≤B ∧ ∃ t : Fin m→ℕ, ∀ i,t i≤e ∧ (t i:ℝ)=(e:ℝ)*x i := by
  obtain ⟨⟨j,t⟩,rfl⟩ := h
  refine ⟨j.val+1,by omega,by have := j.isLt; omega,fun i => (t i).val,
    fun i => ⟨Nat.le_of_lt_succ (t i).isLt,?_⟩⟩
  have he : ((j.val+1:ℕ):ℝ)≠0 := by positivity
  change ((t i).val:ℝ)=((j.val+1:ℕ):ℝ)*(((t i).val:ℝ)/((j.val+1:ℕ):ℝ))
  field_simp

private theorem small_convex {m : ℕ} {J : Type} [Fintype J] (A : Matrix J (Fin m) ℤ) (b : J→ℤ)
    (hA : ∀ j, (∑ i, (A j i:ℝ)^2) ≤ 4) (hb : ∀ x∈region A b, ∀ i, 0≤x i ∧ x i≤1)
    {x : Pt m} (hx : x∈region A b) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι→Pt m) (w : ι→ℝ),
      Fintype.card ι ≤ m+1 ∧ (∀ i,p i∈region A b ∧ p i∈grid m (2^m)) ∧ (∀ i, 0 < w i) ∧
      (∑ i,w i)=1 ∧ (∑ i,w i • p i)=x := by
  classical
  let S := region A b ∩ grid m (2^m)
  have hS : S.Finite := (grid_finite _ _).subset Set.inter_subset_right
  have he : (region A b).extremePoints ℝ ⊆ S := by
    intro y hy
    obtain ⟨d,hd,hl,t,ht⟩ := extreme_integral A b hA hy (hb y hy.1)
    exact ⟨hy.1,grid_mem hd hl ht⟩
  have hx' : x∈convexHull ℝ S := by
    apply (closure_minimal (convexHull_mono he) (hS.isClosed_convexHull ℝ))
    rw [closure_convexHull_extremePoints (region_compact _ _ hb) (region_convex _ _)]
    exact hx
  obtain ⟨ι,hi,p,w,hp,hl,hw,hone,hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx'
  letI : Fintype ι := hi
  have hh : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ m := by
    simpa using Submodule.finrank_le (vectorSpan ℝ (Set.range p))
  exact ⟨ι,hi,p,w,hl.card_le_finrank_succ.trans (Nat.add_le_add_right hh 1),
    fun i => hp ⟨i,rfl⟩,hw,hone,hsum⟩

private abbrev Host (k : ℕ) :=
  (N : ℕ) × ((Fin N → Fin N → Prop) × (Fin N → Fin 3 → Prop) × (Fin k → Fin N))

private abbrev Counts {k : ℕ} (A : Host k) := Fin A.1 → Fin 3 → ℕ

private def ord {k : ℕ} (A : Host k) := ∀ u v, A.2.1 u v → u.val < v.val

private noncomputable def positions {d : ℕ} (f : Fin d → Fin 3) (c : Fin 3) : Finset (Fin d) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => f j=c)

private theorem pos_mem {d : ℕ} {f : Fin d → Fin 3} {c : Fin 3} {i : Fin d} :
    i∈positions f c ↔ f i=c := by simp [positions]

private def tables {k : ℕ} (A : Host k) (d : ℕ) (t : Counts A) :=
  ∃ (π : Fin A.1 → Fin A.1 → Equiv.Perm (Fin d)) (f : Fin A.1 → Fin d → Fin 3),
    (∀ u j, A.2.2.1 u (f u j)) ∧ (∀ u v, A.2.1 u v → ∀ j, f u j ≠ f v (π u v j)) ∧
      ∀ u c, (positions (f u) c).card=t u c

private def ports {k : ℕ} (A : Host k) (d : ℕ) (x : Fin k→ℕ) :=
  ∃ t, tables A d t ∧ ∀ i, t (A.2.2.2 i) 1=x i

private def good {k : ℕ} (A : Host k) (d : ℕ) (t : Counts A) :=
  (∀ u, (∑ c,t u c)=d) ∧
  (∀ u c, ¬A.2.2.1 u c → t u c=0) ∧
  (∀ u v, A.2.1 u v → ∀ c, t u c+t v c≤d)

private theorem pos_sum {d : ℕ} (f : Fin d→Fin 3) : (∑ c,(positions f c).card)=d := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f:=f) (s:=Finset.univ) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ,Fintype.card_fin] at h
  refine (Finset.sum_congr rfl (fun c _ => ?_)).trans h.symm
  congr 1
  ext i
  simp [positions]

private theorem matching {d : ℕ} (f g : Fin d→Fin 3) :
    (∃ p : Equiv.Perm (Fin d), ∀ i, f i≠g (p i)) ↔
      ∀ c, (positions f c).card+(positions g c).card≤d := by
  classical
  constructor
  · rintro ⟨p,hp⟩ c
    let B : Finset (Fin d) := Finset.univ \ positions g c
    have hB : B.card=d-(positions g c).card := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have hJ : (positions f c).map p.toEmbedding⊆B := by
      intro i hi
      obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hg => hp r ((pos_mem.mp hr).trans (pos_mem.mp hg).symm)⟩
    have hc := Finset.card_le_card hJ
    rw [Finset.card_map,hB] at hc
    have ha := Finset.card_le_card (Finset.subset_univ (positions g c))
    rw [Finset.card_univ,Fintype.card_fin] at ha
    omega
  · intro h
    let C (i : Fin d) := (Finset.univ : Finset (Fin d)).filter (fun j => f i≠g j)
    have cm (i j : Fin d) : j∈C i ↔ f i≠g j := by simp [C]
    have hall (T : Finset (Fin d)) : T.card≤(T.biUnion C).card := by
      by_cases ht : T.Nonempty
      · obtain ⟨i,hi⟩ := ht
        by_cases hs : ∀ j∈T, f j=f i
        · have ha := Finset.card_le_card (show T⊆positions f (f i) from fun j hj => pos_mem.mpr (hs j hj))
          let B : Finset (Fin d) := Finset.univ \ positions g (f i)
          have hb : B.card=d-(positions g (f i)).card := by
            unfold B
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
          have hBc := Finset.card_le_card (show B⊆T.biUnion C from fun j hj =>
            Finset.mem_biUnion.mpr ⟨i,hi,(cm i j).mpr (fun he => (Finset.mem_sdiff.mp hj).2 (pos_mem.mpr he.symm))⟩)
          rw [hb] at hBc
          have h₀ := h (f i)
          omega
        · push_neg at hs
          obtain ⟨i',hi',he⟩ := hs
          refine Finset.card_le_card (fun j _ => Finset.mem_biUnion.mpr ?_)
          by_cases hj : g j=f i
          · exact ⟨i',hi',(cm _ _).mpr (fun h' => he (h'.trans hj))⟩
          · exact ⟨i,hi,(cm _ _).mpr (fun h => hj h.symm)⟩
      · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
    obtain ⟨p,hp,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective C).mp hall
    exact ⟨Equiv.ofBijective p ⟨hp,Finite.injective_iff_surjective.mp hp⟩,fun i => (cm _ _).mp (hm i)⟩

private theorem color_counts {d : ℕ} (t : Fin 3→ℕ) (ht : (∑ c,t c)=d) :
    ∃ f : Fin d→Fin 3, ∀ c,(positions f c).card=t c := by
  classical
  let S := (c : Fin 3) × Fin (t c)
  have hS : Fintype.card S=d := by simpa [S,Fintype.card_sigma] using ht
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq hS).symm
  let f (i : Fin d) := (e i).1
  refine ⟨f,fun c => ?_⟩
  let g (j : Fin (t c)) := e.symm ⟨c,j⟩
  have G : positions f c=(Finset.univ : Finset (Fin (t c))).image g := by
    ext i
    rw [pos_mem,Finset.mem_image]
    constructor
    · intro h
      rcases he : e i with ⟨a,j⟩
      have ha : a=c := by simpa only [f,he] using h
      subst a
      exact ⟨j,Finset.mem_univ _,by
        change e.symm ⟨c,j⟩=i
        rw [←he,Equiv.symm_apply_apply]⟩
    · rintro ⟨j,_,rfl⟩
      simp [f,g]
  have hi : Function.Injective g := fun a b h => by
    have he := e.symm.injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  rw [G,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

private theorem good_tables {k : ℕ} (A : Host k) (d : ℕ) (t : Counts A) :
    good A d t ↔ tables A d t := by
  classical
  constructor
  · rintro ⟨hs,hn,he⟩
    have ht := fun u => color_counts (t u) (hs u)
    choose f hf using ht
    have hp (u v : Fin A.1) (h : A.2.1 u v) : ∃ p : Equiv.Perm (Fin d), ∀ j, f u j≠ f v (p j) := by
      apply (matching (f u) (f v)).mpr
      intro c
      rw [hf,hf]
      exact he u v h c
    let π (u v : Fin A.1) : Equiv.Perm (Fin d) :=
      if h : A.2.1 u v then Classical.choose (hp u v h) else Equiv.refl _
    refine ⟨π,f,?_,?_,hf⟩
    · intro u j
      by_contra h
      have hz := hn u (f u j) h
      have hx : 0 < (positions (f u) (f u j)).card := Finset.card_pos.mpr ⟨j,pos_mem.mpr rfl⟩
      rw [hf,hz] at hx
      omega
    · intro u v hu j
      have hπ : π u v=Classical.choose (hp u v hu) := by unfold π; rw [dite_eq_left hu]
      rw [hπ]
      exact Classical.choose_spec (hp u v hu) j
  · rintro ⟨π,f,ha,hp,hf⟩
    refine ⟨fun u => ?_,fun u c h => ?_,fun u v he c => ?_⟩
    · simpa only [hf] using pos_sum (f u)
    · rw [←hf,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact h ((pos_mem.mp hj) ▸ ha u j)
    · have hh := (matching (f u) (f v)).mp ⟨π u v,hp u v he⟩ c
      simpa only [hf] using hh

private def coord (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

private def coef : Fin 3→Fin 2→ℤ := ![![1,0],![0,1],![-1,-1]]
private def bias : Fin 3→ℤ := ![0,0,1]

private def coeff {n : ℕ} (u : Fin n) (c : Fin 3) (i : Fin (2*n)) : ℤ :=
  let p := (coord n).symm i
  if p.1=u then coef c p.2 else 0

private theorem sum_single_row {n : ℕ} (u : Fin n) (f : Fin n→Fin 2→ℝ) :
    (∑ p : Fin n × Fin 2, if p.1=u then f p.1 p.2 else 0) = ∑ j, f u j := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

private noncomputable def rowDot {n : ℕ} (u : Fin n) (c : Fin 3) (x : Pt (2*n)) :=
  ∑ i, (coeff u c i:ℝ)*x i

private theorem row_dot {n : ℕ} (u : Fin n) (c : Fin 3) (x : Pt (2*n)) :
    rowDot u c x=∑ j : Fin 2, (coef c j:ℝ)*x (coord n (u,j)) := by
  unfold rowDot
  rw [←Fintype.sum_equiv (coord n) (fun p => (coeff u c (coord n p):ℝ)*x (coord n p)) _ (fun _ => rfl)]
  rw [←sum_single_row u (fun v j => (coef c j:ℝ)*x (coord n (v,j)))]
  apply Finset.sum_congr rfl
  rintro ⟨v,j⟩ _
  by_cases h : v=u
  · subst v
    simp [coeff]
  · simp [coeff,h]

private theorem coef_norm (c : Fin 3) : (∑ j : Fin 2, (coef c j:ℝ)^2)≤2 := by
  fin_cases c <;> norm_num [coef,Fin.sum_univ_two]

private theorem row_norm {n : ℕ} (u : Fin n) (c : Fin 3) :
    (∑ i, (coeff u c i:ℝ)^2)≤2 := by
  have h : (∑ i, (coeff u c i:ℝ)^2)=∑ j : Fin 2, (coef c j:ℝ)^2 := by
    rw [←Fintype.sum_equiv (coord n) (fun p => (coeff u c (coord n p):ℝ)^2) _ (fun _ => rfl)]
    rw [←sum_single_row u (fun _ j => (coef c j:ℝ)^2)]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1=u <;> simp [coeff,hp]
  rw [h]
  exact coef_norm c

private theorem pair_norm {n : ℕ} (u v : Fin n) (h : u≠v) (c : Fin 3) :
    (∑ i, ((coeff u c i:ℝ)+(coeff v c i:ℝ))^2) ≤ 4 := by
  have hI (i : Fin (2*n)) :
      ((coeff u c i:ℝ)+(coeff v c i:ℝ))^2=(coeff u c i:ℝ)^2+(coeff v c i:ℝ)^2 := by
    by_cases he : ((coord n).symm i).1=u
    · have hn : ((coord n).symm i).1≠v := fun hh => h (he.symm.trans hh)
      simp [coeff,he,hn,h]
    · simp [coeff,he]
  simp only [hI,Finset.sum_add_distrib]
  have h₁ := row_norm u c
  have h₂ := row_norm v c
  linarith

private abbrev Constraint (n : ℕ) := (Fin n×Fin 3) ⊕ ((Fin n×Fin 3) ⊕ (Fin n×Fin n×Fin 3))

private noncomputable def matrix {k : ℕ} (A : Host k) : Matrix (Constraint A.1) (Fin (2*A.1)) ℤ := by
  classical
  exact Matrix.of (fun j i => match j with
    | .inl (u,c) => -coeff u c i
    | .inr (.inl (u,c)) => if A.2.2.1 u c then 0 else coeff u c i
    | .inr (.inr (u,v,c)) => if A.2.1 u v then coeff u c i+coeff v c i else 0)

private noncomputable def rhs {k : ℕ} (A : Host k) : Constraint A.1→ℤ := by
  classical
  exact fun j => match j with
    | .inl (_,c) => bias c
    | .inr (.inl (u,c)) => if A.2.2.1 u c then 0 else -bias c
    | .inr (.inr (u,v,c)) => if A.2.1 u v then 1-2*bias c else 0

private theorem matrix_norm {k : ℕ} {A : Host k} (ho : ord A) (j : Constraint A.1) :
    (∑ i, (matrix A j i:ℝ)^2)≤4 := by
  classical
  rcases j with ⟨u,c⟩|(⟨u,c⟩|⟨u,v,c⟩)
  · simpa [matrix] using (row_norm u c).trans (by norm_num : (2:ℝ)≤4)
  · by_cases h : A.2.2.1 u c
    · simp [matrix,h]
    · simpa [matrix,h] using (row_norm u c).trans (by norm_num : (2:ℝ)≤4)
  · by_cases h : A.2.1 u v
    · simpa [matrix,h,Int.cast_add] using pair_norm u v (fun e => (lt_irrefl _) (e ▸ ho u v h)) c
    · simp [matrix,h]

private noncomputable def prob {n : ℕ} (x : Pt (2*n)) (u : Fin n) (c : Fin 3) :=
  (bias c:ℝ)+rowDot u c x

private theorem prob_zero {n : ℕ} (x : Pt (2*n)) (u : Fin n) : prob x u 0=x (coord n (u,0)) := by
  norm_num [prob,row_dot,Fin.sum_univ_two,coef,bias]

private theorem prob_one {n : ℕ} (x : Pt (2*n)) (u : Fin n) : prob x u 1=x (coord n (u,1)) := by
  norm_num [prob,row_dot,Fin.sum_univ_two,coef,bias]

private theorem prob_two {n : ℕ} (x : Pt (2*n)) (u : Fin n) :
    prob x u 2=1-x (coord n (u,0))-x (coord n (u,1)) := by
  norm_num [prob,row_dot,Fin.sum_univ_two,coef,bias]
  ring

private theorem prob_sum {n : ℕ} (x : Pt (2*n)) (u : Fin n) : (∑ c,prob x u c)=1 := by
  simp only [Fin.sum_univ_three,prob_zero,prob_one,prob_two]
  ring

private def normal {k : ℕ} (A : Host k) (x : Pt (2*A.1)) :=
  (∀ u c, 0 ≤ prob x u c) ∧
  (∀ u c, ¬A.2.2.1 u c → prob x u c=0) ∧
  (∀ u v, A.2.1 u v → ∀ c, prob x u c+prob x v c≤1)

private theorem row_nonneg {k : ℕ} {A : Host k} (u : Fin A.1) (c : Fin 3) (x : Pt (2*A.1)) :
    form (matrix A) (.inl (u,c)) x≤(rhs A (.inl (u,c)):ℝ) ↔ 0 ≤ prob x u c := by
  have h : form (matrix A) (.inl (u,c)) x=-rowDot u c x := by
    simp [matrix,form,rowDot,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  rw [h]
  change -rowDot u c x≤(bias c:ℝ) ↔ _
  unfold prob
  constructor <;> intro h' <;> linarith

private theorem row_excluded {k : ℕ} {A : Host k} (u : Fin A.1) (c : Fin 3) (x : Pt (2*A.1))
    (h : ¬A.2.2.1 u c) :
    form (matrix A) (.inr (.inl (u,c))) x≤(rhs A (.inr (.inl (u,c))):ℝ) ↔ prob x u c≤0 := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,matrix,Matrix.of_apply,if_neg h,rhs,Int.cast_neg]
  change rowDot u c x≤-(bias c:ℝ) ↔ _
  unfold prob
  constructor <;> intro h' <;> linarith

private theorem row_edge {k : ℕ} {A : Host k} (u v : Fin A.1) (c : Fin 3) (x : Pt (2*A.1))
    (h : A.2.1 u v) :
    form (matrix A) (.inr (.inr (u,v,c))) x≤(rhs A (.inr (.inr (u,v,c))):ℝ) ↔ prob x u c+prob x v c≤1 := by
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,matrix,Matrix.of_apply,if_pos h,rhs,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat,add_mul,Finset.sum_add_distrib]
  change rowDot u c x+rowDot v c x≤1-2*(bias c:ℝ) ↔ _
  unfold prob
  constructor <;> intro h' <;> linarith

private theorem reg_norm {k : ℕ} (A : Host k) (x : Pt (2*A.1)) : x∈region (matrix A) (rhs A) ↔ normal A x := by
  constructor
  · intro h
    have hp (u c) : 0≤prob x u c := (row_nonneg (A:=A) u c x).mp (h (.inl (u,c)))
    exact ⟨hp,fun u c hu => le_antisymm ((row_excluded u c x hu).mp (h (.inr (.inl (u,c))))) (hp u c),
      fun u v hu c => (row_edge u v c x hu).mp (h (.inr (.inr (u,v,c))))⟩
  · rintro ⟨hp,hn,he⟩ (⟨u,c⟩|⟨u,c⟩|⟨u,v,c⟩)
    · exact (row_nonneg u c x).mpr (hp u c)
    · by_cases h : A.2.2.1 u c
      · simp [form,matrix,rhs,h]
      · exact (row_excluded u c x h).mpr (hn u c h).le
    · by_cases h : A.2.1 u v
      · exact (row_edge u v c x h).mpr (he u v h c)
      · simp [form,matrix,rhs,h]

private theorem norm_box {k : ℕ} {A : Host k} {x : Pt (2*A.1)} (h : normal A x) :
    ∀ i, 0≤x i ∧ x i≤1 := by
  intro i
  obtain ⟨⟨u,j⟩,rfl⟩ := (coord A.1).surjective i
  have hs := prob_sum x u
  simp only [Fin.sum_univ_three] at hs
  have hh : j=0 ∨ j=1 := by
    have h' := j.isLt
    have hv : j.val=0 ∨ j.val=1 := by omega
    exact hv.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))
  rcases hh with rfl|rfl
  · rw [←prob_zero x u]
    exact ⟨h.1 _ _,by linarith [h.1 u 1,h.1 u 2]⟩
  · rw [←prob_one x u]
    exact ⟨h.1 _ _,by linarith [h.1 u 0,h.1 u 2]⟩

private theorem fin_three (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  have h := j.isLt
  have hv : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hv with he|he|he
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Or.inl (Fin.ext he))
  · exact Or.inr (Or.inr (Fin.ext he))

private noncomputable def scaled {k : ℕ} {A : Host k} (d : ℕ) (t : Counts A) : Pt (2*A.1) :=
  fun i => let p := (coord A.1).symm i
    ((t p.1 (Fin.castLE (by decide : 2≤3) p.2)):ℝ)/(d:ℝ)

private theorem scaled_prob {k : ℕ} {A : Host k} {d : ℕ} {t : Counts A} (hd : 0 < d)
    (h : ∀ u, (∑ c,t u c)=d) (u : Fin A.1) (c : Fin 3) :
    (d:ℝ)*prob (scaled d t) u c=(t u c:ℝ) := by
  have hD : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hs : (t u 0:ℝ)+(t u 1:ℝ)+(t u 2:ℝ)=(d:ℝ) := by
    exact_mod_cast (by simpa only [Fin.sum_univ_three] using h u)
  have diag (z : ℝ) : (d:ℝ)*(z/(d:ℝ))=z := by rw [mul_comm,div_mul_cancel₀ _ hD]
  rcases fin_three c with rfl|rfl|rfl
  · rw [prob_zero]
    simp only [scaled,Equiv.symm_apply_apply]
    exact diag (t u 0)
  · rw [prob_one]
    simp only [scaled,Equiv.symm_apply_apply]
    exact diag (t u 1)
  · rw [prob_two]
    simp only [scaled,Equiv.symm_apply_apply]
    change (d:ℝ)*(1-(t u 0:ℝ)/(d:ℝ)-(t u 1:ℝ)/(d:ℝ))=(t u 2:ℝ)
    rw [mul_sub,mul_sub,mul_one,diag,diag]
    linarith

private theorem normalize_good {k : ℕ} {A : Host k} {d : ℕ} {t : Counts A} (hd : 0 < d) (h : good A d t) :
    normal A (scaled d t) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨fun u c => ?_,fun u c hu => ?_,fun u v he c => ?_⟩
  · have he := scaled_prob hd h.1 u c
    apply nonneg_of_mul_nonneg_right _ hD
    rw [he]
    positivity
  · have he := scaled_prob hd h.1 u c
    rw [h.2.1 u c hu,Nat.cast_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hD.ne'
  · apply le_of_mul_le_mul_left _ hD
    rw [mul_add,mul_one,scaled_prob hd h.1,scaled_prob hd h.1]
    exact_mod_cast h.2.2 u v he c

private theorem good_from_prob {k : ℕ} {A : Host k} {d : ℕ} {t : Counts A} {x : Pt (2*A.1)}
    (h : normal A x) (ht : ∀ u c, (t u c:ℝ)=(d:ℝ)*prob x u c) : good A d t := by
  refine ⟨fun u => ?_,fun u c hu => ?_,fun u v hu c => ?_⟩
  · have hh : (∑ c,(t u c:ℝ))=(d:ℝ) := by simp only [ht,←Finset.mul_sum,prob_sum,mul_one]
    exact_mod_cast hh
  · have hh := ht u c
    rw [h.2.1 u c hu,mul_zero] at hh
    exact_mod_cast hh
  · have hh : (t u c:ℝ)+(t v c:ℝ)≤(d:ℝ) := by
      rw [ht,ht,←mul_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (h.2.2 u v hu c) (Nat.cast_nonneg d : 0≤(d:ℝ))
    exact_mod_cast hh

private theorem grid_counts {k : ℕ} {A : Host k} {x : Pt (2*A.1)} {d : ℕ} {t : Fin (2*A.1)→ℕ}
    (h : normal A x) (ht : ∀ i,(t i:ℝ)=(d:ℝ)*x i) :
    ∃ r : Counts A, ∀ u c,(r u c:ℝ)=(d:ℝ)*prob x u c := by
  let R (u : Fin A.1) : Fin 3→ℕ :=
    ![t (coord A.1 (u,0)),t (coord A.1 (u,1)),d-(t (coord A.1 (u,0))+t (coord A.1 (u,1)))]
  refine ⟨R,fun u c => ?_⟩
  rcases fin_three c with rfl|rfl|rfl
  · simpa [R,prob_zero] using ht (coord A.1 (u,0))
  · simpa [R,prob_one] using ht (coord A.1 (u,1))
  · let a := coord A.1 (u,0)
    let b := coord A.1 (u,1)
    change ((d-(t a+t b):ℕ):ℝ)=(d:ℝ)*prob x u 2
    have hh : (t a:ℝ)+(t b:ℝ)≤(d:ℝ) := by
      have hp : 0≤(d:ℝ)*prob x u 2 := mul_nonneg (Nat.cast_nonneg _) (h.1 _ _)
      rw [ht,ht,←mul_add]
      rw [prob_two] at hp
      dsimp [a,b]
      linarith
    have hh' : t a+t b≤d := by exact_mod_cast hh
    rw [Nat.cast_sub hh',Nat.cast_add,ht,ht,prob_two]
    dsimp [a,b]
    ring

private theorem prob_combination {m : ℕ} {ι : Type} [Fintype ι] (p : ι→Pt (2*m)) (w : ι→ℝ)
    (x : Pt (2*m)) (h₁ : (∑ i,w i)=1) (h₂ : (∑ i,w i • p i)=x) (u : Fin m) (c : Fin 3) :
    (∑ i,w i*prob (p i) u c)=prob x u c := by
  have hx (j : Fin (2*m)) : (∑ i,w i*p i j)=x j := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun h₂ j
  rcases fin_three c with rfl|rfl|rfl
  · simpa only [prob_zero] using hx (coord m (u,0))
  · simpa only [prob_one] using hx (coord m (u,1))
  · simp only [prob_two,mul_sub,mul_one,Finset.sum_sub_distrib,h₁,hx]

private theorem good_mix {k : ℕ} {A : Host k} {ι : Type} [Fintype ι]
    (e : ι→ℕ) (r : ι → Counts A) (w : ι→ℝ) (hw : ∀ i, 0≤w i) (hr : ∀ i,good A (e i) (r i))
    (d : ℕ) (t : Counts A) (hd : (∑ i,w i*(e i:ℝ))=(d:ℝ))
    (ht : ∀ u c,(∑ i,w i*(r i u c:ℝ))=(t u c:ℝ)) : good A d t := by
  refine ⟨fun u => ?_,fun u c h => ?_,fun u v h c => ?_⟩
  · have h : (∑ c,(t u c:ℝ))=(d:ℝ) := by
      simp only [←ht,←hd]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.mul_sum]
      have hh : (∑ c,(r i u c:ℝ))=(e i:ℝ) := by exact_mod_cast (hr i).1 u
      rw [hh]
    exact_mod_cast h
  · have hh : (t u c:ℝ)=0 := by
      rw [←ht]
      simp [(fun i => (hr i).2.1 u c h)]
    exact_mod_cast hh
  · have hh : (t u c:ℝ)+(t v c:ℝ)≤(d:ℝ) := by
      rw [←ht,←ht,←Finset.sum_add_distrib,←hd]
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_add]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact_mod_cast (hr i).2.2 u v h c
    exact_mod_cast hh

private theorem good_sum {k : ℕ} {A : Host k} {ι : Type} [Fintype ι]
    (e m : ι→ℕ) (r : ι → Counts A) (hr : ∀ i,good A (e i) (r i)) :
    good A (∑ i,m i*e i) (fun u c => ∑ i,m i*r i u c) :=
  good_mix e r (fun i => (m i:ℝ)) (fun _ => Nat.cast_nonneg _) hr _ _
    (by simp [Nat.cast_sum,Nat.cast_mul]) (by intros; simp [Nat.cast_sum,Nat.cast_mul])

private theorem rounded {k : ℕ} {A : Host k} {ι : Type} [Fintype ι] (e : ι→ℕ) (r : ι → Counts A)
    (a : ι→ℝ) (ha : ∀ i, 0≤a i) (hr : ∀ i,good A (e i) (r i)) (d : ℕ) (t : Counts A)
    (hD : (∑ i,a i*(e i:ℝ))=(d:ℝ)) (hT : ∀ u c,(∑ i,a i*(r i u c:ℝ))=(t u c:ℝ)) :
    ∃ (e₀ : ℕ) (r₀ : Counts A) (m : ι→ℕ),
      e₀ ≤ ∑ i,e i ∧ good A e₀ r₀ ∧ e₀+(∑ i,m i*e i)=d ∧
        ∀ u c,r₀ u c+(∑ i,m i*r i u c)=t u c := by
  let m (i : ι) := ⌊a i⌋₊
  let b (i : ι) := a i-(m i:ℝ)
  have hb (i : ι) : 0≤b i ∧ b i≤1 := by
    dsimp [b,m]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (ha i)),by linarith [Nat.lt_floor_add_one (a i)]⟩
  have balance (u : ι→ℕ) (q : ℕ) (h : (∑ i,a i*(u i:ℝ))=(q:ℝ)) :
      (∑ i,m i*u i) ≤ q ∧
        (∑ i,b i*(u i:ℝ))=(((q-(∑ i,m i*u i)):ℕ):ℝ) := by
    have h₀ : (∑ i,(m i:ℝ)*(u i:ℝ))≤(q:ℝ) := by
      rw [←h]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.floor_le (ha i)) (Nat.cast_nonneg _))
    have h₁ : (∑ i,m i*u i)≤q := by exact_mod_cast h₀
    refine ⟨h₁,?_⟩
    simp only [b,sub_mul,Finset.sum_sub_distrib,h,Nat.cast_sub h₁,Nat.cast_sum,Nat.cast_mul]
  let e₀ := d-(∑ i,m i*e i)
  let r₀ (u : Fin A.1) (c : Fin 3) := t u c-(∑ i,m i*r i u c)
  have he₀ := (balance e d hD).2
  have hB : e₀≤∑ i,e i := by
    have hh : (e₀:ℝ)≤∑ i,(e i:ℝ) := by
      change (((d-(∑ i,m i*e i)):ℕ):ℝ)≤_
      rw [←he₀]
      apply Finset.sum_le_sum
      intro i _
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hb i).2 (Nat.cast_nonneg (e i) : (0:ℝ)≤e i))
    exact_mod_cast hh
  refine ⟨e₀,r₀,m,hB,good_mix e r b (fun i => (hb i).1) hr _ _ he₀
    (fun u c => (balance _ _ (hT u c)).2),Nat.sub_add_cancel (balance e d hD).1,?_⟩
  exact fun u c => Nat.sub_add_cancel (balance _ _ (hT u c)).1

private theorem positive_pieces {k : ℕ} {A : Host k} {ι : Type} [Fintype ι] (e m : ι→ℕ) (r : ι → Counts A)
    (e₀ : ℕ) (r₀ : Counts A) (B d : ℕ) (t : Counts A)
    (hE : ∀ i,0 < e i ∧ e i≤B ∧ good A (e i) (r i)) (h0 : e₀≤B ∧ good A e₀ r₀)
    (hD : e₀+(∑ i,m i*e i)=d) (hT : ∀ u c,r₀ u c+(∑ i,m i*r i u c)=t u c) :
    ∃ s : ℕ, s ≤ Fintype.card ι+1 ∧
      ∃ (E M : Fin s→ℕ) (R : Fin s → Counts A),
        (∀ i,0 < M i ∧ 0 < E i ∧ E i≤B ∧ good A (E i) (R i)) ∧
        (∑ i,M i*E i)=d ∧ ∀ u c,(∑ i,M i*R i u c)=t u c := by
  classical
  let E : Option ι→ℕ := fun j => j.elim e₀ e
  let R : Option ι → Counts A := fun j => j.elim r₀ r
  let M : Option ι→ℕ := fun j => j.elim (if 0 < e₀ then 1 else 0) m
  let S : Finset (Option ι) := Finset.univ.filter (fun i => 0 < M i)
  let g : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have sm {j : Option ι} : j∈S ↔ 0 < M j := by simp [S]
  have hs : S.card≤Fintype.card ι+1 := by simpa using Finset.card_le_univ S
  have sum_good (F : Option ι→ℕ) (hF : ∀ j, M j=0 → F j=0) :
      (∑ i : Fin S.card,F (g i).val)=∑ j,F j := by
    calc
      _ = ∑ j : S,F j.val := Fintype.sum_equiv g _ _ (fun _ => rfl)
      _ = ∑ j∈S,F j := Finset.sum_coe_sort _ _
      _ = _ := by
        unfold S
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 < M i
        · rw [if_pos hi]
        · rw [if_neg hi,hF _ (by omega)]
  have hD0 : M none*E none=e₀ := by
    by_cases h : 0 < e₀
    · simp [M,E,h]
    · have h' : e₀=0 := by omega
      simp [M,E,h']
  have hT0 (u : Fin A.1) (c : Fin 3) : M none*R none u c=r₀ u c := by
    by_cases h : 0 < e₀
    · simp [M,R,h]
    · have hh : r₀ u c≤e₀ := (Finset.single_le_sum (s:=Finset.univ) (f:=r₀ u)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (h0.2.1 u).le
      have h' : r₀ u c=0 := by omega
      simp [M,R,h,h']
  refine ⟨S.card,hs,(fun i => E (g i).val),(fun i => M (g i).val),(fun i => R (g i).val),?_,?_,?_⟩
  · intro i
    have hi := sm.mp (g i).property
    refine ⟨hi,?_⟩
    cases he : (g i).val with
    | none =>
      have h : 0 < e₀ := by
        by_contra h
        simp [he,M,h] at hi
      simpa [he,E,R] using ⟨h,h0.1,h0.2⟩
    | some j => simpa [he,E,R] using hE j
  · rw [sum_good (fun j => M j*E j) (fun j h => by simp [h]),Fintype.sum_option,hD0]
    exact hD
  · intro u c
    rw [sum_good (fun j => M j*R j u c) (fun j h => by simp [h]),Fintype.sum_option,hT0]
    exact hT u c

private theorem small_sheets {k : ℕ} (A : Host k) (ho : ord A) (d : ℕ) (t : Counts A)
    (hd : 0 < d) (ht : good A d t) :
    ∃ s : ℕ, s ≤ 2*A.1+2 ∧
      ∃ (e m : Fin s→ℕ) (r : Fin s → Counts A),
        (∀ i,0 < m i ∧ 0 < e i ∧ e i≤(2*A.1+1)*4^A.1 ∧ good A (e i) (r i)) ∧
        (∑ i,m i*e i)=d ∧ ∀ u c,(∑ i,m i*r i u c)=t u c := by
  classical
  let x := scaled d t
  have hn : x∈region (matrix A) (rhs A) := (reg_norm A x).mpr (normalize_good hd ht)
  obtain ⟨ι,hi,p,w,hcard,hp,hw,hsum,hx⟩ := small_convex (matrix A) (rhs A) (matrix_norm ho)
    (fun y h => norm_box ((reg_norm A y).mp h)) hn
  letI : Fintype ι := hi
  have hp' (i : ι) : ∃ (e : ℕ) (r : Counts A), 0 < e ∧ e≤4^A.1 ∧ good A e r ∧
      ∀ u c,(r u c:ℝ)=(e:ℝ)*prob (p i) u c := by
    obtain ⟨e,he,hB,y,hy⟩ := grid_pull (hp i).2
    have hn := (reg_norm A _).mp (hp i).1
    obtain ⟨r,hr⟩ := grid_counts hn (fun j => (hy j).2)
    have hPow : 2^(2*A.1)=4^A.1 := by rw [pow_mul]; rfl
    exact ⟨e,r,he,hPow ▸ hB,good_from_prob hn hr,hr⟩
  choose e r h using hp'
  let a (i : ι) : ℝ := (d:ℝ)*w i/(e i:ℝ)
  have ha (i : ι) : 0≤a i := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i).le) (Nat.cast_nonneg _)
  have hmul (i : ι) : a i*(e i:ℝ)=(d:ℝ)*w i := by
    have he : (e i:ℝ)≠0 := by exact_mod_cast (h i).1.ne'
    exact div_mul_cancel₀ _ he
  have hD : (∑ i,a i*(e i:ℝ))=(d:ℝ) := by simp only [hmul,←Finset.mul_sum,hsum,mul_one]
  have hT (u : Fin A.1) (c : Fin 3) : (∑ i,a i*(r i u c:ℝ))=(t u c:ℝ) := by
    calc
      _ = ∑ i,(d:ℝ)*(w i*prob (p i) u c) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(h i).2.2.2,←mul_assoc,hmul,mul_assoc]
      _ = (d:ℝ)*prob x u c := by rw [←Finset.mul_sum,prob_combination p w x hsum hx]
      _ = _ := scaled_prob hd ht.1 u c
  obtain ⟨e₀,r₀,m,hB,hgood,heq,hcount⟩ := rounded e r a ha (fun i => (h i).2.2.1) d t hD hT
  let B := (2*A.1+1)*4^A.1
  have hB0 : e₀≤B := calc
    _ ≤ ∑ i,e i := hB
    _ ≤ ∑ _i : ι,4^A.1 := Finset.sum_le_sum (fun i _ => (h i).2.1)
    _ = Fintype.card ι*4^A.1 := by simp
    _ ≤ B := Nat.mul_le_mul_right _ hcard
  have heBound (i : ι) : e i≤B := by
    apply (h i).2.1.trans
    have hh : 1≤2*A.1+1 := by omega
    simpa [B] using Nat.mul_le_mul_right (4^A.1) hh
  obtain ⟨s,hs,E,M,R,hE,hS,hR⟩ := positive_pieces e m r e₀ r₀ B d t
    (fun i => ⟨(h i).1,heBound i,(h i).2.2.1⟩) ⟨hB0,hgood⟩ heq hcount
  exact ⟨s,hs.trans (by omega),E,M,R,hE,hS,hR⟩

private theorem whole {k : ℕ} (A : Host k) (ho : ord A) (d : ℕ) (t : Counts A)
    (hd : 0 < d) (ht : tables A d t) :
    ∃ s : ℕ, s ≤ 2*A.1+2 ∧
      ∃ (e m : Fin s→ℕ) (r : Fin s → Counts A),
        (∀ i,0 < m i ∧ 0 < e i ∧ e i≤(2*A.1+1)*4^A.1 ∧ tables A (e i) (r i)) ∧
        (∑ i,m i*e i)=d ∧ (∀ u c,(∑ i,m i*r i u c)=t u c) ∧
        ∀ B : Host k, ord B → ¬ports B d (fun j => t (A.2.2.2 j) 1) →
          ∃ i, ¬ports B (e i) (fun j => r i (A.2.2.2 j) 1) := by
  classical
  obtain ⟨s,hs,e,m,r,he,hD,hT⟩ := small_sheets A ho d t hd ((good_tables _ _ _).mpr ht)
  refine ⟨s,hs,e,m,r,fun i => ⟨(he i).1,(he i).2.1,(he i).2.2.1,(good_tables _ _ _).mp (he i).2.2.2⟩,
    hD,hT,?_⟩
  intro B _ hB
  by_contra! h
  have hp (i : Fin s) := h i
  choose g hg hPort using hp
  let T : Counts B := fun u c => ∑ i,m i*g i u c
  have hG : good B (∑ i,m i*e i) T := good_sum e m g (fun i => (good_tables _ _ _).mpr (hg i))
  rw [hD] at hG
  apply hB
  refine ⟨T,(good_tables _ _ _).mp hG,fun j => ?_⟩
  dsimp only [T]
  simpa only [hPort] using hT (A.2.2.2 j) 1

end PEqualNP.Outside.L_lib_2315_aux

theorem PEqualNP.Outside.L_lib_2315 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let Host := (N : Nat) × ((Fin N → Fin N → Prop) × (Fin N → Fin 3 → Prop) × (Fin k → Fin N))
  let ordered := fun (H : Host) => ∀ u v, H.2.1 u v → u.val < v.val
  let tables := fun (H : Host) (d : Nat) (t : Fin H.1 → Fin 3 → Nat) =>
    ∃ (π : Fin H.1 → Fin H.1 → Equiv.Perm (Fin d)) (f : Fin H.1 → Fin d → Fin 3),
      (∀ u j, H.2.2.1 u (f u j)) ∧
      (∀ u v, H.2.1 u v → ∀ j, f u j ≠ f v (π u v j)) ∧
      ∀ u c, (Finset.univ.filter (fun j => f u j = c)).card = t u c
  let ports := fun (H : Host) (d : Nat) (x : Fin k → Nat) =>
    ∃ t, tables H d t ∧ ∀ i, t (H.2.2.2 i) 1 = x i
  ∀ (A : Host), ordered A → ∀ (d : Nat) (t : Fin A.1 → Fin 3 → Nat),
    0 < d → tables A d t →
    ∃ s : Nat, s ≤ 2*A.1+2 ∧
      ∃ (e m : Fin s → Nat) (h : Fin s → Fin A.1 → Fin 3 → Nat),
        (∀ i, 0 < m i ∧ 0 < e i ∧ e i ≤ (2*A.1+1)*4^A.1 ∧ tables A (e i) (h i)) ∧
        (∑ i, m i * e i) = d ∧
        (∀ u c, (∑ i, m i * h i u c) = t u c) ∧
        ∀ B : Host, ordered B → ¬ ports B d (fun j => t (A.2.2.2 j) 1) →
          ∃ i, ¬ ports B (e i) (fun j => h i (A.2.2.2 j) 1) := by
  dsimp only
  intro k
  exact L_lib_2315_aux.whole (k:=k)
