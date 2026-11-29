import PEqualNP.Outside.L_meta_10006

namespace ResidueKernel
open Finset LinearMap Module
open scoped BigOperators
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V]
variable (U N X : Matrix V V F) (left : U*N=1)
  (P Q : Finset V) (a : F) (blank : ∀ p ∈ P, ∀ l ∈ Q, U l p = a)
  (row : ∀ p, p ∉ P → ∀ l, X p l = 0)
  (col : ∀ l, l ∉ Q → ∀ p, X p l = 0)

def totalMap (X : Matrix V V F) : (V → F) →ₗ[F] F where
  toFun v := ∑ p, (X.mulVecLin v) p
  map_add' x y := by
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,smul_eq_mul]

include left blank row col in
theorem equation (v : V → F) (hz : (N+X).mulVecLin v=0) :
    (1 + a*(∑ p, ∑ l, X p l)) * totalMap X v = 0 ∧
    (totalMap X v=0 → v=0) := by
  classical
  let y := X.mulVecLin v
  have s : N.mulVecLin v + y = 0 := by simpa [y] using hz
  have ident : U.mulVecLin (N.mulVecLin v) = v := by
    have h := congrArg (fun M : Matrix V V F => M.mulVecLin v) left
    simpa only [Matrix.mulVecLin_mul, comp_apply, Matrix.mulVecLin_one,id_apply] using h
  have rel := congrArg (fun w => U.mulVecLin w) s
  simp only [map_add,map_zero,ident] at rel
  have outside (p : V) (hp : p ∉ P) : y p=0 := by
    change ∑ l, X p l*v l=0
    simp [row p hp]
  have fixed (l : V) (hl : l ∈ Q) : v l = -a * totalMap X v := by
    have e := congrFun rel l
    change v l + (∑ p, U l p*y p) = 0 at e
    have h : (∑ p, U l p*y p) = a*(∑ p,y p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∈ P
      · rw [blank p hp l hl]
      · simp [outside p hp]
    rw [h] at e
    change v l = -a * (∑ p,y p)
    linear_combination e
  have yy (p : V) : y p = (∑ l,X p l)*(-a*totalMap X v) := by
    change (∑ l,X p l*v l)=_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l∈Q
    · rw [fixed l hl]
    · simp [col l hl]
  have sy : totalMap X v = (∑ p, ∑ l,X p l)*(-a*totalMap X v) := by
    change (∑ p,y p)=_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun p _ => yy p)
  constructor
  · linear_combination sy
  · intro h
    have zero : y=0 := by funext p; simp [yy p,h]
    simpa [zero] using rel

include left blank row col in
theorem lower : Fintype.card V ≤ (N+X).rank+1 := by
  let T := ker (N+X).mulVecLin
  let g : T →ₗ[F] F := (totalMap X).comp T.subtype
  have ker0 : ker g=⊥ := by
    apply le_antisymm _ bot_le
    intro v h
    exact Subtype.ext ((equation U N X left P Q a blank row col v.val v.property).2 h)
  have dim := g.finrank_range_add_finrank_ker
  rw [ker0] at dim
  have le := Submodule.finrank_mono (show LinearMap.range g ≤ (⊤ : Submodule F F) from le_top)
  have kt : finrank F T ≤ 1 := by
    have e : finrank F (LinearMap.range g) = finrank F T := by simpa using dim
    rw [←e]
    simpa using le
  have z := (N+X).mulVecLin.finrank_range_add_finrank_ker
  change (N+X).rank + finrank F T = finrank F (V → F) at z
  rw [Module.finrank_pi] at z
  omega

include left blank row col in
theorem full (good : 1+a*(∑ p, ∑ l, X p l) ≠ 0) : (N+X).rank=Fintype.card V := by
  have ker0 : ker (N+X).mulVecLin=⊥ := by
    apply le_antisymm _ bot_le
    intro v h
    have z := equation U N X left P Q a blank row col v h
    exact z.2 ((mul_eq_zero.mp z.1).resolve_left good)
  have z := (N+X).mulVecLin.finrank_range_add_finrank_ker
  rw [ker0] at z
  simpa [Matrix.rank,Module.finrank_pi] using z
end ResidueKernel

namespace ModularSlots
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators
variable {F : Type} [Field F] [DecidableEq F]
abbrev NatGrid := V → V → ℕ
def N (F : Type) [Field F] : Matrix V V F := fun i j => (zeroEntry matrix i j : F)
def U (F : Type) [Field F] : Matrix V V F := fun j i => (code i j : F)/25
private theorem inverse (p25 : (25:F) ≠ 0) : U F*N F=1 := by
  ext j l
  have h := column_table l j
  change ∑ i ∈ univ.filter (fun i => matrix i l = false), code i j = _ at h
  rw [Finset.sum_filter] at h
  have co := congrArg (fun x : ℤ => (x : F)) h
  push_cast at co
  have hh : (∑ i, if matrix i l = false then (code i j : F) else 0) =
      (if j=l then 25 else 0 : F) := by
    simpa only [apply_ite,Int.cast_zero,Int.cast_ofNat] using co
  rw [Matrix.mul_apply]
  have he : (∑ i, U F j i*N F i l) = (∑ i, if matrix i l=false then (code i j:F) else 0)/25 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    cases v : matrix i l <;> simp [U,N,zeroEntry,v]
  rw [he,hh]
  by_cases e : j=l <;> simp [e,Matrix.one_apply,p25]
private theorem factorRank {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J F) (B : Matrix J K F) : (A*B).rank ≤ Fintype.card J := by
  calc (A*B).rank ≤ A.rank := Matrix.rank_mul_le_left _ _
       _ = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
       _ ≤ Module.finrank F (J → F) := LinearMap.finrank_range_le _
       _ = Fintype.card J := Module.finrank_pi F
private theorem addRank (A B : Matrix V V F) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A+B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x,rfl⟩
    have eq : (A+B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [eq]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  have hu := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hm := Submodule.finrank_mono hle
  omega
def outside (F : Type) [Field F] [DecidableEq F] (e : NatGrid) (P Q : Finset V) : Finset (V×V) :=
  univ.filter (fun z => (e z.1 z.2:F) ≠ 0 ∧ ¬(z.1 ∈ P ∧ z.2 ∈ Q))
def covered (F : Type) [Field F] {k : ℕ} (R : Fin k → Box) : Matrix V V F := fun i j => multiplicity R i j
private theorem coverRank {k : ℕ} (R : Fin k → Box) : (covered F R).rank ≤ k := by
  let A : Matrix V (Fin k) F := fun i t => if i ∈ (R t).1 then 1 else 0
  let B : Matrix (Fin k) V F := fun t j => if j ∈ (R t).2 then 1 else 0
  have ha : A*B=covered F R := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ t, A i t*B t j = (((univ.filter fun t => i ∈ (R t).1 ∧ j ∈ (R t).2).card:ℕ):F)
    rw [card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : i ∈ (R t).1 <;> by_cases g : j ∈ (R t).2 <;> simp [A,B,h,g]
  rw [← ha]
  simpa using factorRank A B
theorem price (p25 : (25:F) ≠ 0) {k : ℕ} (R : Fin k → Box) (P Q : Finset V)
    (legal : ∀ i ∈ P, ∀ j ∈ Q, matrix i j = false)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2) :
    (31 ≤ k + (outside F (extra matrix R) P Q).card + 1) ∧
    ((1 : F) + (1/25)*(∑ i, ∑ j, if i∈P ∧ j∈Q then (extra matrix R i j : F) else 0) ≠ 0 →
      31 ≤ k + (outside F (extra matrix R) P Q).card) := by
  classical
  let e := extra matrix R
  let D := outside F e P Q
  let X : Matrix V V F := fun i j => if i ∈ P ∧ j ∈ Q then (e i j:F) else 0
  let A : Matrix V (↥D) F := fun i z => if i=z.val.1 then 1 else 0
  let B : Matrix (↥D) V F := fun z j => if z.val.2=j then -(e z.val.1 j:F) else 0
  have blank (i : V) (hi : i∈P) (j : V) (hj : j∈Q) : U F j i=1/25 := by
    simp [U,PEqualNP.Outside.L_meta_10006.code,legal i hi j hj]
  have row (i : V) (h : i∉P) (j : V) : X i j=0 := by simp [X,h]
  have col (j : V) (h : j∉Q) (i : V) : X i j=0 := by simp [X,h]
  have xl := ResidueKernel.lower (U F) (N F) X (inverse p25) P Q (1/25) blank row col
  have xf := ResidueKernel.full (U F) (N F) X (inverse p25) P Q (1/25) blank row col
  have identity (i j : V) : N F i j + (e i j:F) = covered F R i j := by
    have le : zeroEntry matrix i j ≤ multiplicity R i j := by
      cases h : matrix i j with
      | true => simp [zeroEntry,h]
      | false =>
        obtain ⟨t,ht,gt⟩ := covers i j h
        have hp : 0 < multiplicity R i j :=
          Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,gt⟩⟩
        simp [zeroEntry,h]
        omega
    dsimp [N,e,extra,covered]
    rw [Nat.cast_sub le]
    ring
  have cancel : covered F R + A*B = N F+X := by
    ext i j
    have hi := identity i j
    simp only [Matrix.add_apply, Matrix.mul_apply]
    by_cases hd : (i,j) ∈ D
    · let z : ↥D := ⟨(i,j),hd⟩
      have ho := (Finset.mem_filter.mp hd).2.2
      rw [Finset.sum_eq_single z]
      · simp [A,B,z,X,ho]
        linear_combination -hi
      · intro zz _ hne
        by_cases a : i=zz.val.1
        · have b : zz.val.2 ≠ j := fun b => hne (Subtype.ext (Prod.ext a.symm b))
          simp [B,b]
        · simp [A,a]
      · simp
    · have zer : ∀ z : ↥D, A i z * B z j = 0 := by
        intro z
        by_cases a : i=z.val.1
        · have b : z.val.2 ≠ j := by
            intro b
            apply hd
            have eq : z.val=(i,j) := Prod.ext a.symm b
            exact eq ▸ z.property
          simp [B,b]
        · simp [A,a]
      rw [Finset.sum_eq_zero (fun z _ => zer z),add_zero]
      by_cases g : i ∈ P ∧ j ∈ Q
      · simpa [X,g] using hi.symm
      · have ez : (e i j:F)=0 := by
          by_contra hh
          exact hd (Finset.mem_filter.mpr ⟨mem_univ _,hh,g⟩)
        simpa [X,g,ez] using hi.symm
  have h := addRank (covered F R) (A*B)
  rw [cancel] at h
  rw [Fintype.card_fin] at xl
  have aa := factorRank A B
  simp only [Fintype.card_coe] at aa
  have kk := coverRank (F := F) R
  constructor
  · change 31 ≤ k+D.card+1
    omega
  · intro nz
    have xfull := xf nz
    rw [Fintype.card_fin] at xfull
    change 31 ≤ k+D.card
    omega
end ModularSlots
