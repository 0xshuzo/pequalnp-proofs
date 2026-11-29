import PEqualNP.Outside.L_meta_10006

namespace LegalUpdate
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A nonnegative perturbation supported on a constant positive rectangle
of the inverse cannot destroy invertibility. -/
theorem trivial (U N X : Matrix V V ℚ) (left : U*N=1)
    (P Q : Finset V) (blank : ∀ p ∈ P, ∀ l ∈ Q, U l p = 1/25)
    (pos : ∀ p l, 0 ≤ X p l)
    (row : ∀ p, p ∉ P → ∀ l, X p l = 0)
    (col : ∀ l, l ∉ Q → ∀ p, X p l = 0)
    (v : V → ℚ) (hz : (N+X).mulVecLin v = 0) : v=0 := by
  classical
  let y := X.mulVecLin v
  have hx : N.mulVecLin v + y = 0 := by simpa [y] using hz
  have ident : U.mulVecLin (N.mulVecLin v) = v := by
    have hl := congrArg (fun M : Matrix V V ℚ => M.mulVecLin v) left
    simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one,
      LinearMap.id_apply] using hl
  have rel := congrArg (fun z => U.mulVecLin z) hx
  simp only [map_add, map_zero, ident] at rel
  have outside (p : V) (hp : p ∉ P) : y p = 0 := by
    change ∑ l, X p l*v l = 0
    simp [row p hp]
  let c := -(1/25 : ℚ) * ∑ p, y p
  have const (l : V) (hl : l ∈ Q) : v l = c := by
    have eq := congrFun rel l
    change v l + (∑ p, U l p*y p) = 0 at eq
    have inner : (∑ p, U l p*y p) = (1/25 : ℚ)*∑ p, y p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p ∈ P
      · rw [blank p h l hl]
      · simp [outside p h]
    rw [inner] at eq
    dsimp [c]
    linarith
  have yy (p : V) : y p = (∑ l, X p l)*c := by
    change (∑ l, X p l*v l) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ∈ Q
    · rw [const l hl]
    · simp [col l hl]
  have sy : (∑ p, y p) = (∑ p, ∑ l, X p l)*c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun p _ => yy p)
  have sc : c = -(1/25 : ℚ)*(∑ p, ∑ l, X p l)*c := by
    calc c = -(1/25 : ℚ)*∑ p, y p := rfl
         _ = _ := by rw [sy]; ring
  have ht : 0 ≤ ∑ p, ∑ l, X p l :=
    Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun l _ => pos p l))
  have factor : ((1:ℚ) + (∑ p, ∑ l, X p l)/25)*c = 0 := by nlinarith only [sc]
  have hc : c = 0 := (mul_eq_zero.mp factor).resolve_left (by linarith)
  have hy : y = 0 := by funext p; simp [yy p,hc]
  simpa [hy] using rel

theorem full (U N X : Matrix V V ℚ) (left : U*N=1)
    (P Q : Finset V) (blank : ∀ p ∈ P, ∀ l ∈ Q, U l p = 1/25)
    (pos : ∀ p l, 0 ≤ X p l)
    (row : ∀ p, p ∉ P → ∀ l, X p l = 0)
    (col : ∀ l, l ∉ Q → ∀ p, X p l = 0) :
    (N+X).rank = Fintype.card V := by
  have ker : LinearMap.ker (N+X).mulVecLin = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    exact trivial U N X left P Q blank pos row col x hx
  have h := (N+X).mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at h
  simpa [Matrix.rank,Module.finrank_pi] using h
end LegalUpdate
namespace OutsidePrice
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators
abbrev NatGrid := V → V → ℕ
def N : Matrix V V ℚ := fun i j => (zeroEntry matrix i j : ℚ)
def U : Matrix V V ℚ := fun j i => (code i j : ℚ)/25
private theorem inverse : U*N=1 := by
  ext j l
  have h := column_table l j
  change ∑ i ∈ univ.filter (fun i => matrix i l = false), code i j = _ at h
  rw [Finset.sum_filter] at h
  have hh : (∑ i, if matrix i l = false then (code i j : ℚ) else 0) =
      (if j=l then 25 else 0 : ℚ) := by exact_mod_cast h
  rw [Matrix.mul_apply]
  have he : (∑ i, U j i*N i l) = (∑ i, if matrix i l=false then (code i j:ℚ) else 0)/25 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    cases v : matrix i l <;> simp [U,N,zeroEntry,v]
  rw [he,hh]
  by_cases e : j=l <;> simp [e,Matrix.one_apply]
private theorem factorRank {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℚ) (B : Matrix J K ℚ) : (A*B).rank ≤ Fintype.card J := by
  calc (A*B).rank ≤ A.rank := Matrix.rank_mul_le_left _ _
       _ = Module.finrank ℚ (LinearMap.range A.mulVecLin) := rfl
       _ ≤ Module.finrank ℚ (J → ℚ) := LinearMap.finrank_range_le _
       _ = Fintype.card J := Module.finrank_pi ℚ
private theorem addRank (A B : Matrix V V ℚ) : (A+B).rank ≤ A.rank+B.rank := by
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
def outside (e : NatGrid) (P Q : Finset V) : Finset (V×V) :=
  univ.filter (fun z => e z.1 z.2 ≠ 0 ∧ ¬(z.1 ∈ P ∧ z.2 ∈ Q))
def covered {k : ℕ} (R : Fin k → Box) : Matrix V V ℚ := fun i j => multiplicity R i j
private theorem coverRank {k : ℕ} (R : Fin k → Box) : (covered R).rank ≤ k := by
  let A : Matrix V (Fin k) ℚ := fun i t => if i ∈ (R t).1 then 1 else 0
  let B : Matrix (Fin k) V ℚ := fun t j => if j ∈ (R t).2 then 1 else 0
  have ha : A*B=covered R := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ t, A i t*B t j = (((univ.filter fun t => i ∈ (R t).1 ∧ j ∈ (R t).2).card:ℕ):ℚ)
    rw [card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : i ∈ (R t).1 <;> by_cases g : j ∈ (R t).2 <;> simp [A,B,h,g]
  rw [← ha]
  simpa using factorRank A B
theorem price {k : ℕ} (R : Fin k → Box) (P Q : Finset V)
    (legal : ∀ i ∈ P, ∀ j ∈ Q, matrix i j = false)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2) :
    31 ≤ k + (outside (extra matrix R) P Q).card := by
  classical
  let e := extra matrix R
  let D := outside e P Q
  let X : Matrix V V ℚ := fun i j => if i ∈ P ∧ j ∈ Q then (e i j:ℚ) else 0
  let A : Matrix V (↥D) ℚ := fun i z => if i=z.val.1 then 1 else 0
  let B : Matrix (↥D) V ℚ := fun z j => if z.val.2=j then -(e z.val.1 j:ℚ) else 0
  have xfull := LegalUpdate.full U N X inverse P Q (fun i hi j hj => by
    simp [U,PEqualNP.Outside.L_meta_10006.code,legal i hi j hj]) (fun i j => by dsimp [X]; split <;> positivity)
    (fun i h j => by simp [X,h]) (fun j h i => by simp [X,h])
  have identity (i j : V) : N i j + (e i j:ℚ) = covered R i j := by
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
  have cancel : covered R + A*B = N+X := by
    ext i j
    have hi := identity i j
    simp only [Matrix.add_apply, Matrix.mul_apply]
    by_cases hd : (i,j) ∈ D
    · let z : ↥D := ⟨(i,j),hd⟩
      have ho := (Finset.mem_filter.mp hd).2.2
      rw [Finset.sum_eq_single z]
      · simp [A,B,z,X,ho]
        linarith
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
      · have ez : e i j=0 := by
          by_contra hh
          exact hd (Finset.mem_filter.mpr ⟨mem_univ _,hh,g⟩)
        simpa [X,g,ez] using hi.symm
  have h := addRank (covered R) (A*B)
  rw [cancel,xfull,Fintype.card_fin] at h
  have aa := factorRank A B
  simp only [Fintype.card_coe] at aa
  have kk := coverRank R
  change 31 ≤ k+D.card
  omega
end OutsidePrice
