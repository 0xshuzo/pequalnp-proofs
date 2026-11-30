import PEqualNP.Outside.L_meta_10006

namespace PEqualNP.Outside.OrderedRepeat
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V]

/-- A nonnegative recurrence with strictly earlier dependencies preserves the
sign of its constant input at every coordinate. -/
theorem recurrence (T : V → V → ℚ) (ord : V → Nat)
    (pos : ∀ i j, 0 ≤ T i j) (prior : ∀ i j, T i j ≠ 0 → ord j < ord i)
    (x : V → ℚ) (a : ℚ) (nz : 0 ≤ a) (rec : ∀ i, x i = a + ∑ j, T i j * x j) :
    ∀ i, 0 ≤ x i := by
  have step (n : Nat) : ∀ i, ord i = n → 0 ≤ x i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hn
      rw [rec i]
      apply add_nonneg nz
      apply Finset.sum_nonneg
      intro j _
      by_cases e : T i j = 0
      · simp [e]
      · exact mul_nonneg (pos i j) (ih (ord j) (hn ▸ prior i j e) j rfl)
  exact fun i => step (ord i) i rfl

theorem injectZero (T : V → V → ℚ) (ord : V → Nat) (w x : V → ℚ) (a : ℚ)
    (pos : ∀ i j, 0 ≤ T i j) (prior : ∀ i j, T i j ≠ 0 → ord j < ord i)
    (weight : ∀ j, 0 ≤ w j)
    (balance : a + ∑ j, w j * x j = 0)
    (rec : ∀ i, x i = a + ∑ j, T i j * x j) : x = 0 := by
  have negrec (i : V) : -x i = -a + ∑ j, T i j * (-x j) := by
    simp only [mul_neg,Finset.sum_neg_distrib]
    linear_combination -(rec i)
  have ha : a=0 := by
    by_cases le : 0 ≤ a
    · have p := recurrence T ord pos prior x a le rec
      have sumNonneg : 0 ≤ ∑ j, w j * x j := Finset.sum_nonneg fun j _ => mul_nonneg (weight j) (p j)
      linarith
    · have p := recurrence T ord pos prior (fun j => -x j) (-a) (by linarith) negrec
      have sumNonpos : (∑ j, w j * x j) ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (weight j) (by have := p j; linarith)
      linarith
  have p := recurrence T ord pos prior x a (by rw [ha]) rec
  have n := recurrence T ord pos prior (fun j => -x j) (-a) (by simp [ha]) negrec
  funext i
  change x i = 0
  have := p i
  have := n i
  linarith

end PEqualNP.Outside.OrderedRepeat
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

abbrev Mat := Matrix V V ℚ
def incidence (l p : V) : ℚ := if matrix p l then 1 else 0
theorem invEntry (l p : V) : U ℚ l p = (1-5*incidence l p)/25 := by
  cases eq : matrix p l <;> norm_num [U,PEqualNP.Outside.L_meta_10006.code,incidence,eq]

theorem orderedFull (X : Mat) (nonneg : ∀ p j, 0 ≤ X p j) (ord : V → Nat)
    (earlier : ∀ p i j, matrix p i = true → X p j ≠ 0 → ord j < ord i) :
    (N ℚ+X).rank=31 := by
  classical
  let T : V → V → ℚ := fun i j => ∑ p, incidence i p * X p j / 5
  let w : V → ℚ := fun j => ∑ p, X p j / 25
  have tpos (i j : V) : 0 ≤ T i j := Finset.sum_nonneg (fun p _ => by
    have ip : 0 ≤ incidence i p := by unfold incidence; split <;> norm_num
    exact div_nonneg (mul_nonneg ip (nonneg p j)) (by norm_num))
  have past (i j : V) (h : T i j ≠ 0) : ord j < ord i := by
    by_contra hn
    apply h
    apply Finset.sum_eq_zero
    intro p _
    by_cases b : matrix p i = true
    · have z : X p j=0 := by by_contra e; exact hn (earlier p i j b e)
      simp [z]
    · simp [incidence,b]
  have wpos (j : V) : 0 ≤ w j :=
    Finset.sum_nonneg fun p _ => div_nonneg (nonneg p j) (by norm_num)
  have entries (i j : V) : (U ℚ * X) i j = w j - T i j := by
    change (∑ p, U ℚ i p * X p j) = (∑ p, X p j / 25) - ∑ p, incidence i p * X p j / 5
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [invEntry]
    ring
  have small : LinearMap.ker (N ℚ+X).mulVecLin = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    change (N ℚ+X).mulVecLin x = 0 at hx
    have ident : U ℚ * (N ℚ + X) = 1 + U ℚ * X := by
      rw [Matrix.mul_add,inverse (F:=ℚ) (by norm_num)]
    have rel := congrArg (fun M : Mat => M.mulVecLin x) ident
    simp only [Matrix.mulVecLin_mul,LinearMap.comp_apply,hx,map_zero] at rel
    have zero : x + (U ℚ * X).mulVecLin x = 0 := by simpa using rel.symm
    let a : ℚ := -(∑ j, w j*x j)
    apply PEqualNP.Outside.OrderedRepeat.injectZero T ord w x a tpos past wpos (by simp [a])
    intro i
    have e := congrFun zero i
    change x i + ∑ j, (U ℚ * X) i j * x j = 0 at e
    simp only [entries,sub_mul,Finset.sum_sub_distrib] at e
    dsimp [a]
    linarith
  have dim := (N ℚ+X).mulVecLin.finrank_range_add_finrank_ker
  rw [small] at dim
  simpa [Matrix.rank,Module.finrank_pi] using dim


theorem rowReduction (P : Finset V) (S : Mat) :
    ((fun i j => if i ∈ P then S i j else 0) : Mat).rank ≤ P.card := by
  classical
  let A : Matrix V (↥P) ℚ := fun i z => if i = z.val then 1 else 0
  let B : Matrix (↥P) V ℚ := fun z j => S z.val j
  have eqn : A*B = ((fun i j => if i ∈ P then S i j else 0) : Mat) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ P
    · let z : ↥P := ⟨i,hi⟩
      rw [Finset.sum_eq_single z]
      · simp [A,B,z,hi]
      · intro b _ ne
        have h : i ≠ b.val := fun h => ne (Subtype.ext h.symm)
        simp [A,h]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro b _
        have h : i ≠ b.val := fun h => hi (h.symm ▸ b.property)
        simp [A,h]
  rw [←eqn]
  simpa using factorRank A B

theorem orderedCut {k : ℕ} (R : Fin k → Box) (P Q : Finset V)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (ord : V → ℕ)
    (earlier : ∀ p i j, p ∉ P → j ∉ Q → matrix p i = true →
      extra matrix R p j ≠ 0 → ord j < ord i) :
    31 ≤ k + P.card + Q.card := by
  classical
  let e := extra matrix R
  let X : Mat := fun i j => if i ∈ P ∨ j ∈ Q then 0 else (e i j:ℚ)
  let Y : Mat := fun i j => if i ∈ P then -(e i j:ℚ) else 0
  let Z : Mat := fun i j => if j ∈ Q then (if i ∈ P then 0 else -(e i j:ℚ)) else 0
  have full := orderedFull X (fun i j => by dsimp [X]; split <;> positivity) ord (by
    intro p i j hp hn
    by_cases a : p ∈ P
    · simp [X,a] at hn
    by_cases b : j ∈ Q
    · simp [X,b] at hn
    exact earlier p i j a b hp (by intro h; simp [X,e,h,a,b] at hn))
  have identity (i j : V) : N ℚ i j + (e i j:ℚ) = covered ℚ R i j := by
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
  have decomp : covered ℚ R + Y + Z = N ℚ + X := by
    ext i j
    simp only [Matrix.add_apply]
    rw [←identity]
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ Q <;> simp [X,Y,Z,hi,hj]
  have costY : Y.rank ≤ P.card := rowReduction P (fun i j => -(e i j:ℚ))
  have costZ : Z.rank ≤ Q.card := by
    rw [← Matrix.rank_transpose Z]
    exact rowReduction Q (fun j i => if i ∈ P then 0 else -(e i j:ℚ))
  have kk := coverRank (F:=ℚ) R
  have ab := addRank (covered ℚ R) Y
  have abc := addRank (covered ℚ R + Y) Z
  rw [decomp,full] at abc
  omega
end ModularSlots
