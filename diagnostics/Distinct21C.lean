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
namespace SlotMass
open Finset
open scoped BigOperators
variable {F : Type} [Fintype F] [DecidableEq F]

/-- Each copy of a duplicate flag either lies outside a slot or pays
the slot one of its 1+excess occurrences. -/
theorem count {k : ℕ} (e : F → ℕ) (hit : Fin k → F → Prop)
    [∀ t x, Decidable (hit t x)]
    (account : ∀ x, e x ≠ 0 → e x+1 = (univ.filter fun t => hit t x).card)
    (charge : ∀ t, 31 ≤ k+(univ.filter fun x => e x≠0 ∧ ¬hit t x).card)
    (positive : 0 < k) (budget : k ≤ 17) :
    (∑ x, e x)+238 ≤ 16*(univ.filter fun x => e x≠0).card := by
  classical
  let D := univ.filter fun x => e x≠0
  let inside (t : Fin k) := D.filter (hit t)
  have piece (t : Fin k) : (inside t).card + (univ.filter fun x => e x≠0 ∧ ¬hit t x).card = D.card := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (p := hit t)
    simpa [inside,D,Finset.filter_filter] using h
  have bound (t : Fin k) : (inside t).card + 14 ≤ D.card := by
    have := charge t
    have := piece t
    omega
  have subamount : (∑ x ∈ D, e x) = ∑ x, e x := by
    apply Finset.sum_subset (Finset.subset_univ D)
    intro x _ hx
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
  have total : ∑ t, (inside t).card = (∑ x, e x)+D.card := by
    simp only [inside, Finset.card_filter, Finset.sum_comm (s := (univ : Finset (Fin k))) (t := D)]
    rw [← subamount]
    have ha (x : F) (hx : x ∈ D) : (∑ t : Fin k, if hit t x then 1 else 0) = e x+1 := by
      have a := account x (Finset.mem_filter.mp hx).2
      simpa only [Finset.card_filter] using a.symm
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib]
    simp
  have ht : 14 ≤ D.card := by
    have h := bound ⟨0,by omega⟩
    omega
  have sums : (∑ t, (inside t).card) ≤ k*(D.card-14) := by
    calc _ ≤ ∑ _ : Fin k, (D.card-14) :=
           Finset.sum_le_sum (fun t _ => by have h:=bound t; omega)
         _ = _ := by simp
  have lim := Nat.mul_le_mul_right (D.card-14) budget
  rw [total] at sums
  change (∑ x, e x)+238 ≤ 16*D.card
  omega
end SlotMass

namespace RowTariff
open Finset PEqualNP.Outside.L_meta_10006
open scoped BigOperators

def price (d : ℕ) := if d = 0 then 0 else 317 + 95*d - 20*(d%2)

private theorem arithmetic (d : Fin 83) :
    1000*(120*d.val^2) ≤ price d.val * ((25+d.val)^2 + 120*d.val^2) := by
  revert d
  decide +kernel

theorem localPrice (d q : ℕ) (hd : d ≤ 82) (hq : q ≤ d^2)
    (positive : 0 < (25+(d:ℝ))^2+125*(q:ℝ)-5*(d:ℝ)^2) :
    1000 * projectionLoss d q ≤ price d := by
  have ha := arithmetic ⟨d,by omega⟩
  change 1000*(120*d^2) ≤ price d * ((25+d)^2+120*d^2) at ha
  have hr : (1000:ℝ)*(120*(d:ℝ)^2) ≤ (price d:ℝ)*((25+(d:ℝ))^2+120*(d:ℝ)^2) := by
    exact_mod_cast ha
  have qd : (q:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hq
  let z := (25+(d:ℝ))^2+125*(q:ℝ)-5*(d:ℝ)^2
  have hz : 0 < z := positive
  have he : z ≤ (25+(d:ℝ))^2+120*(d:ℝ)^2 := by dsimp [z]; linarith
  change 1000*(1-(25+(d:ℝ))^2/z) ≤ _
  rw [mul_sub, mul_one, ← mul_div_assoc]
  suffices h : 1000-(price d:ℝ) ≤ 1000*(25+(d:ℝ))^2/z by linarith
  rw [le_div_iff₀ hz]
  by_cases hp : (0:ℝ) ≤ 1000-(price d:ℝ)
  · have hb := mul_le_mul_of_nonneg_left he hp
    nlinarith only [hb,hr]
  · have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hz.le
    nlinarith only [hm,sq_nonneg (25+(d:ℝ))]

private theorem squares (f : V → ℕ) : ∑ j, (f j)^2 ≤ (∑ j, f j)^2 := by
  have h (s : Finset V) : ∑ j ∈ s, (f j)^2 ≤ (∑ j ∈ s, f j)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [sum_insert ha]
      nlinarith only [ih, Nat.zero_le (f a * ∑ j ∈ s, f j)]
  exact h univ

theorem physical {k : ℕ} (R : Fin k → Box) (budget : k ≤ 17)
    (good : ∀ t, Area.Moments.EmptyRectangle matrix (R t).1 (R t).2)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (bounded : ∀ i, rowLoad matrix R i ≤ 82) :
    14000 ≤ ∑ i, price (rowLoad matrix R i) := by
  have goodT (t : Fin k) : Area.Moments.EmptyRectangle (transposeMatrix matrix) (flip R t).1 (flip R t).2 :=
    fun j hj i hi => good t i hi j hj
  have coverT (j i : V) (h : transposeMatrix matrix j i = false) :
      ∃ t, j ∈ (flip R t).1 ∧ i ∈ (flip R t).2 := by
    obtain ⟨t,hi,hj⟩ := covers i j h
    exact ⟨t,hj,hi⟩
  have onesT (j i : V) (h : transposeMatrix matrix j i = false) :
      PEqualNP.Outside.L_meta_10006.code i j = 1 := by
    change matrix i j = false at h
    simp [PEqualNP.Outside.L_meta_10006.code,h]
  obtain ⟨den,proj⟩ := row_loss_data R (fun j i => PEqualNP.Outside.L_meta_10006.code i j)
    goodT coverT row_counts onesT signedData_transpose
  have h := Finset.sum_le_sum (s := (univ : Finset V)) (fun i _ =>
    localPrice (rowLoad matrix R i) _ (bounded i) (squares _) (den i))
  rw [← Finset.mul_sum] at h
  have hk : (k:ℝ) ≤ 17 := by exact_mod_cast budget
  have answer : (14000:ℝ) ≤ ∑ i, (price (rowLoad matrix R i):ℝ) := by linarith
  exact_mod_cast answer
end RowTariff

namespace PEqualNP.Outside.L_meta_10007.Parity
open Finset
open scoped BigOperators
abbrev V := Fin 31
abbrev F := ZMod 2
def rows : Array ℕ := #[1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def N : Matrix V V F := fun p l => if (rows[p.val]!).testBit l.val then 0 else 1
def L {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix V (Fin k) F :=
  fun p t => if p ∈ (R t).1 then 1 else 0
def H {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix (Fin k) V F :=
  fun t l => if l ∈ (R t).2 then 1 else 0
def parityError {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix V V F :=
  N - L R * H R

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem orthogonal : N * N.transpose = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel

private theorem matrix_rank_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hsum : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hsum]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  omega


theorem unrestricted {k : ℕ} (R : Fin k → Finset V × Finset V) :
    31 ≤ k + (parityError R).rank := by
  have left : 31 ≤ N.rank := by
    have h := Matrix.rank_mul_le_left N N.transpose
    rw [orthogonal, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  have prod : (L R * H R).rank ≤ k := by
    calc (L R * H R).rank ≤ (L R).rank := Matrix.rank_mul_le_left _ _
         _ = Module.finrank F (LinearMap.range (L R).mulVecLin) := rfl
         _ ≤ Module.finrank F (Fin k → F) := LinearMap.finrank_range_le _
         _ = Fintype.card (Fin k) := Module.finrank_pi F
         _ = k := Fintype.card_fin k
  have split : L R * H R + parityError R = N := by unfold parityError; abel
  have sum := matrix_rank_add_le (L R * H R) (parityError R)
  rw [split] at sum
  omega

theorem seventeen (R : Fin 17 → Finset V × Finset V) : 14 ≤ (parityError R).rank := by
  have h := unrestricted R
  omega

theorem entry {k : ℕ} (R : Fin k → Finset V × Finset V) (p l : V) :
    (L R * H R) p l =
      (((univ.filter fun t => p ∈ (R t).1 ∧ l ∈ (R t).2).card : ℕ) : F) := by
  rw [Matrix.mul_apply, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  by_cases a : p ∈ (R t).1 <;> by_cases b : l ∈ (R t).2 <;> simp [L, H, a, b]

private theorem selected (A : Finset V) (i : V) (f : V → F) :
    (∑ r : ↥A, if i = r.val then f r.val else 0) = if i ∈ A then f i else 0 := by
  classical
  by_cases hi : i ∈ A
  · let r : ↥A := ⟨i, hi⟩
    rw [Finset.sum_eq_single r]
    · simp [r, hi]
    · intro b _ ne
      have diff : i ≠ b.val := by
        intro e
        exact ne (Subtype.ext e.symm)
      simp [diff]
    · simp
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro b _
    have diff : i ≠ b.val := fun e => hi (e.symm ▸ b.property)
    simp [diff]

theorem supportCover (E : Matrix V V F) (A B : Finset V)
    (h : ∀ i ∉ A, ∀ j ∉ B, E i j = 0) : E.rank ≤ A.card + B.card := by
  classical
  let P : Matrix V (↥A ⊕ ↥B) F := fun i t =>
    match t with
    | .inl a => if i = a.val then 1 else 0
    | .inr b => if i ∈ A then 0 else E i b.val
  let Q : Matrix (↥A ⊕ ↥B) V F := fun t j =>
    match t with
    | .inl a => E a.val j
    | .inr b => if j = b.val then 1 else 0
  have eq : P * Q = E := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change (∑ r : ↥A, (if i = r.val then (1 : F) else 0) * E r.val j) +
      (∑ b : ↥B, (if i ∈ A then (0 : F) else E i b.val) * (if j = b.val then 1 else 0)) = E i j
    have leq : (∑ r : ↥A, (if i = r.val then (1 : F) else 0) * E r.val j) =
        (∑ r : ↥A, if i = r.val then E r.val j else 0) := by simp only [ite_mul, one_mul, zero_mul]
    have req : (∑ b : ↥B, (if i ∈ A then (0 : F) else E i b.val) * (if j = b.val then 1 else 0)) =
        (∑ b : ↥B, if j = b.val then (if i ∈ A then 0 else E i b.val) else 0) := by
      simp only [mul_ite, mul_one, mul_zero]
    rw [leq, req, selected A i (fun a => E a j), selected B j (fun b => if i ∈ A then 0 else E i b)]
    by_cases hi : i ∈ A
    · simp [hi]
    · by_cases hj : j ∈ B
      · simp [hi, hj]
      · simp [hi, hj, h i hi j hj]
  rw [← eq]
  calc (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
       _ = Module.finrank F (LinearMap.range P.mulVecLin) := rfl
       _ ≤ Module.finrank F (↥A ⊕ ↥B → F) := LinearMap.finrank_range_le _
       _ = Fintype.card (↥A ⊕ ↥B) := Module.finrank_pi F
       _ = A.card + B.card := by simp

end PEqualNP.Outside.L_meta_10007.Parity
namespace OddRows
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators
namespace P
export PEqualNP.Outside.L_meta_10007.Parity (N F parityError L H entry unrestricted supportCover)
end P

def oddRows {k : ℕ} (R : Fin k → Box) := univ.filter (fun i => ∃ j, extra matrix R i j % 2 = 1)

private theorem exactBoard (i j : V) : P.N i j = (zeroEntry matrix i j : P.F) := by
  have eq : (PEqualNP.Outside.L_meta_10007.Parity.rows[i.val]!).testBit j.val = matrix i j := by
    fin_cases i <;> rfl
  unfold PEqualNP.Outside.L_meta_10007.Parity.N zeroEntry
  rw [eq]
  cases matrix i j <;> rfl

theorem lower {k : ℕ} (R : Fin k → Box) (budget : k≤17)
    (covers : ∀ i j, matrix i j=false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2) :
    14 ≤ (oddRows R).card := by
  classical
  have h0 (i j : V) : zeroEntry matrix i j ≤ multiplicity R i j := by
    cases b : matrix i j with
    | true => simp [zeroEntry,b]
    | false =>
      obtain ⟨t,ht,hj⟩ := covers i j b
      have hm : 0 < multiplicity R i j := Finset.card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,hj⟩⟩
      simp [zeroEntry,b]
      omega
  have outside (i : V) (hi : i ∉ oddRows R) (j : V) (_ : j ∉ (∅ : Finset V)) :
      P.parityError R i j = 0 := by
    have even : extra matrix R i j % 2 ≠ 1 := fun h =>
      hi (mem_filter.mpr ⟨mem_univ _, j, h⟩)
    have mul : extra matrix R i j = 2*(extra matrix R i j/2) := by omega
    have eq : multiplicity R i j = zeroEntry matrix i j + 2*(extra matrix R i j/2) := by
      have a := h0 i j
      unfold extra at mul ⊢
      omega
    have cast : (multiplicity R i j:P.F) = (zeroEntry matrix i j:P.F) := by
      rw [eq,Nat.cast_add,Nat.cast_mul]
      have two : ((2:ℕ):P.F)=0 := by decide
      rw [two,zero_mul,add_zero]
    change P.N i j - (P.L R*P.H R) i j = 0
    have entry := P.entry R i j
    change (P.L R*P.H R) i j = (multiplicity R i j:P.F) at entry
    rw [entry,cast,exactBoard,sub_self]
  have a := P.supportCover (P.parityError R) (oddRows R) ∅ outside
  have b := P.unrestricted R
  simp only [card_empty,add_zero] at a
  omega
end OddRows
namespace Collision21
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators

def marked {k : ℕ} (R : Fin k → Box) : Finset (V×V) :=
  univ.filter fun z => extra matrix R z.1 z.2 ≠ 0

def rowMarks {k : ℕ} (R : Fin k → Box) (i : V) := univ.filter fun j => extra matrix R i j ≠ 0

theorem mass {k : ℕ} (R : Fin k → Box) (hk : k≤17)
    (good : ∀ t, Area.Moments.EmptyRectangle matrix (R t).1 (R t).2)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2) :
    (∑ i, rowLoad matrix R i)+238 ≤ 16*(marked R).card := by
  let e (z : V×V) := extra matrix R z.1 z.2
  let hit (t : Fin k) (z : V×V) := z.1 ∈ (R t).1 ∧ z.2 ∈ (R t).2
  letI (t : Fin k) (z : V×V) : Decidable (hit t z) := inferInstanceAs (Decidable (z.1 ∈ (R t).1 ∧ z.2 ∈ (R t).2))
  have a (z : V×V) (h : e z ≠ 0) : e z+1=(univ.filter fun t => hit t z).card := by
    have blank : matrix z.1 z.2=false := by
      by_contra b
      have hz : multiplicity R z.1 z.2 = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp ht
        exact b (good t z.1 hl z.2 hr)
      exact h (by simp [e,extra,hz])
    change extra matrix R z.1 z.2 + 1 = multiplicity R z.1 z.2
    change extra matrix R z.1 z.2 ≠ 0 at h
    simp only [extra,zeroEntry,blank,Bool.false_eq_true,↓reduceIte] at h ⊢
    omega
  have x (t : Fin k) := OutsidePrice.price R (R t).1 (R t).2 (good t) covers
  have hk0 : 0 < k := by
    obtain ⟨t,_,_⟩ := covers 0 0 (by decide +kernel)
    have ht := t.isLt
    omega
  have v := SlotMass.count e hit a x hk0 hk
  change (∑ z : V×V, extra matrix R z.1 z.2)+238 ≤ _ at v
  simpa only [Fintype.sum_prod_type,rowLoad,marked,e] using v

private theorem rowBill {k : ℕ} (R : Fin k → Box) (i : V) :
    RowTariff.price (rowLoad matrix R i) + 20*(if i ∈ OddRows.oddRows R then 1 else 0)
      ≤ 317*(rowMarks R i).card + 95*rowLoad matrix R i := by
  classical
  let S := rowMarks R i
  let d := rowLoad matrix R i
  by_cases hd : d=0
  · have no : i ∉ OddRows.oddRows R := by
      intro hi
      obtain ⟨_,j,hj⟩ := Finset.mem_filter.mp hi
      have one := Finset.single_le_sum (f := extra matrix R i) (fun j _ => Nat.zero_le _) (mem_univ j)
      change extra matrix R i j ≤ d at one
      omega
    change RowTariff.price d + _ ≤ _ + 95*d
    simp [hd,RowTariff.price,no]
  have nonempty : S.Nonempty := by
    by_contra he
    have ez (j : V) : extra matrix R i j = 0 := by
      by_contra h
      exact he ⟨j,Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact hd (by simp [d,rowLoad,ez])
  have one := Finset.card_pos.mpr nonempty
  change RowTariff.price d + _ ≤ 317*S.card + 95*d
  by_cases ho : i ∈ OddRows.oddRows R
  · simp only [ho,if_true,mul_one,RowTariff.price,hd,if_false]
    by_cases hs : S.card=1
    · obtain ⟨_,j,hj⟩ := Finset.mem_filter.mp ho
      have jmem : j ∈ S := Finset.mem_filter.mpr ⟨mem_univ _,by omega⟩
      have seq : S={j} := Finset.eq_of_subset_of_card_le (by
        intro l hl
        by_contra hn
        have sub : {j,l} ⊆ S := by
          intro a ha
          rcases Finset.mem_insert.mp ha with eq|rest
          · simpa only [eq] using jmem
          · simpa only [Finset.mem_singleton.mp rest] using hl
        have neq : j ≠ l := by intro z; apply hn; simp [z]
        have le := Finset.card_le_card sub
        simp [neq] at le
        omega) (by simp [hs])
      have eqd : d=extra matrix R i j := by
        change ∑ l, extra matrix R i l=_
        apply Finset.sum_eq_single j
        · intro l _ hlj
          by_contra h
          have hl : l ∈ S := Finset.mem_filter.mpr ⟨mem_univ _,h⟩
          rw [seq] at hl
          exact hlj (Finset.mem_singleton.mp hl)
        · simp
      omega
    · omega
  · simp only [ho,if_false,mul_zero,add_zero,RowTariff.price,hd]
    omega

theorem distinct {k : ℕ} (R : Fin k → Box) (hk : k≤17)
    (good : ∀ t, Area.Moments.EmptyRectangle matrix (R t).1 (R t).2)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2) :
    21 ≤ (marked R).card := by
  classical
  by_contra! small
  have hm := mass R hk good covers
  have bound (i : V) : rowLoad matrix R i ≤ 82 := by
    have one := Finset.single_le_sum (f := rowLoad matrix R) (fun j _ => Nat.zero_le _) (mem_univ i)
    omega
  have tariff := RowTariff.physical R hk good covers bound
  have odds := OddRows.lower R hk covers
  have total := Finset.sum_le_sum (s := (univ : Finset V)) (fun i _ => rowBill R i)
  have marks : (∑ i, (rowMarks R i).card) = (marked R).card := by
    simp only [marked,rowMarks,Finset.card_filter,Fintype.sum_prod_type]
  have ones : (∑ i : V, if i ∈ OddRows.oddRows R then 1 else 0) = (OddRows.oddRows R).card := by
    simp
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,marks,ones] at total
  omega
end Collision21
