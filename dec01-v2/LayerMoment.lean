import Mathlib

namespace MatchingRectangleFloor.PairHistogram
open Finset
variable {I : Type} [Fintype I]

def cell (a b : I → Bool) (x y : Bool) : Finset I := univ.filter (fun i => a i = x ∧ b i = y)

theorem split (s : Finset I) (a : I → Bool) :
    (s.filter (fun i => a i = false)).card + (s.filter (fun i => a i = true)).card = s.card := by
  have hsplit : s.filter (fun i => ¬ a i = false) = s.filter (fun i => a i = true) := by
    ext i
    cases h : a i <;> simp [h]
  rw [← hsplit]
  exact card_filter_add_card_filter_not _

theorem row (a b : I → Bool) (x : Bool) :
    (cell a b x false).card + (cell a b x true).card = (univ.filter (fun i => a i = x)).card := by
  simpa only [cell,filter_filter] using split (univ.filter (fun i => a i = x)) b

theorem col (a b : I → Bool) (y : Bool) :
    (cell a b false y).card + (cell a b true y).card = (univ.filter (fun i => b i = y)).card := by
  simpa only [cell,filter_filter, and_comm] using split (univ.filter (fun i => b i = y)) a

theorem total (a b : I → Bool) :
    (cell a b false false).card+(cell a b false true).card+
      (cell a b true false).card+(cell a b true true).card = Fintype.card I := by
  have r := row a b false
  have s := row a b true
  have t := split (univ : Finset I) a
  rw [card_univ] at t
  omega

theorem fiber (a b : I → Bool) (x y : Bool) :
    Fintype.card {i // (a i,b i) = (x,y)} = (cell a b x y).card := by
  classical
  let e : {i // (a i,b i) = (x,y)} ≃ {i // i ∈ cell a b x y} :=
    Equiv.subtypeEquivRight (by intro i; simp [cell, Prod.mk.injEq])
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- On an actual pair of bit strings, three statistics determine its entire
orbit under simultaneous ground relabeling: both weights, plus overlap. -/
theorem equal_fibers (a b c d : I → Bool)
    (r : (univ.filter (fun i => a i = true)).card = (univ.filter (fun i => c i = true)).card)
    (s : (univ.filter (fun i => b i = true)).card = (univ.filter (fun i => d i = true)).card)
    (k : (cell a b true true).card = (cell c d true true).card) :
    ∀ z : Bool × Bool, Fintype.card {i // (a i,b i) = z} = Fintype.card {i // (c i,d i) = z} := by
  have x := row a b true
  have y := row c d true
  have u := col a b true
  have v := col c d true
  have w := total a b
  have t := total c d
  rintro ⟨i,j⟩
  rw [fiber,fiber]
  cases i <;> cases j <;> omega

end MatchingRectangleFloor.PairHistogram


namespace MatchingRectangleFloor.OrbitLaw
open Finset

/-- Two marked configurations with the same histogram differ by a relabeling
of their ground set.  A pair of subset indicators uses four marks. -/
theorem relabel {I K : Type} [Fintype I] [DecidableEq K] (a b : I → K)
    (same : ∀ k, Fintype.card {i // a i = k} = Fintype.card {i // b i = k}) :
    ∃ e : Equiv.Perm I, ∀ i, b (e i) = a i := by
  classical
  let f (k : K) : {i // a i = k} ≃ {i // b i = k} := Fintype.equivOfCardEq (same k)
  let e : Equiv.Perm I :=
    ((Equiv.sigmaFiberEquiv a).symm.trans (Equiv.sigmaCongrRight f)).trans
      (Equiv.sigmaFiberEquiv b)
  exact ⟨e,fun i => (f (a i) ⟨i,rfl⟩).property⟩

/-- Uniformly permuting a marked configuration gives the same law whenever
its mark histogram agrees. Test functions may depend on the whole board. -/
theorem orbit_law {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
    (a b : I → K) (test : (I → K) → ℚ)
    (same : ∀ k, Fintype.card {i // a i = k} = Fintype.card {i // b i = k}) :
    (∑ p : Equiv.Perm I, test (fun i => a (p i))) =
      ∑ p : Equiv.Perm I, test (fun i => b (p i)) := by
  classical
  obtain ⟨e,he⟩ := relabel a b same
  let rotate : Equiv.Perm (Equiv.Perm I) :=
    { toFun := fun p => p.trans e
      invFun := fun p => p.trans e.symm
      left_inv := by intro p; ext i; simp
      right_inv := by intro p; ext i; simp }
  let g : Equiv.Perm I → ℚ := fun p => test (fun i => b (p i))
  calc
    _ = ∑ p : Equiv.Perm I, g (rotate p) := by
      apply sum_congr rfl
      intro p _
      change test (fun i => a (p i)) = test (fun i => b (e (p i)))
      simp only [he]
    _ = _ := Equiv.sum_comp rotate g

/-- The four cardinalities of the joint binary labeling are fixed by the
two individual counts, their overlap, and the total size. -/
theorem marginals {total ar br both : ℕ} (a b : Bool → Bool → ℕ)
    (atot : a false false+a false true+a true false+a true true = total)
    (btot : b false false+b false true+b true false+b true true = total)
    (arow : a true false+a true true = ar) (brow : b true false+b true true = ar)
    (acol : a false true+a true true = br) (bcol : b false true+b true true = br)
    (aint : a true true = both) (bint : b true true = both) :
    ∀ x y, a x y = b x y := by
  intro x y
  cases x <;> cases y <;> omega

end MatchingRectangleFloor.OrbitLaw
namespace MatchingRectangleFloor.LayerOrbit
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def act (p : Equiv.Perm V) (S : Finset V) := S.map p.toEmbedding

theorem act_mem (p : Equiv.Perm V) (x : V) (S : Finset V) :
    p x∈act p S ↔ x∈S := by simp [act]

theorem act_trans (p q : Equiv.Perm V) (S : Finset V) :
    act (p.trans q) S=act q (act p S) := by simp [act,map_map]

theorem act_int (p : Equiv.Perm V) (S T : Finset V) :
    act p (S∩T)=act p S∩act p T := by
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  simp [act_mem]

theorem overlap (p : Equiv.Perm V) (S T : Finset V) :
    (act p S∩act p T).card=(S∩T).card := by rw [←act_int];simp [act]

theorem transitive {A B C D : Finset V} (ac : A.card=C.card) (bd : B.card=D.card)
    (meet : (A∩B).card=(C∩D).card) :
    ∃ p : Equiv.Perm V, act p A=C ∧ act p B=D := by
  let memB := fun (S : Finset V) (x : V) => decide (x∈S)
  have each (S : Finset V) : univ.filter (fun x => memB S x=true)=S := by ext x;simp [memB]
  have both (S T : Finset V) : PairHistogram.cell (memB S) (memB T) true true = S∩T := by
    ext x;simp [PairHistogram.cell,memB]
  have fibers := PairHistogram.equal_fibers (memB A) (memB B) (memB C) (memB D)
    (by simpa only [each] using ac) (by simpa only [each] using bd)
    (by simpa only [both] using meet)
  obtain ⟨p,hp⟩ := OrbitLaw.relabel (fun i => (memB A i,memB B i)) (fun i => (memB C i,memB D i)) fibers
  refine ⟨p,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    rw [act_mem]
    simpa [memB] using (congrArg Prod.fst (hp x)).symm
  · ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    rw [act_mem]
    simpa [memB] using (congrArg Prod.snd (hp x)).symm

def premult (q : Equiv.Perm V) : Equiv.Perm (Equiv.Perm V) where
  toFun p := q.trans p
  invFun p := q.symm.trans p
  left_inv p := by ext i;simp
  right_inv p := by ext i;simp

def postmult (q : Equiv.Perm V) : Equiv.Perm (Equiv.Perm V) where
  toFun p := p.trans q
  invFun p := p.trans q.symm
  left_inv p := by ext i;simp
  right_inv p := by ext i;simp

def matrix (g : ℕ → ℚ) (A B : Finset V) := g (A∩B).card

def moment (g : ℕ → ℚ) (A B C D : Finset V) :=
  ∑ p : Equiv.Perm V,matrix g (act p A) C * matrix g (act p B) D

theorem row_orbit (g : ℕ → ℚ) (q : Equiv.Perm V) (A B C D : Finset V) :
    moment g (act q A) (act q B) C D=moment g A B C D := by
  let f := fun p : Equiv.Perm V => matrix g (act p A) C * matrix g (act p B) D
  exact (by simpa [moment,f,premult,act_trans] using Equiv.sum_comp (premult q) f)

theorem image_orbit (g : ℕ → ℚ) (q : Equiv.Perm V) (A B C D : Finset V) :
    moment g A B (act q C) (act q D)=moment g A B C D := by
  let f := fun p : Equiv.Perm V => matrix g (act p A) (act q C)*matrix g (act p B) (act q D)
  symm
  exact (by simpa [matrix,moment,f,postmult,act_trans,overlap] using Equiv.sum_comp (postmult q) f)

end MatchingRectangleFloor.LayerOrbit

namespace MatchingRectangleFloor.Radial
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Lower incidence sums of a function on the t-subsets. -/
def VanishesDown (t : ℕ) (f : Finset V → ℚ) : Prop :=
  ∀ Z : Finset V, Z.card+1=t → (∑ y∈univ \ Z, f (insert y Z))=0

def RadialAt (t : ℕ) (A : Finset V) (f : Finset V → ℚ) : Prop :=
  ∀ S T : Finset V, S.card=t → T.card=t → (S∩A).card=(T∩A).card → f S=f T

/-- An invariant harmonic kernel column is determined by its single diagonal entry. -/
theorem null_of_diag {t : ℕ} (A : Finset V) (ha : A.card=t) (f : Finset V → ℚ)
    (rad : RadialAt t A f) (down : VanishesDown t f) (diag : f A=0) :
    ∀ S : Finset V, S.card=t → f S=0 := by
  classical
  suffices H : ∀ n (S : Finset V),S.card=t → t-(S∩A).card=n → f S=0 by
    intro S hS
    exact H _ S hS rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hs measure
    by_cases contained : S⊆A
    · have eq := eq_of_subset_of_card_le contained (by omega)
      simpa [eq] using diag
    · obtain ⟨x,hx,out⟩ := Finset.not_subset.mp contained
      let Z := S.erase x
      let D := univ \ Z
      have ne : x∉Z := by simp [Z]
      have cz : Z.card+1=t := by dsimp [Z];rw [card_erase_of_mem hx];have := card_pos.mpr ⟨x,hx⟩; omega
      have iz : Z∩A=S∩A := by
        ext y
        by_cases hy : y=x
        · subst y;simp [Z,out]
        · simp [Z,hy]
      have val (y : V) (hy : y∈D) : f (insert y Z) = if y∈A then 0 else f S := by
        have zn : y∉Z := (mem_sdiff.mp hy).2
        have id : (insert y Z).card=t := by rw [card_insert_of_notMem zn];exact cz
        split
        next inside =>
          have il : insert y Z ∩ A = insert y (Z∩A) := by ext i;simp [inside,or_and_right,and_comm]
          have ni : y∉Z∩A := fun e => zn (mem_inter.mp e).1
          have smaller : t-((insert y Z)∩A).card < n := by
            rw [il,card_insert_of_notMem ni,iz]
            have sub : (S∩A).card ≤ Z.card := by rw [←iz];exact card_le_card inter_subset_left
            omega
          exact ih _ smaller _ id rfl
        next outside =>
          apply rad _ _ id hs
          have il : insert y Z ∩ A = Z∩A := by ext i;by_cases e : i=y <;> simp [e,outside]
          rw [il,iz]
      have sum := down Z cz
      change (∑ y∈D,f (insert y Z))=0 at sum
      have form : (∑ y∈D,f (insert y Z)) = ((D.filter fun y => y∉A).card : ℚ)*(f S) := by
        calc
          _ = ∑ y∈D, if y∈A then 0 else f S := sum_congr rfl val
          _ = ∑ _y∈D.filter (fun y => y∉A),f S := by rw [sum_filter];simp
          _ = _ := by simp [nsmul_eq_mul]
      have xx : x∈D.filter (fun y => y∉A) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ne⟩,out⟩
      rw [form] at sum
      exact (mul_eq_zero.mp sum).resolve_left (by exact_mod_cast (Finset.card_ne_zero.mpr ⟨x,xx⟩))

end MatchingRectangleFloor.Radial
namespace MatchingRectangleFloor.LayerOrbit
open Finset Radial
variable {V : Type} [Fintype V] [DecidableEq V]

theorem matrix_symm (g : ℕ → ℚ) (A B : Finset V) : matrix g A B=matrix g B A := by
  simp only [matrix,inter_comm A B]
theorem matrix_diag (g : ℕ → ℚ) (A : Finset V) : matrix g A A=g A.card := by simp [matrix]
theorem act_card (p : Equiv.Perm V) (A : Finset V) : (act p A).card=A.card := by simp [act]

theorem transport_down (t : ℕ) (f : Finset V → ℚ) (hf : VanishesDown t f) (p : Equiv.Perm V) :
    VanishesDown t (fun S => f (act p S)) := by
  intro Z hz
  have h := hf (act p Z) (by rwa [act_card])
  have shift : (univ\act p Z)=(univ\Z).image p := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    simp [act_mem]
  rw [shift,sum_image (fun _ _ _ _ e => p.injective e)] at h
  simpa [act] using h

theorem proportional (g : ℕ → ℚ) {t : ℕ} (A : Finset V) (ha : A.card=t) (f : Finset V → ℚ)
    (rf : RadialAt t A f) (df : VanishesDown t f) (dk : VanishesDown t (matrix g A))
    (S : Finset V) (hs : S.card=t) :
    f S*g t = matrix g A S * f A := by
  let h := fun T => f T*g t-matrix g A T*f A
  have rh : RadialAt t A h := by
    intro X Y hx hy eq
    have eq' : (A∩X).card=(A∩Y).card := by simpa [inter_comm A] using eq
    simp [h,matrix,eq',rf X Y hx hy eq]
  have dh : VanishesDown t h := by
    intro Z hz
    simp only [h,sum_sub_distrib,←sum_mul,df Z hz,dk Z hz,zero_mul,sub_self]
  have diag : h A=0 := by simp [h,matrix_diag,ha,mul_comm]
  exact sub_eq_zero.mp (null_of_diag A ha h rh dh diag S hs)

theorem shape (g : ℕ → ℚ) {t : ℕ}
    (down : ∀ (S : Finset V),S.card=t → VanishesDown t (matrix g S))
    (A B C D : Finset V) (ha : A.card=t) (hb : B.card=t) (hc : C.card=t) (hd : D.card=t) :
    moment g A B C D*(g t)^2 =
    matrix g A B*matrix g C D * moment g A A C C := by
  have rows : RadialAt t A (fun X => moment g A X C D) := by
    intro X Y hx hy eq
    obtain ⟨p,hA,hX⟩ := transitive (A:=A) (B:=X) (C:=A) (D:=Y) rfl (hx.trans hy.symm)
      (by simpa [inter_comm A] using eq)
    simpa [hA,hX] using (row_orbit g p A X C D).symm
  have images : RadialAt t C (fun Y => moment g A A C Y) := by
    intro X Y hx hy eq
    obtain ⟨p,hC,hX⟩ := transitive (A:=C) (B:=X) (C:=C) (D:=Y) rfl (hx.trans hy.symm)
      (by simpa [inter_comm C] using eq)
    simpa [hC,hX] using (image_orbit g p A A C X).symm
  have dr : VanishesDown t (fun X => moment g A X C D) := by
    intro Z hz
    unfold moment
    rw [sum_comm]
    apply sum_eq_zero
    intro p _
    have h := transport_down t (matrix g D) (down D hd) p Z hz
    rw [←mul_sum]
    simp only [matrix_symm g _ D,h,mul_zero]
  have dc : VanishesDown t (fun X => moment g A A C X) := by
    intro Z hz
    unfold moment
    rw [sum_comm]
    apply sum_eq_zero
    intro p _
    rw [←mul_sum,down (act p A) (by rwa [act_card]) Z hz,mul_zero]
  have e := proportional g A ha _ rows dr (down A ha) B hb
  have f := proportional g C hc _ images dc (down C hc) D hd
  change moment g A B C D*g t=_ at e
  change moment g A A C D*g t=_ at f
  calc
    _ = (moment g A B C D*g t)*g t := by ring
    _ = matrix g A B*(moment g A A C D*g t) := by rw [e];ring
    _ = _ := by rw [f];ring

end MatchingRectangleFloor.LayerOrbit
