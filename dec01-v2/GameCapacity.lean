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


namespace MatchingRectangleFloor.UniformSamples
open Finset

theorem balance {P D : Type} [Fintype P] [Fintype D] [DecidableEq D]
    (f : P → D)
    (move : ∀ b c : D, ∃ e : Equiv.Perm P, ∀ p, f p=b ↔ f (e p)=c)
    (h : D → ℚ) :
    (Fintype.card D : ℚ) * ∑ p, h (f p) = (Fintype.card P : ℚ) * ∑ d,h d := by
  classical
  let cnt := fun d : D => ∑ p : P, if f p=d then (1:ℚ) else 0
  have equal (b c : D) : cnt b=cnt c := by
    obtain ⟨e,transport⟩ := move b c
    change (∑ p : P,if f p=b then (1:ℚ) else 0)=_
    calc
      _ = ∑ p : P, if f (e p)=c then (1:ℚ) else 0 := by
        apply sum_congr rfl
        intro p _
        simp only [transport]
      _ = _ := Equiv.sum_comp e (fun p => if f p=c then (1:ℚ) else 0)
  have decompose (g : D → ℚ) : (∑ p : P,g (f p))=∑ d : D,cnt d*g d := by
    simp only [cnt,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp [ite_mul]
  have total := decompose (fun _ => 1)
  simp at total
  rw [decompose]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro d _
  have eq : (Fintype.card D : ℚ)*cnt d=Fintype.card P := by
    rw [total]
    simp only [equal _ d,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,eq]


end MatchingRectangleFloor.UniformSamples

namespace MatchingRectangleFloor.Harmonic
open Finset

theorem cs {I : Type} (T : Finset I) (f : I → ℚ) :
    (∑ i∈T,f i)^2 ≤ (T.card : ℚ)*∑ i∈T,f i^2 := by
  classical
  by_cases empty : T=∅
  · simp [empty]
  let s := ∑ i∈T,f i
  let n := (T.card : ℚ)
  have hn : 0 < n := by dsimp [n];exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have zero : 0 ≤ ∑ i∈T,(n*f i-s)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have form (i) : (n*f i-s)^2=n^2*(f i)^2-(2*n*s)*f i+s^2 := by ring
  simp only [form,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at zero
  change 0 ≤ n^2*(∑ i∈T,f i^2)-(2*n*s)*s+n*s^2 at zero
  change s^2 ≤ n*_
  apply (mul_le_mul_iff_right₀ hn).mp
  nlinarith only [zero]

theorem project {I : Type} [Fintype I] [DecidableEq I] (P : I → I → ℚ)
    (symmetric : ∀ i j,P i j=P j i)
    (square : ∀ i j,(∑ k,P i k*P k j)=P i j)
    (T : Finset I) : (∑ i∈T,∑ j∈T,P i j) ≤ T.card := by
  let v := fun i => ∑ j∈T,P i j
  have cross (i j) : (∑ k,P k i*P k j)=P i j := by
    simpa only [symmetric _ i] using square i j
  have vv : (∑ i, v i^2)=∑ i∈T,v i := by
    simp only [v,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    simp only [cross]
    exact sum_congr rfl (fun x _ => symmetric x a)
  let e := fun i => if i∈T then (1:ℚ) else 0
  have rem : 0 ≤ ∑ i,(e i-v i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have ex (i : I) : (e i-v i)^2=e i^2-2*(e i*v i)+v i^2 := by ring
  have hx (i : I) : e i^2=e i := by by_cases hi : i∈T <;> simp [e,hi]
  simp only [ex,sum_add_distrib,sum_sub_distrib,←mul_sum,hx,vv] at rem
  have ee : (∑ i,e i)=(T.card : ℚ) := by simp [e]
  have ev : (∑ i,e i*v i)=∑ i∈T,v i := by simp [e,ite_mul]
  rw [ee,ev] at rem
  change (∑ i∈T,v i) ≤ T.card
  linarith

theorem rectangle {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    (P : I → I → ℚ) (g : R → I → ℚ) (d : ℚ) (dn : 0 ≤ d)
    (symmetric : ∀ i j,P i j=P j i)
    (square : ∀ i j,(∑ k,P i k*P k j)=P i j)
    (mom : ∀ i j,d*(∑ r,g r i*g r j)=(Fintype.card R : ℚ)*P i j)
    (U : Finset R) (T : Finset I) :
    d*(∑ r∈U,∑ i∈T,g r i)^2 ≤ (Fintype.card R : ℚ)*U.card*T.card := by
  classical
  let f := fun r => ∑ i∈T,g r i
  have total : d*(∑ r,f r^2)=(Fintype.card R : ℚ)*(∑ i∈T,∑ j∈T,P i j) := by
    have each (r : R) : f r^2=∑ i∈T,∑ j∈T,g r i*g r j := by
      dsimp only [f]
      rw [pow_two,sum_mul]
      exact sum_congr rfl (fun i _ => mul_sum _ _ _)
    have switch : (∑ r,f r^2)=∑ i∈T,∑ j∈T,∑ r,g r i*g r j := by
      simp only [each]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_comm)
    rw [switch]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl (fun j _ => by simpa only [mul_sum] using mom i j)
  have all : (∑ r∈U,f r^2) ≤ ∑ r,f r^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (cs U f) dn
  have h₂ := mul_le_mul_of_nonneg_left all (by positivity : 0 ≤ d*(U.card : ℚ))
  have h₃ := mul_le_mul_of_nonneg_left (project P symmetric square T) (by positivity : 0 ≤ (Fintype.card R : ℚ))
  have h₄ := mul_le_mul_of_nonneg_left (total.le.trans h₃) (by positivity : 0 ≤ (U.card : ℚ))
  change d*(∑ r∈U,f r)^2 ≤ _
  nlinarith only [h₁,h₂,h₄]

/-- Disjointness supplies the sum of physical rectangle areas after both applications of Cauchy. -/
theorem areas {L W : Type} [Fintype L] [DecidableEq L] (D N h : ℚ)
    (dn : 0 ≤ D) (nn : 0 ≤ N) (hn : 0 ≤ h)
    (fibers : L → Finset W) (mass rows : L → W → ℚ) (cols : L → ℚ)
    (nonneg : ∀ l,0 ≤ cols l) (rn : ∀ l w,0 ≤ rows l w)
    (cap : ∀ l w,w∈fibers l → D*(mass l w)^2 ≤ N*(rows l w)*(cols l))
    (number : ∀ l, ((fibers l).card : ℚ) ≤ h) :
    D*(∑ l,∑ w∈fibers l,mass l w)^2 ≤
      (Fintype.card L : ℚ)*h*N*(∑ l,(∑ w∈fibers l,rows l w)*cols l) := by
  classical
  let M := fun l => ∑ w∈fibers l,mass l w
  have localBound (l : L) : D*(M l)^2 ≤ h*N*(∑ w∈fibers l,rows l w)*cols l := by
    have cc := mul_le_mul_of_nonneg_left (cs (fibers l) (mass l)) dn
    have sqs : 0 ≤ ∑ w∈fibers l,(mass l w)^2 := sum_nonneg (fun w _ => sq_nonneg _)
    have cnt := mul_le_mul_of_nonneg_left (number l) (mul_nonneg dn sqs)
    have sm := sum_le_sum (fun w (hw : w∈fibers l) => cap l w hw)
    simp only [←mul_sum,←sum_mul] at sm
    have size := mul_le_mul_of_nonneg_left sm hn
    dsimp only [M]
    nlinarith only [cc,cnt,size]
  have cc := mul_le_mul_of_nonneg_left (cs (univ : Finset L) M) dn
  rw [card_univ] at cc
  have sm := sum_le_sum (fun l (_ : l∈(univ : Finset L)) => localBound l)
  have reg (l : L) : h*N*(∑ w∈fibers l,rows l w)*cols l = (h*N)*((∑ w∈fibers l,rows l w)*cols l) := by ring
  simp only [reg,←mul_sum] at sm
  have all := mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ (Fintype.card L : ℚ))
  change D*(∑ l,M l)^2 ≤ _
  nlinarith only [cc,all]

end MatchingRectangleFloor.Harmonic

namespace MatchingRectangleFloor.LayerOrbit
open Finset Radial
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Level (V : Type) (t : ℕ) := {S : Finset V // S.card=t}

def onLevel (t : ℕ) (p : Equiv.Perm V) : Equiv.Perm (Level V t) where
  toFun A := ⟨act p A.val,(act_card _ _).trans A.property⟩
  invFun A := ⟨act p.symm A.val,(act_card _ _).trans A.property⟩
  left_inv A := by apply Subtype.ext;simp [act,map_map]
  right_inv A := by apply Subtype.ext;simp [act,map_map]

def conv (t : ℕ) (g : ℕ → ℚ) (A B : Finset V) :=
  ∑ X : Level V t,matrix g A X.val*matrix g X.val B

theorem conv_orbit (t : ℕ) (g : ℕ → ℚ) (p : Equiv.Perm V) (A B : Finset V) :
    conv t g (act p A) (act p B)=conv t g A B := by
  let f := fun X : Level V t => matrix g (act p A) X.val*matrix g X.val (act p B)
  symm
  calc
    _ = ∑ X : Level V t, f (onLevel t p X) := by
      apply sum_congr rfl
      intro X _
      change matrix g A X.val * matrix g X.val B =
        matrix g (act p A) (act p X.val) * matrix g (act p X.val) (act p B)
      simp only [matrix,overlap]
    _ = _ := Equiv.sum_comp (onLevel t p) f

theorem full_square (t : ℕ) (g : ℕ → ℚ) (a : ℚ) (gt : g t=a) (an : a≠0)
    (down : ∀ S : Finset V,S.card=t → VanishesDown t (matrix g S))
    (norm : ∀ S : Level V t,(∑ X : Level V t,(matrix g S.val X.val)^2)=a)
    (A B : Level V t) : conv t g A.val B.val=matrix g A.val B.val := by
  have rad : RadialAt t A.val (fun X => conv t g A.val X) := by
    intro S T hs ht eq
    obtain ⟨p,hA,hS⟩ := transitive (A:=A.val) (B:=S) (C:=A.val) (D:=T) rfl (hs.trans ht.symm)
      (by simpa [inter_comm A.val] using eq)
    simpa [hA,hS] using (conv_orbit t g p A.val S).symm
  have dc : VanishesDown t (fun X => conv t g A.val X) := by
    intro Z hz
    unfold conv
    rw [sum_comm]
    apply sum_eq_zero
    intro X _
    rw [←mul_sum,down X.val X.property Z hz,mul_zero]
  have diag : conv t g A.val A.val=a := by
    simp only [conv,matrix_symm g _ A.val,←pow_two,norm A]
  have p := proportional g A.val A.property _ rad dc (down A.val A.property) B.val B.property
  change conv t g A.val B.val*g t=matrix g A.val B.val * conv t g A.val A.val at p
  rw [gt,diag] at p
  exact mul_right_cancel₀ an p

theorem diagonal_sample (t : ℕ) (g : ℕ → ℚ) (a : ℚ)
    (norm : ∀ S : Level V t,(∑ X : Level V t,(matrix g S.val X.val)^2)=a)
    (A C : Level V t) :
    (Fintype.card (Level V t) : ℚ)*moment g A.val A.val C.val C.val =
      (Fintype.card (Equiv.Perm V) : ℚ)*a := by
  let F := fun p : Equiv.Perm V => onLevel t p A
  let h := fun X : Level V t => (matrix g C.val X.val)^2
  have transport (B D : Level V t) : ∃ e : Equiv.Perm (Equiv.Perm V),∀ p,F p=B ↔ F (e p)=D := by
    obtain ⟨q,hq,_⟩ := transitive (A:=B.val) (B:=B.val) (C:=D.val) (D:=D.val)
      (B.property.trans D.property.symm) (B.property.trans D.property.symm)
      (by simp [B.property,D.property])
    have move (p : Equiv.Perm V) : F (postmult q p) = onLevel t q (F p) := Subtype.ext (act_trans _ _ _)
    have endq : onLevel t q B=D := Subtype.ext hq
    refine ⟨postmult q,fun p => ?_⟩
    rw [move,←endq,(onLevel t q).injective.eq_iff]
  have each := MatchingRectangleFloor.UniformSamples.balance F transport h
  change _*(∑ p : Equiv.Perm V,(matrix g C.val (act p A.val))^2)=_*∑ X : Level V t,(matrix g C.val X.val)^2 at each
  simpa only [moment,matrix_symm g (act _ _) C.val,←pow_two,norm C] using each

theorem exact_covariance (t : ℕ) (g : ℕ → ℚ) (a : ℚ) (gt : g t=a) (an : a≠0)
    (down : ∀ S : Finset V,S.card=t → VanishesDown t (matrix g S))
    (norm : ∀ S : Level V t,(∑ X : Level V t,(matrix g S.val X.val)^2)=a)
    (A B C D : Level V t) :
    ((Fintype.card (Level V t) : ℚ)*a)*moment g A.val B.val C.val D.val =
    (Fintype.card (Equiv.Perm V) : ℚ)*(matrix g A.val B.val*matrix g C.val D.val) := by
  have e := shape g down A.val B.val C.val D.val A.property B.property C.property D.property
  rw [gt] at e
  have diag := diagonal_sample t g a norm A C
  apply mul_right_cancel₀ an
  calc
    _ = (Fintype.card (Level V t) : ℚ)*(moment g A.val B.val C.val D.val*a^2) := by ring
    _ = (matrix g A.val B.val*matrix g C.val D.val)*((Fintype.card (Level V t) : ℚ)*moment g A.val A.val C.val C.val) := by rw [e];ring
    _ = _ := by rw [diag];ring

theorem physical_fiber (t : ℕ) (g : ℕ → ℚ) (a : ℚ) (gt : g t=a) (ap : 0<a)
    (down : ∀ S : Finset V,S.card=t → VanishesDown t (matrix g S))
    (norm : ∀ S : Level V t,(∑ X : Level V t,(matrix g S.val X.val)^2)=a)
    (U : Finset (Equiv.Perm V)) (T : Finset (Level V t × Level V t)) :
    ((Fintype.card (Level V t) : ℚ)*a) *
      (∑ p∈U,∑ x∈T,matrix g (act p x.1.val) x.2.val)^2 ≤
      (Fintype.card (Equiv.Perm V) : ℚ)*U.card*T.card := by
  let P := fun x y : Level V t × Level V t => matrix g x.1.val y.1.val * matrix g x.2.val y.2.val
  have sqP (x y : Level V t × Level V t) : (∑ z,P x z*P z y) = P x y := by
    rw [Fintype.sum_prod_type]
    have e (i j : Level V t) :
      P x (i,j)*P (i,j) y=(matrix g x.1.val i.val*matrix g i.val y.1.val)*
        (matrix g x.2.val j.val*matrix g j.val y.2.val) := by dsimp [P];ring
    simp only [e,←mul_sum,←sum_mul]
    change conv t g x.1.val y.1.val*conv t g x.2.val y.2.val = _
    rw [full_square t g a gt ap.ne' down norm, full_square t g a gt ap.ne' down norm]
  exact MatchingRectangleFloor.Harmonic.rectangle P _ _ (by positivity)
    (fun x y => by dsimp [P];rw [matrix_symm g x.1.val y.1.val,matrix_symm g x.2.val y.2.val])
    sqP (fun x y => exact_covariance t g a gt ap.ne' down norm x.1 y.1 x.2 y.2) U T

end MatchingRectangleFloor.LayerOrbit

namespace MatchingRectangleFloor.HarmonicLayers
open Finset

/-- The omitted square board has an integer radial kernel; division by
(k−t)! gives the version normalized to value 1 at overlap t. -/
def weight (k t s : ℕ) : ℤ :=
  (-1 : ℤ)^(t-s) * ((t-s).factorial : ℤ) * ((k-2*t+s).factorial : ℤ)

theorem recurrence (k t s : ℕ) (hs : s<t) :
    ((t-s : ℕ) : ℤ)*weight k t (s+1) + ((k-2*t+s+1 : ℕ) : ℤ)*weight k t s=0 := by
  have ht : t-s=(t-(s+1))+1 := by omega
  have hn : k-2*t+(s+1)=k-2*t+s+1 := by omega
  unfold weight
  rw [ht,hn,pow_succ,Nat.factorial_succ (t-(s+1)),Nat.factorial_succ (k-2*t+s)]
  push_cast
  ring

theorem choose_factorials (n r : ℕ) (h : r≤n) :
    n.choose r*r.factorial*(n-r).factorial=n.factorial := by
  exact Nat.choose_mul_factorial_mul_factorial h

theorem cancel_weight (k t s : ℕ) (ht : 2*t≤k) (hs : s≤t) :
    ((k-t).choose (t-s) : ℤ)*weight k t s =
      (-1 : ℤ)^(t-s)*((k-t).factorial : ℤ) := by
  have h : t-s≤k-t := by omega
  have e := choose_factorials (k-t) (t-s) h
  have sub : (k-t)-(t-s)=k-2*t+s := by omega
  rw [sub] at e
  have z : ((k-t).choose (t-s) : ℤ)*((t-s).factorial : ℤ)*((k-2*t+s).factorial : ℤ)=
      ((k-t).factorial : ℤ) := by exact_mod_cast e
  unfold weight
  rw [←z]
  ring

theorem middle (k : ℕ) : 2^k ≤ (k+1)*k.choose (k/2) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _j ∈ range (k+1), k.choose (k/2) := by
      apply sum_le_sum
      intro j _
      exact Nat.choose_le_middle j k
    _ = _ := by simp

/-- All finite scalar estimates required to turn the area inequality at the
middle layer into the explicit bound 2^k ≤ L (k+1)^4. -/
theorem middle_area (k L : ℕ) (a d : ℚ)
    (normal : a=(↑(k-2*(k/2)+1 : ℕ) : ℚ)/↑(k-k/2+1 : ℕ))
    (dim : d=a*(k.choose (k/2) : ℚ))
    (area : ((k+1 : ℕ) : ℚ)*((k+1-k/2 : ℕ) : ℚ)*a^2*d ≤
      (L : ℚ)*((k/2+1 : ℕ) : ℚ)^2) :
    2^k ≤ L*(k+1)^4 := by
  let m := ((k+1 : ℕ) : ℚ)
  let b := ((k/2+1 : ℕ) : ℚ)
  let q := ((k+1-k/2 : ℕ) : ℚ)
  let c := (k.choose (k/2) : ℚ)
  have bq : b ≤ q := by dsimp [b,q]; exact_mod_cast (by omega : k/2+1 ≤ k+1-k/2)
  have bm : b ≤ m := by dsimp [b,m]; exact_mod_cast (by omega : k/2+1 ≤ k+1)
  have qm : q ≤ m := by dsimp [q,m]; exact_mod_cast (by omega : k+1-k/2 ≤ k+1)
  have bp : 0 < b := by dsimp [b];positivity
  have qp : 0 < q := bp.trans_le bq
  have mp : 0 < m := bp.trans_le bm
  have qual : (k-k/2+1)=k+1-k/2 := by omega
  rw [qual] at normal
  change a=_/q at normal
  have equ := (eq_div_iff (ne_of_gt qp)).mp normal
  have aq : 1 ≤ a*q := by rw [equ];exact_mod_cast (by omega : 1≤k-2*(k/2)+1)
  have ap : 0 < a := by by_contra! h;nlinarith [mul_nonpos_of_nonpos_of_nonneg h qp.le]
  have am : 1 ≤ a*m := aq.trans (mul_le_mul_of_nonneg_left qm ap.le)
  have cp : 0 ≤ c := by dsimp [c];positivity
  have dp : 0 ≤ d := by rw [dim];exact mul_nonneg ap.le cp
  have bb : b^2 ≤ m*q := by simpa [pow_two] using mul_le_mul bm bq bp.le mp.le
  have loc : a^2*d ≤ L := by
    change m*q*a^2*d ≤ (L:ℚ)*b^2 at area
    have scaled : b^2*(a^2*d) ≤ b^2*(L:ℚ) := by
      nlinarith only [area,mul_le_mul_of_nonneg_right bb (mul_nonneg (sq_nonneg a) dp)]
    exact le_of_mul_le_mul_left scaled (sq_pos_of_pos bp)
  have cube : 1 ≤ (a*m)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr am) (by positivity : 0≤(a*m)^2+(a*m)+1)]
  have d' : d=a*c := dim
  rw [d'] at loc
  have weighted := mul_le_mul_of_nonneg_right loc (by positivity : (0:ℚ) ≤ m^3)
  have cc := mul_le_mul_of_nonneg_right cube cp
  have cL : c ≤ (L:ℚ)*m^3 := by nlinarith only [weighted,cc]
  have cen : (2:ℚ)^k ≤ m*c := by dsimp [m,c];exact_mod_cast middle k
  have H := cen.trans (mul_le_mul_of_nonneg_left cL mp.le)
  have result : (2:ℚ)^k ≤ (L:ℚ)*m^4 := by nlinarith only [H]
  dsimp [m] at result
  exact_mod_cast result

theorem alternating (t : ℕ) : (∑ i∈range (t+1),(-1 : ℤ)^(t-i)*((t+1).choose i : ℤ))=1 := by
  have e := add_pow (1 : ℤ) (-1) (t+1)
  rw [sum_range_succ] at e
  simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero _),
    one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self,Nat.cast_one,mul_one] at e
  have sign (i : ℕ) (hi : i∈range (t+1)) :
      (-1 : ℤ)^(t+1-i) = -((-1 : ℤ)^(t-i)) := by
    have := mem_range.mp hi
    rw [show t+1-i=(t-i)+1 by omega,pow_succ];ring
  have flip : (∑ i∈range (t+1),(-1 : ℤ)^(t+1-i)*((t+1).choose i : ℤ)) =
      -(∑ i∈range (t+1),(-1 : ℤ)^(t-i)*((t+1).choose i : ℤ)) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sign i hi];ring
  linarith

theorem row_mass (k t : ℕ) (ht : 2*t≤k) :
    (∑ s∈range (t+1),((t+1).choose s : ℤ)*((k-t).choose (t-s) : ℤ)*weight k t s) =
    ((k-t).factorial : ℤ) := by
  have point (s : ℕ) (hs : s∈range (t+1)) :
      ((t+1).choose s : ℤ)*((k-t).choose (t-s) : ℤ)*weight k t s =
       ((k-t).factorial : ℤ)*((-1 : ℤ)^(t-s)*((t+1).choose s : ℤ)) := by
    rw [mul_assoc,cancel_weight k t s ht (by have := mem_range.mp hs;omega)]
    ring
  rw [sum_congr rfl point,←mul_sum,alternating,mul_one]

end MatchingRectangleFloor.HarmonicLayers

namespace MatchingRectangleFloor.HarmonicLayers
open Finset
theorem hockey (b t : ℕ) : (∑ s∈range (t+1),(b+s).choose s)=(b+t+1).choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih]
    conv_rhs => rw [Nat.choose_succ_succ]
    simp [Nat.add_assoc]

/-- The squared norm of a column at an actual diagonal; all weights are integral. -/
theorem square_sum (k t : ℕ) (ht : 2*t≤k) :
    ((k-2*t+1 : ℕ) : ℚ)*(∑ s∈range (t+1),(t.choose s : ℚ)*((k-t).choose (t-s) : ℚ)*
      (weight k t s : ℚ)^2) = ((k-t+1 : ℕ) : ℚ)*((k-t).factorial : ℚ)^2 := by
  let F := ((k-t).factorial : ℚ)
  let E := ((k-2*t).factorial : ℚ)
  have term (s : ℕ) (hs : s∈range (t+1)) :
      (t.choose s : ℚ)*((k-t).choose (t-s) : ℚ)*(weight k t s : ℚ)^2 =
      F*(t.factorial : ℚ)*E*((k-2*t+s).choose s : ℚ) := by
    have st : s≤t := by have := mem_range.mp hs;omega
    have ca := cancel_weight k t s ht st
    have cz : ((k-t).choose (t-s) : ℚ)*(weight k t s : ℚ)=(-1 : ℚ)^(t-s)*F := by
      dsimp [F];exact_mod_cast ca
    have s1 : (t.choose s : ℚ)*(s.factorial : ℚ)*((t-s).factorial : ℚ)=(t.factorial : ℚ) := by
      exact_mod_cast choose_factorials t s st
    have s2 : ((k-2*t+s).choose s : ℚ)*(s.factorial : ℚ)*E=((k-2*t+s).factorial : ℚ) := by
      dsimp [E]
      have h := choose_factorials (k-2*t+s) s (by omega)
      have fixed : (k-2*t+s).choose s*s.factorial*(k-2*t).factorial=(k-2*t+s).factorial := by simpa using h
      exact_mod_cast fixed
    have wp : (-1:ℚ)^(t-s)*(-1)^(t-s)=1 := by rw [←mul_pow];norm_num
    have w : (weight k t s : ℚ)=(-1:ℚ)^(t-s)*((t-s).factorial:ℚ)*((k-2*t+s).factorial:ℚ) := by
      simp [weight]
    calc
      _ = (t.choose s : ℚ)*(((k-t).choose (t-s) : ℚ)*(weight k t s : ℚ))*(weight k t s : ℚ) := by ring
      _ = (t.choose s : ℚ)*(t-s).factorial*((k-2*t+s).factorial : ℚ)*F := by
        rw [cz,w];linear_combination (t.choose s : ℚ)*((t-s).factorial:ℚ)*((k-2*t+s).factorial:ℚ)*F*wp
      _ = _ := by rw [←s2,←s1];ring
  have whole := sum_congr (s₁:=range (t+1)) rfl term
  rw [whole,←mul_sum]
  have natSum : (∑ s∈range (t+1),((k-2*t+s).choose s : ℚ))=((k-2*t+t+1).choose t : ℚ) := by
    exact_mod_cast hockey (k-2*t) t
  rw [natSum,show k-2*t+t+1=k-t+1 by omega]
  have h := choose_factorials (k-t+1) t (by omega)
  rw [show k-t+1-t=k-2*t+1 by omega,Nat.factorial_succ (k-2*t),Nat.factorial_succ (k-t)] at h
  have hw : ((k-t+1).choose t : ℚ)*(t.factorial : ℚ)*
      (((k-2*t+1:ℕ):ℚ)*E)=((k-t+1:ℕ):ℚ)*F := by dsimp [E,F];exact_mod_cast h
  change _=((k-t+1:ℕ):ℚ)*F^2
  linear_combination F*hw

end MatchingRectangleFloor.HarmonicLayers

namespace MatchingRectangleFloor.Radial
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem layer_down {t : ℕ} (g : ℕ → ℚ) (k : ℕ) (hk : Fintype.card V=k)
    (ht : 2*t≤k)
    (rec : ∀ s<t,((t-s : ℕ) : ℚ)*g (s+1)+((k-2*t+s+1 : ℕ) : ℚ)*g s=0)
    (A : Finset V) (ha : A.card=t) :
    VanishesDown t (fun S => g (A∩S).card) := by
  intro Z hz
  let s := (Z∩A).card
  let D := univ\Z
  have sZ : s≤Z.card := card_le_card inter_subset_left
  have st : s<t := by omega
  have plus {y : V} (hy : y∈D) (a : y∈A) : (A∩insert y Z).card=s+1 := by
    have eq : A∩insert y Z=insert y (Z∩A) := by ext i;by_cases h : i=y <;> simp [h,a,and_comm]
    have ni : y∉Z∩A := fun h => (mem_sdiff.mp hy).2 (mem_inter.mp h).1
    rw [eq,card_insert_of_notMem ni]
  have keep {y : V} (hy : y∈D) (a : y∉A) : (A∩insert y Z).card=s := by
    have eq : A∩insert y Z=Z∩A := by ext i;by_cases h : i=y <;> simp [h,a,and_comm]
    rw [eq]
  have pos : D.filter (fun y => y∈A) = A\Z := by ext i;simp [D,and_comm]
  have sizep : (D.filter (fun y => y∈A)).card=t-s := by
    rw [pos]
    have e := card_sdiff_add_card_inter A Z
    rw [inter_comm A Z] at e
    change (A\Z).card+s=A.card at e
    omega
  have sized : D.card+Z.card=k := by
    have e := card_sdiff_add_card_inter (univ : Finset V) Z
    simpa [D,hk] using e
  have sizem : (D.filter (fun y => y∉A)).card=k-2*t+s+1 := by
    have e : (D.filter (fun y => y∈A)).card+(D.filter (fun y => y∉A)).card=D.card := card_filter_add_card_filter_not _
    omega
  change (∑ y∈D,g (A∩insert y Z).card)=0
  calc
    _ = ∑ y∈D, ((if y∈A then g (s+1) else 0)+(if y∉A then g s else 0)) := by
      apply sum_congr rfl
      intro y hy
      by_cases a : y∈A
      · rw [plus hy a];simp only [if_pos a,not_true_eq_false,if_false,add_zero]
      · rw [keep hy a];simp only [if_neg a,if_pos a,zero_add]
    _ = _ := by
      simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,sizep,sizem]
      exact rec s st

end MatchingRectangleFloor.Radial

namespace MatchingRectangleFloor.SubsetHistogram
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def layer (t : ℕ) : Finset (Finset V) := (univ : Finset V).powersetCard t
theorem mem_layer {S : Finset V} {t : ℕ} : S∈layer t ↔ S.card=t := by simp [layer]

theorem count (B : Finset V) (t s : ℕ) (hs : s≤t) :
    ((layer (V:=V) t).filter (fun S => (S∩B).card=s)).card =
    B.card.choose s * ((univ \ B).card.choose (t-s)) := by
  classical
  let T := B.powersetCard s ×ˢ (univ \ B).powersetCard (t-s)
  let join := fun (p : Finset V × Finset V) => p.1 ∪ p.2
  let split := fun U : Finset V => (U∩B,U\B)
  have sub {p : Finset V × Finset V} (hp : p∈T) :
      p.1⊆B ∧ p.1.card=s ∧ p.2⊆univ\B ∧ p.2.card=t-s := by
    have h := mem_product.mp hp
    exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,mem_powersetCard.mp h.2⟩
  have back {p : Finset V × Finset V} (hp : p∈T) : split (join p)=p := by
    obtain ⟨a,_,b,_⟩ := sub hp
    apply Prod.ext
    · ext x
      change x∈(p.1∪p.2)∩B ↔ x∈p.1
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h,hb⟩
        exact h.resolve_right (fun q => (mem_sdiff.mp (b q)).2 hb)
      · intro h;exact ⟨Or.inl h,a h⟩
    · ext x
      change x∈(p.1∪p.2)\B ↔ x∈p.2
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h,hb⟩
        exact h.resolve_left (fun q => hb (a q))
      · intro h;exact ⟨Or.inr h,(mem_sdiff.mp (b h)).2⟩
  have eq : (layer (V:=V) t).filter (fun S => (S∩B).card=s)=T.image join := by
    ext S
    constructor
    · intro h
      obtain ⟨hS,hit⟩ := mem_filter.mp h
      have size := mem_layer.mp hS
      have diff : (S\B).card=t-s := by
        have sum := card_sdiff_add_card_inter S B
        omega
      have subs : S\B⊆univ\B := by intro x hx;exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
      refine mem_image.mpr ⟨split S,mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hit⟩,
        mem_powersetCard.mpr ⟨subs,diff⟩⟩,?_⟩
      ext x
      by_cases b : x∈B <;> simp [split,join,b]
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨a,ax,b,bx⟩ := sub hp
      have dis : Disjoint p.1 p.2 := disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (b h₂)).2 (a h₁))
      have hsize : (join p).card=t := by change (p.1∪p.2).card=t;rw [card_union_of_disjoint dis,ax,bx];omega
      have overlap : join p∩B=p.1 := congrArg Prod.fst (back hp)
      exact mem_filter.mpr ⟨mem_layer.mpr hsize,overlap ▸ ax⟩
  have inj : Set.InjOn join (T : Set (Finset V × Finset V)) := by
    intro p hp q hq eq
    exact (back hp).symm.trans ((congrArg split eq).trans (back hq))
  rw [eq,Finset.card_image_iff.mpr inj]
  simp [T]

theorem sum (B : Finset V) (t : ℕ) (g : ℕ → ℚ) :
    (∑ U∈layer (V:=V) t,g (U∩B).card) =
      ∑ s∈range (t+1),(B.card.choose s : ℚ)*(((univ\B).card.choose (t-s)) : ℚ)*g s := by
  have each (U : Finset V) (hu : U∈layer t) : (U∩B).card∈range (t+1) := by
    have h := mem_layer.mp hu
    have s : (U∩B).card ≤ U.card := card_le_card inter_subset_left
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ U∈layer (V:=V) t,∑ s∈range (t+1),if (U∩B).card=s then g s else 0 := by
      apply sum_congr rfl
      intro U hU
      simp [each U hU]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have same : (∑ U∈layer (V:=V) t,if (U∩B).card=s then g s else 0) =
          (∑ _U∈(layer (V:=V) t).filter (fun U => (U∩B).card=s),g s) := by rw [sum_filter]
      rw [same,sum_const,nsmul_eq_mul,count B t s (by have := mem_range.mp hs;omega)]
      push_cast
      ring

end MatchingRectangleFloor.SubsetHistogram

namespace MatchingRectangleFloor.Values
open Finset HarmonicLayers SubsetHistogram

def alpha (k t : ℕ) : ℚ := ((k-2*t+1 : ℕ) : ℚ)/((k-t+1 : ℕ) : ℚ)
def profile (k t s : ℕ) : ℚ := alpha k t/((k-t).factorial : ℚ)*(weight k t s : ℚ)

theorem alpha_pos (k t : ℕ) : 0 < alpha k t := by
  unfold alpha
  positivity

theorem diagonal (k t : ℕ) (ht : 2*t≤k) : profile k t t = alpha k t := by
  have h : k-2*t+t=k-t := by omega
  simp [profile,weight,h,div_mul_cancel₀, Nat.factorial_ne_zero]

theorem actual_down {V : Type} [Fintype V] [DecidableEq V] (k t : ℕ) (hk : Fintype.card V=k)
    (ht : 2*t≤k) (A : Finset V) (ha : A.card=t) :
    MatchingRectangleFloor.Radial.VanishesDown t (fun S => profile k t (A∩S).card) := by
  apply MatchingRectangleFloor.Radial.layer_down (profile k t) k hk ht _ A ha
  intro s hs
  have h : ((t-s : ℕ):ℚ)*(weight k t (s+1):ℚ) +
      ((k-2*t+s+1 : ℕ):ℚ)*(weight k t s:ℚ)=0 := by exact_mod_cast recurrence k t s hs
  dsimp only [profile]
  linear_combination alpha k t/((k-t).factorial:ℚ)*h

theorem comp_size {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) :
    (univ\B).card=Fintype.card V-B.card := by
  have e := card_sdiff_add_card_inter (univ : Finset V) B
  simp only [univ_inter,card_univ] at e
  omega

theorem square_layer {V : Type} [Fintype V] [DecidableEq V] (k t : ℕ) (hk : Fintype.card V=k)
    (ht : 2*t≤k) (B : Finset V) (hb : B.card=t) :
    (∑ S∈layer (V:=V) t,(profile k t (S∩B).card)^2)=alpha k t := by
  rw [SubsetHistogram.sum B t (fun s => (profile k t s)^2),comp_size,hk,hb]
  let a := alpha k t
  let F := ((k-t).factorial:ℚ)
  let b := ((k-2*t+1 : ℕ):ℚ)
  let m := ((k-t+1 : ℕ):ℚ)
  let total := ∑ s∈range (t+1),(t.choose s:ℚ)*((k-t).choose (t-s):ℚ)*(weight k t s:ℚ)^2
  have e : b*total=m*F^2 := square_sum k t ht
  have fp : 0<F := by dsimp [F];positivity
  have mp : 0 < m := by dsimp [m];positivity
  have ap := alpha_pos k t
  have aa : a*m=b := div_mul_cancel₀ _ mp.ne'
  have changeForm (s) : (t.choose s:ℚ)*((k-t).choose (t-s):ℚ)*(profile k t s)^2 =
      (a/F)^2*((t.choose s:ℚ)*((k-t).choose (t-s):ℚ)*(weight k t s:ℚ)^2) := by
    dsimp [profile,a,F];ring
  simp only [changeForm,←mul_sum]
  change (a/F)^2*total=a
  have h : a*total=F^2 := by
    apply mul_left_cancel₀ mp.ne'
    calc
      m*(a*total) = (a*m)*total := by ring
      _ = m*F^2 := by rw [aa,e]
  field_simp [fp.ne']
  calc
    a^2*total=a*(a*total) := by ring
    _ = a*F^2 := by rw [h]

theorem board_row {V : Type} [Fintype V] [DecidableEq V] (k t : ℕ)
    (hk : Fintype.card V=k+1) (ht : 2*t≤k) (Q : Finset V) (hq : Q.card=t+1) :
    (∑ S∈layer (V:=V) t,profile k t (S∩Q).card) = alpha k t := by
  rw [SubsetHistogram.sum Q t (profile k t),comp_size,hk,hq,show k+1-(t+1)=k-t by omega]
  have e : (∑ s∈range (t+1),((t+1).choose s:ℚ)*((k-t).choose (t-s):ℚ)*(weight k t s:ℚ)) =
       ((k-t).factorial:ℚ) := by exact_mod_cast row_mass k t ht
  have changeForm (s) : ((t+1).choose s:ℚ)*((k-t).choose (t-s):ℚ)*profile k t s =
      (alpha k t/((k-t).factorial:ℚ))*(((t+1).choose s:ℚ)*((k-t).choose (t-s):ℚ)*(weight k t s:ℚ)) := by
    unfold profile;ring
  rw [sum_congr rfl (fun s _ => changeForm s),←mul_sum,e]
  exact div_mul_cancel₀ _ (by positivity)

end MatchingRectangleFloor.Values

namespace MatchingRectangleFloor.LayerOrbit
open Finset Values SubsetHistogram
variable {V : Type} [Fintype V] [DecidableEq V]

def layerEquiv (t : ℕ) : Level V t ≃ ↥(layer (V:=V) t) :=
  Equiv.subtypeEquivRight (fun _ => mem_layer.symm)

theorem level_card (t : ℕ) : Fintype.card (Level V t)=(Fintype.card V).choose t := by
  rw [Fintype.card_congr (layerEquiv t)]
  simp [layer]
theorem level_sum (t : ℕ) (f : Finset V → ℚ) :
    (∑ X : Level V t,f X.val) = ∑ X∈layer t,f X := by
  have e := Equiv.sum_comp (layerEquiv (V:=V) t) (fun X => f X.val)
  calc
    _ = (∑ X : ↥(layer (V:=V) t), f X.val) := e
    _ = _ := by simpa using Finset.sum_attach (layer (V:=V) t) f

theorem instance_fiber {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k)
    (U : Finset (Equiv.Perm V)) (T : Finset (Level V t × Level V t)) :
    ((k.choose t : ℚ)*alpha k t) *
      (∑ p∈U,∑ x∈T,profile k t ((act p x.1.val)∩x.2.val).card)^2 ≤
        (Fintype.card (Equiv.Perm V) : ℚ)*U.card*T.card := by
  have h := physical_fiber t (profile k t) (alpha k t) (Values.diagonal k t ht) (alpha_pos k t)
    (fun S hs => actual_down k t hk ht S hs)
    (fun S => by
      rw [level_sum]
      simpa only [matrix,inter_comm S.val] using square_layer k t hk ht S.val S.property)
    U T
  simpa only [level_card,hk,matrix] using h

end MatchingRectangleFloor.LayerOrbit

namespace MatchingRectangleFloor.PermFiber

abbrev Rest {V : Type} (j : V) := {x : V // x≠j}
abbrev Fiber {V : Type} (j w : V) := {p : Equiv.Perm V // p j=w}

def fixEval {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j)) (x : V) : V :=
  if h : x=j then j else (p ⟨x,h⟩).val

theorem fix_rest {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j))
    (x : Rest j) : fixEval j p x = (p x).val := by simp [fixEval,x.property]

def extend {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j)) : Fiber j j :=
  ⟨{ toFun := fixEval j p
     invFun := fixEval j p.symm
     left_inv := by
       intro x
       by_cases h : x=j
       · simp [h,fixEval]
       · let z : Rest j := ⟨x,h⟩
         change fixEval j p.symm (fixEval j p z) = z.val
         rw [fix_rest,fix_rest,p.symm_apply_apply]
     right_inv := by
       intro x
       by_cases h : x=j
       · simp [h,fixEval]
       · let z : Rest j := ⟨x,h⟩
         change fixEval j p (fixEval j p.symm z) = z.val
         rw [fix_rest,fix_rest,p.apply_symm_apply] },by simp [fixEval]⟩

def restrict {V : Type} (j : V) (p : Fiber j j) : Equiv.Perm (Rest j) where
  toFun x := ⟨p.val x,fun e => x.property (p.val.injective (e.trans p.property.symm))⟩
  invFun x := ⟨p.val.symm x,by
    intro h
    apply x.property
    exact (p.val.apply_symm_apply x.val).symm.trans ((congrArg p.val h).trans p.property)⟩
  left_inv x := Subtype.ext (p.val.symm_apply_apply x)
  right_inv x := Subtype.ext (p.val.apply_symm_apply x)

def fixedEquiv {V : Type} [DecidableEq V] (j : V) :
    Fiber j j ≃ Equiv.Perm (Rest j) where
  toFun := restrict j
  invFun := extend j
  left_inv p := by
    apply Subtype.ext
    ext x
    change fixEval j (restrict j p) x = p.val x
    by_cases h : x=j
    · simpa [fixEval,h] using p.property.symm
    · simp [fixEval,h,restrict]
  right_inv p := by
    ext x
    change fixEval j p x = (p x).val
    exact fix_rest j p x

def move {V : Type} (j w z : V) (s : Equiv.Perm V) (hs : s w=z) : Fiber j w ≃ Fiber j z where
  toFun p := ⟨p.val.trans s,by change s (p.val j)=z;rw [p.property,hs]⟩
  invFun p := ⟨p.val.trans s.symm,by change s.symm (p.val j)=w;rw [p.property,←hs,s.symm_apply_apply]⟩
  left_inv p := by apply Subtype.ext;ext x;simp
  right_inv p := by apply Subtype.ext;ext x;simp

def chart {V : Type} [DecidableEq V] (j w : V) : Fiber j w ≃ Equiv.Perm (Rest j) :=
  (move j w j (Equiv.swap w j) (Equiv.swap_apply_left w j)).trans (fixedEquiv j)

theorem coord {V : Type} [DecidableEq V] (j w : V) (p : Fiber j w) (d : Rest j) :
    ((chart j w p) d).val=Equiv.swap w j (p.val d) := rfl

theorem marked {V : Type} [DecidableEq V] (j w : V) (p : Fiber j w) (d u : Rest j) :
    p.val d ∈ ({w,Equiv.swap w j u} : Finset V) ↔ (chart j w p) d=u := by
  have new : p.val d ≠ w := fun e => d.property (p.val.injective (e.trans p.property.symm))
  simp only [Finset.mem_insert,Finset.mem_singleton,new,false_or]
  rw [←Subtype.val_inj,coord]
  constructor
  · intro h
    rw [h,Equiv.swap_apply_self]
  · intro h
    exact (Equiv.swap w j).injective (by rw [h,Equiv.swap_apply_self])

theorem card {V : Type} [Fintype V] [DecidableEq V] (j : V) :
    Fintype.card (Equiv.Perm V)=Fintype.card V*Fintype.card (Equiv.Perm (Rest j)) := by
  classical
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun p : Equiv.Perm V => p j))
  have each (w : V) : Fintype.card (Fiber j w)=Fintype.card (Equiv.Perm (Rest j)) :=
    Fintype.card_congr (chart j w)
  rw [Fintype.card_sigma] at e
  change (∑ w : V,Fintype.card (Fiber j w))=Fintype.card (Equiv.Perm V) at e
  simpa [each] using e.symm

end MatchingRectangleFloor.PermFiber
namespace MatchingRectangleFloor.PermFiber
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def liftSet (j : V) (D : Finset (Rest j)) : Finset V := D.map ⟨Subtype.val,Subtype.val_injective⟩
def moveSet (p : Equiv.Perm V) (D : Finset V) := D.map p.toEmbedding

theorem lift_mem (j : V) (D : Finset (Rest j)) (x : Rest j) : x.val∈liftSet j D ↔ x∈D := by
  simp [liftSet]
theorem lift_missing (j : V) (D : Finset (Rest j)) : j∉liftSet j D := by
  intro h
  obtain ⟨x,_,e⟩ := mem_map.mp h
  exact x.property e
theorem lift_card (j : V) (D : Finset (Rest j)) : (liftSet j D).card=D.card := by simp [liftSet]
theorem lift_inj (j : V) : Function.Injective (liftSet j) := by
  intro S T e
  ext x
  rw [←lift_mem j S x,e,lift_mem]
theorem lift_exists (j : V) (D : Finset V) (hd : j∉D) : ∃ S,liftSet j S=D := by
  let S := univ.filter (fun x : Rest j => x.val∈D)
  refine ⟨S,?_⟩
  ext x
  by_cases e : x=j
  · subst x;simp [lift_missing,hd]
  · let y : Rest j := ⟨x,e⟩
    change y.val∈liftSet j S ↔ y.val∈D
    rw [lift_mem];simp [S]

theorem move_mem (p : Equiv.Perm V) (D : Finset V) (x : V) : p x∈moveSet p D ↔ x∈D := by simp [moveSet]
theorem move_inter (p : Equiv.Perm V) (D T : Finset V) :
    moveSet p (D∩T)=moveSet p D∩moveSet p T := by
  ext x
  obtain ⟨x,rfl⟩ := p.surjective x
  simp [move_mem]
theorem move_card (p : Equiv.Perm V) (D : Finset V) : (moveSet p D).card=D.card := by simp [moveSet]
theorem twice_swap (w j : V) (D : Finset V) :
    moveSet (Equiv.swap w j) (moveSet (Equiv.swap w j) D)=D := by
  ext x
  have e := move_mem (Equiv.swap w j) (moveSet (Equiv.swap w j) D) (Equiv.swap w j x)
  simpa only [Equiv.swap_apply_self,move_mem] using e

def column (j w : V) (p : Finset (Rest j) × Finset (Rest j)) : Finset V × Finset V :=
  (liftSet j p.1,insert w (moveSet (Equiv.swap w j) (liftSet j p.2)))

theorem no_extra (j w : V) (S : Finset (Rest j)) :
    w∉moveSet (Equiv.swap w j) (liftSet j S) := by
  have e := move_mem (Equiv.swap w j) (liftSet j S) j
  simpa [Equiv.swap_apply_right,lift_missing] using e

theorem col_inj (j w : V) : Function.Injective (column j w) := by
  intro p q h
  have a : liftSet j p.1=liftSet j q.1 := congrArg Prod.fst h
  have b := congrArg (fun c : Finset V × Finset V => c.2.erase w) h
  simp only [column,erase_insert (no_extra j w _)] at b
  have c := congrArg (moveSet (Equiv.swap w j)) b
  simp only [twice_swap] at c
  exact Prod.ext (lift_inj j a) (lift_inj j c)

theorem col_exists (j w : V) (D Q : Finset V) (dj : j∉D) (qw : w∈Q) :
    ∃ s,column j w s=(D,Q) := by
  obtain ⟨A,hA⟩ := lift_exists j D dj
  have hj : j∉moveSet (Equiv.swap w j) (Q.erase w) := by
    have e := move_mem (Equiv.swap w j) (Q.erase w) w
    simpa [Equiv.swap_apply_left] using e
  obtain ⟨B,hB⟩ := lift_exists j _ hj
  exact ⟨(A,B),by simp [column,hA,hB,twice_swap,insert_erase qw]⟩

theorem score (j w : V) (p : Fiber j w) (D B : Finset (Rest j)) :
    (moveSet p.val (liftSet j D) ∩ (column j w (D,B)).2).card =
       ((D.map (chart j w p).toEmbedding)∩B).card := by
  let swap := Equiv.swap w j
  have moved : moveSet swap (moveSet p.val (liftSet j D)) = liftSet j (D.map (chart j w p).toEmbedding) := by
    have eq : (⟨Subtype.val,Subtype.val_injective⟩ : Rest j ↪ V).trans (p.val.toEmbedding.trans swap.toEmbedding)
        =(chart j w p).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩ := by ext x;exact (coord j w p x).symm
    unfold moveSet liftSet
    rw [Finset.map_map,Finset.map_map,Finset.map_map]
    exact congrArg (fun e : Rest j ↪ V => D.map e) eq
  have col : moveSet swap (column j w (D,B)).2=insert j (liftSet j B) := by
    change (insert w (moveSet swap (liftSet j B))).map swap.toEmbedding = _
    rw [Finset.map_insert]
    change insert (Equiv.swap w j w) (moveSet (Equiv.swap w j) (moveSet (Equiv.swap w j) (liftSet j B))) = _
    rw [Equiv.swap_apply_left,twice_swap]
  rw [←move_card swap _,move_inter,moved,col]
  have erase : liftSet j (D.map (chart j w p).toEmbedding)∩insert j (liftSet j B) =
      liftSet j ((D.map (chart j w p).toEmbedding)∩B) := by
    ext x
    by_cases e : x=j
    · subst x;simp [lift_missing]
    · let y : Rest j := ⟨x,e⟩
      change y.val∈_ ↔ y.val∈_
      simp [lift_mem,e,show y.val≠j from y.property]
  rw [erase,lift_card]

end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.PermFiber
open Finset
theorem parameterize {I K : Type} [Fintype I] [DecidableEq K]
    (f : I → K) (T : Finset K) (hit : ∀ x∈T,∃ i,f i=x) :
    ∃ B : Finset I, B.image f=T := by
  classical
  refine ⟨univ.filter (fun i => f i∈T),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  · intro h
    obtain ⟨i,rfl⟩ := hit x h
    exact mem_image.mpr ⟨i,by simp [h],rfl⟩


theorem rest_card {V : Type} [Fintype V] [DecidableEq V] (j : V) :
    Fintype.card (Rest j)+1=Fintype.card V := by
  classical
  have hn : Nonempty V := ⟨j⟩
  have pos : 0 < Fintype.card V := Fintype.card_pos
  simp [Rest,Fintype.card_subtype_compl]
  <;> omega

end MatchingRectangleFloor.PermFiber
namespace MatchingRectangleFloor.PermFiber
open Finset LayerOrbit Values
variable {V : Type} [Fintype V] [DecidableEq V]
def placed (j w : V) {t : ℕ} (p : Level (Rest j) t × Level (Rest j) t) :=
  column j w (p.1.val,p.2.val)

theorem placed_inj (j w : V) (t : ℕ) : Function.Injective (placed j w (t:=t)) := by
  intro x y h
  have e := col_inj j w h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem placed_exists (j w : V) (D Q : Finset V) (dj : j∉D) (qw : w∈Q)
    {t : ℕ} (d : D.card=t) (q : Q.card=t+1) :
    ∃ p : Level (Rest j) t × Level (Rest j) t, placed j w p = (D,Q) := by
  obtain ⟨⟨A,B⟩,h⟩ := col_exists j w D Q dj qw
  have c := congrArg (fun x : Finset V × Finset V => x.1.card) h
  have b := congrArg (fun x : Finset V × Finset V => x.2.card) h
  simp only [column,lift_card] at c
  simp only [column,card_insert_of_notMem (no_extra j w B),move_card,lift_card] at b
  exact ⟨(⟨A,c.trans d⟩,⟨B,by omega⟩),h⟩

theorem physical_capacity {k t : ℕ} (j w : V) (hk : Fintype.card (Rest j)=k) (ht : 2*t≤k)
    (U : Finset (Equiv.Perm V)) (T : Finset (Finset V × Finset V))
    (hu : ∀ p∈U,p j=w)
    (hc : ∀ c∈T,j∉c.1 ∧ w∈c.2 ∧ c.1.card=t ∧ c.2.card=t+1) :
    ((k.choose t : ℚ)*alpha k t) *
      (∑ p∈U,∑ c∈T, profile k t ((moveSet p c.1)∩c.2).card)^2 ≤
      (Fintype.card (Equiv.Perm (Rest j)) : ℚ)*U.card*T.card := by
  classical
  obtain ⟨S,rfl⟩ := parameterize (fun p : Fiber j w => p.val) U (by
    intro p hp
    exact ⟨⟨p,hu p hp⟩,rfl⟩)
  obtain ⟨C,rfl⟩ := parameterize (placed j w (t:=t)) T (by
    intro c hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hc c hm
    exact placed_exists j w c.1 c.2 h₁ h₂ h₃ h₄)
  have e := instance_fiber hk ht (S.image (chart j w)) C
  rw [sum_image (fun _ _ _ _ h => (chart j w).injective h),
    card_image_of_injective _ (chart j w).injective] at e
  rw [sum_image (fun _ _ _ _ e => Subtype.ext e),
    card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ (placed_inj j w t)]
  simp only [sum_image (fun _ _ _ _ e => placed_inj j w t e)]
  have sc (p : Fiber j w) (x : Level (Rest j) t × Level (Rest j) t) :
      ((moveSet p.val (placed j w x).1)∩(placed j w x).2).card =
      ((act (chart j w p) x.1.val)∩x.2.val).card := score j w p x.1.val x.2.val
  simpa only [sc] using e

end MatchingRectangleFloor.PermFiber
