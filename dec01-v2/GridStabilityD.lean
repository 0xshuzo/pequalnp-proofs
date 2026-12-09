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
      · rw [plus hy a];simp [a]
      · rw [keep hy a];simp [a]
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
      rw [level_sum t (fun X => matrix (profile k t) S.val X ^ 2)]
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

namespace MatchingRectangleFloor.Partition
open Finset
variable {R C L : Type} [Fintype R] [DecidableEq R] [DecidableEq C] [Fintype L] [DecidableEq L]
def rows (B : Finset C) (ell : R → C → L) (l : L) := univ.filter (fun p => ∃ c ∈ B, ell p c = l)
def cols (B : Finset C) (ell : R → C → L) (l : L) : Finset C := B.filter (fun c => ∃ p, ell p c = l)
def IsRectangle (B : Finset C) (ell : R → C → L) : Prop :=
  ∀ p r,∀ c∈B,∀ d∈B,ell p c=ell r d → ell p d=ell p c
theorem active {B : Finset C} {ell : R → C → L} (rect : IsRectangle B ell)
    {a p c} (hp : p∈rows B ell a) (hc : c∈cols B ell a) : ell p c = a := by
  obtain ⟨d,hd,ep⟩ := (mem_filter.mp hp).2
  obtain ⟨q,eq⟩ := (mem_filter.mp hc).2
  exact (rect p q d hd c (mem_filter.mp hc).1 (ep.trans eq.symm)).trans ep

theorem total {B : Finset C} {ell : R → C → L} (rect : IsRectangle B ell) (weight : R → C → ℚ) :
    (∑ a : L,∑ p∈rows B ell a,∑ c∈cols B ell a,weight p c)=∑ p : R,∑ c∈B, weight p c := by
  classical
  have expand (a : L) : (∑ p∈rows B ell a,∑ c∈cols B ell a,weight p c)=∑ p : R,∑ c∈B,
      if ell p c=a then weight p c else 0 := by
    unfold rows cols
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases seen : ∃ c∈B,ell p c=a
    · rw [if_pos seen,sum_filter]
      apply sum_congr rfl
      intro c hc
      by_cases e : ell p c=a
      · simp [e,show ∃ q,ell q c=a from ⟨p,e⟩]
      · have nil : ¬∃ q,ell q c=a := fun q => e (active rect (a:=a) (p:=p) (c:=c)
            (mem_filter.mpr ⟨mem_univ _,seen⟩) (mem_filter.mpr ⟨hc,q⟩))
        simp [nil,e]
    · rw [if_neg seen]
      symm
      apply sum_eq_zero
      intro c hc
      exact if_neg (fun e => seen ⟨c,hc,e⟩)
  simp only [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp

theorem split {W : Type} [DecidableEq W] (S : Finset R) (h : R → W) (f : R → ℚ) :
    (∑ w∈S.image h,∑ p∈S.filter (fun r => h r=w),f p) = ∑ p∈S,f p := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  simp [mem_image_of_mem h hp]

theorem area {B : Finset C} {ell : R → C → L} (rect : IsRectangle B ell) :
    (∑ l : L,((rows B ell l).card : ℚ)*(cols B ell l).card) = (Fintype.card R : ℚ)*B.card := by
  simpa [nsmul_eq_mul] using total rect (fun _ _ => (1:ℚ))

end MatchingRectangleFloor.Partition

namespace MatchingRectangleFloor.Partition
open Finset Harmonic
variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
local notation "R" => Equiv.Perm V
local notation "C" => Finset V × Finset V

theorem from_sockets (B : Finset C) (ell : R → C → L) (ans : L → V)
    (rect : IsRectangle B ell) (weight : R → C → ℚ) (t : ℕ) (d N : ℚ)
    (dn : 0 ≤ d) (nn : 0 ≤ N)
    (legal : ∀ c∈B,c.1.card=t ∧ c.2.card=t+1)
    (ok : ∀ p,∀ c∈B,ans (ell p c)∉c.1 ∧ p (ans (ell p c))∈c.2)
    (socket : ∀ j w : V,∀ (U : Finset R) (T : Finset C),
      (∀ p∈U,p j=w) → (∀ c∈T,j∉c.1 ∧ w∈c.2 ∧ c.1.card=t ∧ c.2.card=t+1) →
      d*(∑ p∈U,∑ c∈T,weight p c)^2 ≤ N*U.card*T.card) :
    d*(∑ p : R,∑ c∈B,weight p c)^2 ≤
      (Fintype.card L : ℚ)*((t+1 : ℕ) : ℚ)*N*((Fintype.card R : ℚ)*B.card) := by
  classical
  let U := rows B ell
  let T := cols B ell
  let color := fun l (p : R) => p (ans l)
  let E := fun l => (U l).image (color l)
  let S := fun l (w : V) => (U l).filter (fun p => color l p=w)
  let f := fun l w => ∑ p∈S l w,∑ c∈T l,weight p c
  have fits {l} {p : R} {c : C} (hp : p∈U l) (hc : c∈T l) : ans l∉c.1 ∧ color l p∈c.2 := by
    simpa only [active rect hp hc,color] using ok p c (mem_filter.mp hc).1
  have bound (l : L) : (E l).card≤t+1 := by
    by_cases h : (U l).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨c,hc,he⟩ := (mem_filter.mp hp).2
      have tc : c∈T l := mem_filter.mpr ⟨hc,p,he⟩
      have inc : E l⊆c.2 := by
        intro w hw
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
        exact (fits hq tc).2
      exact (card_le_card inc).trans_eq (legal c hc).2
    · have hu := not_nonempty_iff_eq_empty.mp h
      simp [E,hu]
  have single (l : L) (w : V) (h : w∈E l) : d*(f l w)^2 ≤ N*((S l w).card : ℚ)*(T l).card := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    apply socket (ans l) (color l p) (S l (color l p)) (T l)
    · intro q hq;exact (mem_filter.mp hq).2
    · intro c hc
      exact ⟨(fits hp hc).1,(fits hp hc).2,legal c (mem_filter.mp hc).1⟩
  have cap := areas d N ((t+1 : ℕ) : ℚ) dn nn (by positivity) E f
    (fun l w => ((S l w).card : ℚ)) (fun l => ((T l).card : ℚ))
    (fun _ => by positivity) (fun _ _ => by positivity) single (fun l => by exact_mod_cast bound l)
  have mass (l : L) : (∑ w∈E l,f l w) = ∑ p∈U l,∑ c∈T l,weight p c :=
    split (U l) (color l) (fun p => ∑ c∈T l,weight p c)
  have cnt (l : L) : (∑ w∈E l,((S l w).card : ℚ))=(U l).card := by
    simpa only [E,S,sum_const_zero,sum_const,one_nsmul,nsmul_eq_mul,mul_one] using split (U l) (color l) (fun _ => (1:ℚ))
  simp only [mass,cnt] at cap
  rw [show (∑ l,∑ p∈U l,∑ c∈T l,weight p c)=_ from total rect weight,
      show (∑ l,((U l).card : ℚ)*(T l).card)=_ from area rect] at cap
  exact cap

end MatchingRectangleFloor.Partition

namespace MatchingRectangleFloor.HarmonicLayers

theorem choose_step (m t : ℕ) (ht : t < m) :
    m.choose (t+1)*(t+1)=m.choose t*(m-t) := by
  have e := choose_factorials m (t+1) ht
  have f := choose_factorials m t ht.le
  have n : m-t=(m-(t+1))+1 := by omega
  rw [Nat.factorial_succ t] at e
  rw [n,Nat.factorial_succ] at f
  apply Nat.eq_of_mul_eq_mul_right (show 0<t.factorial*(m-(t+1)).factorial by positivity)
  calc
    _ = m.factorial := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e
    _ = _ := by simpa only [n,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using f.symm

theorem scale_area (k t L : ℕ) (ht : 2*t≤k) (a d N : ℚ) (np : 0<N)
    (full : d*(N*((k+1).choose (t+1):ℚ)*a)^2 ≤
      (L:ℚ)*((t+1:ℕ):ℚ)*(N/((k+1:ℕ):ℚ))*(N*(((k+1).choose t:ℚ)*((k+1).choose (t+1):ℚ)))) :
    ((k+1:ℕ):ℚ)*((k+1-t:ℕ):ℚ)*a^2*d ≤ (L:ℚ)*((t+1:ℕ):ℚ)^2 := by
  let m := ((k+1:ℕ):ℚ)
  let q := ((k+1-t:ℕ):ℚ)
  let b := ((t+1:ℕ):ℚ)
  let A := ((k+1).choose t:ℚ)
  let B := ((k+1).choose (t+1):ℚ)
  have step : B*b=A*q := by dsimp only [B,b,A,q];exact_mod_cast choose_step (k+1) t (by omega)
  have mp : 0 < m := by dsimp [m];positivity
  have bp : 0 < b := by dsimp [b];positivity
  have ap : 0 < A := by dsimp [A];exact_mod_cast Nat.choose_pos (by omega : t≤k+1)
  have bp' : 0 < B := by dsimp [B];exact_mod_cast Nat.choose_pos (by omega : t+1≤k+1)
  change d*(N*B*a)^2 ≤ (L:ℚ)*b*(N/m)*(N*(A*B)) at full
  have frac : (N/m)*m=N := div_mul_cancel₀ _ mp.ne'
  have normal : (L:ℚ)*b*(N/m)*(N*(A*B))*m=(L:ℚ)*b*N*(N*(A*B)) := by
    calc
      _ = (L:ℚ)*b*((N/m)*m)*(N*(A*B)) := by ring
      _ = _ := by rw [frac]
  have scaled := mul_le_mul_of_nonneg_right full mp.le
  rw [normal] at scaled
  have reduced : m*B*a^2*d ≤ (L:ℚ)*b*A := by
    apply le_of_mul_le_mul_left (a:=N^2*B) _ (by positivity)
    nlinarith only [scaled]
  have again := mul_le_mul_of_nonneg_right reduced bp.le
  have lhs : (m*B*a^2*d)*b = A*(m*q*a^2*d) := by
    calc
      _ = m*(B*b)*a^2*d := by ring
      _ = _ := by rw [step];ring
  rw [lhs] at again
  apply le_of_mul_le_mul_left (a:=A) _ ap
  nlinarith only [again]
end MatchingRectangleFloor.HarmonicLayers

namespace MatchingRectangleFloor.PairProfiles
open Finset LayerOrbit Values PermFiber SubsetHistogram
abbrev V (m : ℕ) := Fin m
abbrev Col (m : ℕ) := Finset (V m) × Finset (V m)
abbrev Legal {m : ℕ} (p : Col m) := p.1.card+p.2.card = m+1
structure Game (m : ℕ) (L : Type) where
  leaf : Equiv.Perm (V m) → Col m → L
  ans : L → V m
  rect : ∀ π σ p q, Legal p → Legal q → leaf π p=leaf σ q → leaf π q=leaf π p
  correct : ∀ π p, Legal p → ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p))∈p.2

theorem Game.harmonic_area {k t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game (k+1) L) (ht : 2*t≤k) :
    ((k+1:ℕ):ℚ)*((k+1-t:ℕ):ℚ)*(alpha k t)^2*((k.choose t:ℚ)*alpha k t) ≤
      (Fintype.card L:ℚ)*((t+1:ℕ):ℚ)^2 := by
  classical
  let B : Finset (Col (k+1)) := layer t ×ˢ layer (t+1)
  let place := fun c : Col (k+1) => ((univ \ c.1),c.2)
  let ell := fun π c => G.leaf π (place c)
  let wt := fun (p : Equiv.Perm (V (k+1))) (c : Col (k+1)) => profile k t ((moveSet p c.1)∩c.2).card
  let N := (Fintype.card (Equiv.Perm (V (k+1))):ℚ)
  have hk : Fintype.card (V (k+1))=k+1 := Fintype.card_fin _
  have np : 0 < N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (V (k+1))))
  have mp : (0:ℚ) < ((k+1:ℕ):ℚ) := by positivity
  have legal (c) (hc : c∈B) : c.1.card=t ∧ c.2.card=t+1 :=
    ⟨mem_layer.mp (mem_product.mp hc).1,mem_layer.mp (mem_product.mp hc).2⟩
  have placedLegal (c) (hc : c∈B) : Legal (place c) := by
    obtain ⟨d,q⟩ := legal c hc
    simp only [Legal,place,comp_size,hk,d,q]
    omega
  have rect : Partition.IsRectangle B ell := fun p r c hc d hd he =>
    G.rect p r _ _ (placedLegal c hc) (placedLegal d hd) he
  have valid (p) (c) (hc : c∈B) : G.ans (ell p c)∉c.1 ∧ p (G.ans (ell p c))∈c.2 := by
    have h := G.correct p (place c) (placedLegal c hc)
    exact ⟨(mem_sdiff.mp h.1).2,h.2⟩
  have dpos := mul_nonneg (by positivity : 0 ≤ (k.choose t:ℚ)) (alpha_pos k t).le
  have applyCap := Partition.from_sockets B ell G.ans rect wt t ((k.choose t:ℚ)*alpha k t)
    (N/((k+1:ℕ):ℚ)) dpos (div_nonneg np.le mp.le) legal valid (fun j w U T hu hc => by
      have hkr : Fintype.card (Rest j)=k := by have e := rest_card j;omega
      have eq : (Fintype.card (Equiv.Perm (Rest j)):ℚ)=N/((k+1:ℕ):ℚ) := by
        apply (eq_div_iff mp.ne').mpr
        have c := PermFiber.card j
        rw [hk] at c
        rw [mul_comm]
        dsimp only [N]
        exact_mod_cast c.symm
      simpa only [eq,wt] using physical_capacity j w hkr ht U T hu hc)
  have bcard : B.card=(k+1).choose t*(k+1).choose (t+1) := by simp [B,layer,hk,V]
  have mass (p : Equiv.Perm (V (k+1))) (Q : Finset (V (k+1))) (hq : Q∈layer (t+1)) :
      (∑ D∈layer t,wt p (D,Q))=alpha k t := by
    let f := fun S : Level (V (k+1)) t => profile k t (S.val∩Q).card
    calc
      _ = ∑ A : Level (V (k+1)) t, f (onLevel t p A) := (level_sum t (fun A => wt p (A,Q))).symm
      _ = ∑ A : Level (V (k+1)) t,f A := Equiv.sum_comp (onLevel t p) f
      _ = _ := (level_sum t (fun A => profile k t (A∩Q).card)).trans (board_row k t hk ht Q (mem_layer.mp hq))
  have row (p : Equiv.Perm (V (k+1))) :
      (∑ c∈B,wt p c)=((k+1).choose (t+1):ℚ)*alpha k t := by
    unfold B
    rw [sum_product,sum_comm]
    calc
      _ = ∑ _Q∈layer (V:=V (k+1)) (t+1), alpha k t := sum_congr rfl (mass p)
      _ = _ := by simp [layer,hk,V,nsmul_eq_mul]
  have total : (∑ p,∑ c∈B,wt p c)=N*((k+1).choose (t+1):ℚ)*alpha k t := by
    simp only [row,sum_const,card_univ,nsmul_eq_mul,N,mul_assoc]
  rw [total,bcard,Nat.cast_mul] at applyCap
  exact HarmonicLayers.scale_area k t (Fintype.card L) ht _ _ _ np applyCap

theorem Game.harmonic_middle {k : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game (k+1) L) : 2^k ≤ Fintype.card L*(k+1)^4 := by
  exact HarmonicLayers.middle_area k (Fintype.card L) _ _ rfl (mul_comm _ _) (G.harmonic_area (t:=k/2) (by omega))

end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles

/-- Every deterministic transcript of depth d on the m=k+1 vertex matching game. -/
theorem matching_kw_depth_harmonic (k d h : ℕ) (hh : k+1 ≤ 2^h)
    (leaf : Equiv.Perm (Fin (k+1)) → Col (k+1) → Fin (2^d))
    (ans : Fin (2^d) → Fin (k+1))
    (rect : ∀ π σ p q,Legal p → Legal q → leaf π p=leaf σ q → leaf π q=leaf π p)
    (valid : ∀ π p, Legal p → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) :
    k ≤ d+4*h := by
  let game : Game (k+1) (Fin (2^d)) := ⟨leaf,ans,rect,valid⟩
  have cnt := game.harmonic_middle
  rw [Fintype.card_fin] at cnt
  have bound : 2^k ≤ 2^(d+4*h) := calc
    2^k ≤ 2^d*(k+1)^4 := cnt
    _ ≤ 2^d*(2^h)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 4)
    _ = _ := by rw [←pow_mul,←pow_add,Nat.mul_comm h 4]
  by_contra! e
  have s : d+4*h+1≤k := by omega
  have z := (Nat.pow_le_pow_right (by decide : 0<2) s).trans bound
  rw [pow_succ] at z
  have p : 0<2^(d+4*h) := by positivity
  omega

end MatchingRectangleFloor.PairProfiles
namespace MatchingRectangleFloor.Radial
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
theorem null_of_smaller {t : ℕ} (A : Finset V) (ha : A.card<t) (f : Finset V → ℚ)
    (rad : RadialAt t A f) (down : VanishesDown t f) :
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
    · have h := card_le_card contained
      omega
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
open Finset Radial Values
variable {V : Type} [Fintype V] [DecidableEq V]
def mixed (f g : ℕ → ℚ) (A B C D : Finset V) :=
  ∑ p : Equiv.Perm V,matrix f (act p A) C * matrix g (act p B) D
theorem mixed_row_orbit (f g : ℕ → ℚ) (q : Equiv.Perm V) (A B C D : Finset V) :
    mixed f g (act q A) (act q B) C D=mixed f g A B C D := by
  let z := fun p : Equiv.Perm V => matrix f (act p A) C * matrix g (act p B) D
  exact (by simpa [mixed,z,premult,act_trans] using Equiv.sum_comp (premult q) z)

theorem mixed_zero (f g : ℕ → ℚ) (A B C D : Finset V) {u : ℕ}
    (less : A.card < u) (hb : B.card=u) (hd : VanishesDown u (matrix g D)) :
    mixed f g A B C D = 0 := by
  have rad : RadialAt u A (fun X => mixed f g A X C D) := by
    intro X Y hx hy eq
    obtain ⟨p,hA,hX⟩ := transitive (A:=A) (B:=X) (C:=A) (D:=Y) rfl (hx.trans hy.symm)
      (by simpa [inter_comm A] using eq)
    simpa [hA,hX] using (mixed_row_orbit f g p A X C D).symm
  have down : VanishesDown u (fun X => mixed f g A X C D) := by
    intro Z hz
    unfold mixed
    rw [sum_comm]
    apply sum_eq_zero
    intro p _
    have h := transport_down u (matrix g D) hd p Z hz
    rw [←mul_sum]
    simp only [matrix_symm g _ D,h,mul_zero]
  exact null_of_smaller A less _ rad down B hb

theorem physical_mixed_zero {k t u : ℕ} (hk : Fintype.card V=k) (large : 2*u≤k) (tu : t<u)
    (A C : Level V t) (B D : Level V u) :
    (∑ p : Equiv.Perm V,profile k t ((act p A.val)∩C.val).card * profile k u ((act p B.val)∩D.val).card)=0 :=
  mixed_zero (profile k t) (profile k u) A.val B.val C.val D.val (A.property.trans_lt tu) B.property (actual_down k u hk large D.val D.property)
end MatchingRectangleFloor.LayerOrbit
namespace MatchingRectangleFloor.Harmonic
open Finset
theorem energy {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    (P : I → I → ℚ) (g : R → I → ℚ) (d : ℚ) (dn : 0 ≤ d)
    (symmetric : ∀ i j,P i j=P j i)
    (square : ∀ i j,(∑ k,P i k*P k j)=P i j)
    (mom : ∀ i j,d*(∑ r,g r i*g r j)=(Fintype.card R : ℚ)*P i j)
    (T : Finset I) :
    d*(∑ r : R,(∑ i∈T,g r i)^2) ≤ (Fintype.card R : ℚ)*T.card := by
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
  exact total.le.trans (mul_le_mul_of_nonneg_left (project P symmetric square T) (by positivity))
end MatchingRectangleFloor.Harmonic
namespace MatchingRectangleFloor.LayerOrbit
open Finset Radial Values
variable {V : Type} [Fintype V] [DecidableEq V]
theorem physical_energy (t : ℕ) (g : ℕ → ℚ) (a : ℚ) (gt : g t=a) (ap : 0<a)
    (down : ∀ S : Finset V,S.card=t → VanishesDown t (matrix g S))
    (norm : ∀ S : Level V t,(∑ X : Level V t,(matrix g S.val X.val)^2)=a)
    (T : Finset (Level V t × Level V t)) :
    ((Fintype.card (Level V t) : ℚ)*a) *
      (∑ p : Equiv.Perm V,(∑ x∈T,matrix g (act p x.1.val) x.2.val)^2) ≤
      (Fintype.card (Equiv.Perm V) : ℚ)*T.card := by
  let P := fun x y : Level V t × Level V t => matrix g x.1.val y.1.val * matrix g x.2.val y.2.val
  have sqP (x y : Level V t × Level V t) : (∑ z,P x z*P z y) = P x y := by
    rw [Fintype.sum_prod_type]
    have e (i j : Level V t) :
      P x (i,j)*P (i,j) y=(matrix g x.1.val i.val*matrix g i.val y.1.val)*
        (matrix g x.2.val j.val*matrix g j.val y.2.val) := by dsimp [P];ring
    simp only [e,←mul_sum,←sum_mul]
    change conv t g x.1.val y.1.val*conv t g x.2.val y.2.val = _
    rw [full_square t g a gt ap.ne' down norm, full_square t g a gt ap.ne' down norm]
  exact MatchingRectangleFloor.Harmonic.energy P _ _ (by positivity)
    (fun x y => by dsimp [P];rw [matrix_symm g x.1.val y.1.val,matrix_symm g x.2.val y.2.val])
    sqP (fun x y => exact_covariance t g a gt ap.ne' down norm x.1 y.1 x.2 y.2) T

theorem instance_energy {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k)
    (T : Finset (Level V t × Level V t)) :
    ((k.choose t : ℚ)*alpha k t) *
      (∑ p : Equiv.Perm V,(∑ x∈T,profile k t ((act p x.1.val)∩x.2.val).card)^2) ≤
        (Fintype.card (Equiv.Perm V) : ℚ)*T.card := by
  have h := physical_energy t (profile k t) (alpha k t) (Values.diagonal k t ht) (alpha_pos k t)
    (fun S hs => actual_down k t hk ht S hs)
    (fun S => by
      rw [level_sum t (fun X => matrix (profile k t) S.val X ^ 2)]
      simpa only [matrix,inter_comm S.val] using square_layer k t hk ht S.val S.property)
    T
  simpa only [level_card,hk,matrix] using h

end MatchingRectangleFloor.LayerOrbit
namespace MatchingRectangleFloor.Harmonic
open Finset
theorem combine_energy {I R : Type} [DecidableEq I] [Fintype R] (K : Finset I) (f : I → R → ℚ)
    (orth : ∀ i∈K,∀ j∈K,i≠j → (∑ r,f i r*f j r)=0) :
    (∑ r : R,(∑ i∈K,f i r)^2) = ∑ i∈K,∑ r : R,(f i r)^2 := by
  classical
  have expand (r : R) : (∑ i∈K,f i r)^2=∑ i∈K,∑ j∈K,f i r*f j r := by
    simp only [pow_two,sum_mul,mul_sum]
    exact sum_comm
  simp only [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · simp only [pow_two]
  · intro j hj ne
    exact orth i hi j hj (Ne.symm ne)
end MatchingRectangleFloor.Harmonic

namespace MatchingRectangleFloor.LayerOrbit
open Finset Values
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Pair (V : Type) (t : ℕ) := Level V t × Level V t
def pairScore (k t : ℕ) (p : Equiv.Perm V) (x : Pair V t) :=
  profile k t ((act p x.1.val)∩x.2.val).card
def dimension (k t : ℕ) : ℚ := (k.choose t : ℚ)*alpha k t

theorem dimension_pos {k t : ℕ} (ht : 2*t≤k) : 0 < dimension k t := by
  apply mul_pos _ (alpha_pos k t)
  exact_mod_cast Nat.choose_pos (by omega : t≤k)

theorem pair_orthogonal {k t u : ℕ} (hk : Fintype.card V=k) (tu : t<u) (hu : 2*u≤k)
    (T : Finset (Pair V t)) (U : Finset (Pair V u)) :
    (∑ p : Equiv.Perm V,(∑ x∈T,pairScore k t p x)*(∑ y∈U,pairScore k u p y))=0 := by
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  exact physical_mixed_zero hk hu tu y.1 y.2 x.1 x.2

theorem sum_capacity {k : ℕ} (hk : Fintype.card V=k) (K : Finset ℕ)
    (ok : ∀ t∈K,2*t≤k) (T : ∀ t, Finset (Pair V t)) (c : ℕ → ℚ)
    (U : Finset (Equiv.Perm V)) :
    (∑ p∈U,∑ t∈K,c t*(∑ x∈T t,pairScore k t p x))^2 ≤
      (Fintype.card (Equiv.Perm V):ℚ)*U.card*(∑ t∈K,(c t)^2/dimension k t*(T t).card) := by
  classical
  let g := fun t (p : Equiv.Perm V) => ∑ x∈T t,pairScore k t p x
  have orth (t) (ht : t∈K) (u) (hu : u∈K) (ne : t≠u) :
      (∑ p : Equiv.Perm V,g t p*g u p)=0 := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact pair_orthogonal hk e (ok u hu) _ _
    · simp only [mul_comm (g t _)] 
      exact pair_orthogonal hk e (ok t ht) _ _
  have equiv (t) (ht : t∈K) (u) (hu : u∈K) (ne : t≠u) :
      (∑ p : Equiv.Perm V,(c t*g t p)*(c u*g u p))=0 := by
    have sco (p : Equiv.Perm V) : (c t*g t p)*(c u*g u p) = (c t*c u)*(g t p*g u p) := by ring
    simp only [sco,←mul_sum,orth t ht u hu ne,mul_zero]
  have e := Harmonic.combine_energy K (fun i p => c i*g i p) equiv
  have each (t) (ht : t∈K) : (∑ p : Equiv.Perm V,(c t*g t p)^2) ≤
      (Fintype.card (Equiv.Perm V):ℚ)*((c t)^2/dimension k t*(T t).card) := by
    have one := instance_energy hk (ok t ht) (T t)
    have pos := dimension_pos (ok t ht)
    simp only [mul_pow,←mul_sum]
    change dimension k t*(∑ p : Equiv.Perm V,(g t p)^2) ≤ _ at one
    change (c t)^2*(∑ p : Equiv.Perm V,(g t p)^2) ≤ _
    rw [show (Fintype.card (Equiv.Perm V):ℚ)*((c t)^2/dimension k t*(T t).card) =
        ((c t)^2*((Fintype.card (Equiv.Perm V):ℚ)*(T t).card))/dimension k t by ring]
    apply (le_div_iff₀ pos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left one (sq_nonneg (c t))]
  have sub : (∑ p∈U,(∑ t∈K,c t*g t p)^2) ≤ ∑ p : Equiv.Perm V,(∑ t∈K,c t*g t p)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)
  have bound := sum_le_sum each
  rw [←mul_sum] at bound
  have all := mul_le_mul_of_nonneg_left ((sub.trans_eq e).trans bound) (by positivity : 0 ≤ (U.card:ℚ))
  have cs := Harmonic.cs U (fun p => ∑ t∈K,c t*g t p)
  change (∑ p∈U,∑ t∈K,c t*g t p)^2 ≤ _
  nlinarith only [cs,all]
end MatchingRectangleFloor.LayerOrbit
namespace MatchingRectangleFloor.PermFiber
open Finset LayerOrbit Values
variable {V : Type} [Fintype V] [DecidableEq V]

theorem stack_socket (j w : V) {k : ℕ} (hk : Fintype.card (Rest j)=k) (K : Finset ℕ)
    (ok : ∀ t∈K,2*t≤k) (c : ℕ → ℚ) (U : Finset (Equiv.Perm V)) (T : ℕ → Finset (Finset V × Finset V))
    (hu : ∀ p∈U,p j=w)
    (hc : ∀ t,∀ z∈T t,j∉z.1 ∧ w∈z.2 ∧ z.1.card=t ∧ z.2.card=t+1) :
    (∑ p∈U,∑ t∈K,c t*(∑ z∈T t,profile k t ((moveSet p z.1)∩z.2).card))^2 ≤
      (Fintype.card (Equiv.Perm (Rest j)):ℚ)*U.card*(∑ t∈K,(c t)^2/dimension k t*(T t).card) := by
  classical
  obtain ⟨S,rfl⟩ := parameterize (fun p : Fiber j w => p.val) U (by
    intro p hp
    exact ⟨⟨p,hu p hp⟩,rfl⟩)
  have ex (t : ℕ) := parameterize (placed j w (t:=t)) (T t) (by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hc t z hz
    exact placed_exists j w z.1 z.2 h₁ h₂ h₃ h₄)
  choose B eq using ex
  have e := sum_capacity hk K ok B c (S.image (chart j w))
  rw [sum_image (fun _ _ _ _ h => (chart j w).injective h),
      card_image_of_injective _ (chart j w).injective] at e
  rw [sum_image (fun _ _ _ _ h => Subtype.ext h),card_image_of_injective _ Subtype.val_injective]
  have paid (t : ℕ) : (T t).card=(B t).card := by rw [←eq,card_image_of_injective _ (placed_inj j w t)]
  have scores (p : Fiber j w) (t : ℕ) :
      (∑ z∈T t,profile k t ((moveSet p.val z.1)∩z.2).card) =
      ∑ x∈B t,pairScore k t (chart j w p) x := by
    rw [←eq,sum_image (fun _ _ _ _ h => placed_inj j w t h)]
    apply sum_congr rfl
    exact fun x _ => congrArg (profile k t) (score j w p x.1.val x.2.val)
  simpa only [scores,paid] using e
end MatchingRectangleFloor.PermFiber
namespace MatchingRectangleFloor.Partition
open Finset Harmonic
variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
local notation "R" => Equiv.Perm V
local notation "C" => Finset V × Finset V

theorem grade_sum {J I : Type} [DecidableEq I] (S : Finset J) (K : Finset I) (g : J → I) (f : I → J → ℚ)
    (h : ∀ x∈S,g x∈K) :
    (∑ i∈K,∑ x∈S.filter (fun x => g x=i),f i x)=∑ x∈S,f (g x) x := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [h x hx]

theorem weighted_sockets (B : Finset C) (ell : R → C → L) (ans : L → V)
    (rect : IsRectangle B ell) (weight : R → C → ℚ) (cost : C → ℚ) (H : ℕ) (N : ℚ)
    (cn : ∀ z,0≤cost z) (nn : 0≤N)
    (legal : ∀ c∈B,c.2.card≤H)
    (ok : ∀ p,∀ c∈B,ans (ell p c)∉c.1 ∧ p (ans (ell p c))∈c.2)
    (socket : ∀ j w : V,∀ (U : Finset R) (T : Finset C),T⊆B →
      (∀ p∈U,p j=w) → (∀ z∈T,j∉z.1 ∧ w∈z.2) →
      (∑ p∈U,∑ z∈T,weight p z)^2 ≤ N*U.card*(∑ z∈T,cost z)) :
    (∑ p : R,∑ z∈B,weight p z)^2 ≤ (Fintype.card L : ℚ)*H*N*
      ((Fintype.card R : ℚ)*(∑ z∈B,cost z)) := by
  classical
  let U := rows B ell
  let T := cols B ell
  let color := fun l (p : R) => p (ans l)
  let E := fun l => (U l).image (color l)
  let S := fun l (w : V) => (U l).filter (fun p => color l p=w)
  let f := fun l w => ∑ p∈S l w,∑ c∈T l,weight p c
  let v := fun l => ∑ z∈T l,cost z
  have fits {l} {p : R} {z : C} (hp : p∈U l) (hc : z∈T l) : ans l∉z.1 ∧ color l p∈z.2 := by
    simpa only [active rect hp hc,color] using ok p z (mem_filter.mp hc).1
  have bound (l : L) : (E l).card≤H := by
    by_cases h : (U l).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨c,hc,he⟩ := (mem_filter.mp hp).2
      have tc : c∈T l := mem_filter.mpr ⟨hc,p,he⟩
      have inc : E l⊆c.2 := by
        intro w hw
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
        exact (fits hq tc).2
      exact (card_le_card inc).trans (legal c hc)
    · have hu := not_nonempty_iff_eq_empty.mp h
      simp [E,hu]
  have single (l : L) (w : V) (h : w∈E l) : 1*(f l w)^2 ≤ N*((S l w).card : ℚ)*v l := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [one_mul]
    apply socket (ans l) (color l p) (S l (color l p)) (T l) (filter_subset _ _)
    · intro q hq;exact (mem_filter.mp hq).2
    · intro z hz;exact fits hp hz
  have cap := areas 1 N (H:ℚ) (by norm_num) nn (by positivity) E f (fun l w => ((S l w).card:ℚ)) v
    (fun l => sum_nonneg (fun z _ => cn z)) (fun _ _ => by positivity) single (fun l => by exact_mod_cast bound l)
  have mass (l : L) : (∑ w∈E l,f l w) = ∑ p∈U l,∑ c∈T l,weight p c :=
    split (U l) (color l) (fun p => ∑ c∈T l,weight p c)
  have cnt (l : L) : (∑ w∈E l,((S l w).card : ℚ))=(U l).card := by
    simpa [S,E,nsmul_eq_mul] using split (U l) (color l) (fun _ => (1:ℚ))
  have totals : (∑ l,((U l).card:ℚ)*v l)=(Fintype.card R:ℚ)*(∑ z∈B,cost z) := by
    simpa [U,T,v,nsmul_eq_mul] using total rect (fun _ z => cost z)
  simpa only [one_mul,mass,cnt,totals,show (∑ l,∑ p∈U l,∑ c∈T l,weight p c)=_ from total rect weight] using cap
end MatchingRectangleFloor.Partition
namespace MatchingRectangleFloor.PairProfiles
open Finset LayerOrbit Values PermFiber SubsetHistogram
abbrev Plane (V : Type) := Finset V × Finset V
def slabs {V : Type} [Fintype V] [DecidableEq V] (K : Finset ℕ) : Finset (Plane V) :=
  univ.filter (fun z => z.1.card∈K ∧ z.2.card=z.1.card+1)
theorem slab_mem {V : Type} [Fintype V] [DecidableEq V] {z : Plane V} {K : Finset ℕ} :
    z∈slabs K ↔ z.1.card∈K ∧ z.2.card=z.1.card+1 := by simp [slabs]
theorem slab_filter {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} {K : Finset ℕ} (ht : t∈K) :
    (slabs (V:=V) K).filter (fun z => z.1.card=t)=layer t ×ˢ layer (t+1) := by
  ext z
  simp only [mem_filter,slab_mem,mem_product,mem_layer]
  constructor
  · rintro ⟨⟨_,h⟩,e⟩;exact ⟨e,e ▸ h⟩
  · rintro ⟨e,h⟩;exact ⟨⟨e.symm ▸ ht, e.symm ▸ h⟩,e⟩

theorem weighted_row {V : Type} [Fintype V] [DecidableEq V] {k t : ℕ} (hk : Fintype.card V=k+1)
    (ht : 2*t≤k) (p : Equiv.Perm V) :
    (∑ z∈layer t ×ˢ layer (t+1),profile k t ((moveSet p z.1)∩z.2).card)=
      ((k+1).choose (t+1):ℚ)*alpha k t := by
  have mass (Q : Finset V) (hq : Q∈layer (t+1)) :
      (∑ D∈layer t,profile k t ((moveSet p D)∩Q).card)=alpha k t := by
    let f := fun S : Level V t => profile k t (S.val∩Q).card
    calc
      _ = ∑ A : Level V t, f (onLevel t p A) := (level_sum t (fun A => profile k t ((moveSet p A)∩Q).card)).symm
      _ = ∑ A : Level V t,f A := Equiv.sum_comp (onLevel t p) f
      _ = _ := (level_sum t (fun A => profile k t (A∩Q).card)).trans (board_row k t hk ht Q (mem_layer.mp hq))
  rw [sum_product,sum_comm]
  calc
    _ = ∑ _Q∈layer (V:=V) (t+1),alpha k t := sum_congr rfl mass
    _ = _ := by simp [layer,hk,nsmul_eq_mul]

theorem Game.mixed_inequality {k H : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game (k+1) L) (K : Finset ℕ) (ok : ∀ t∈K,2*t≤k ∧ t+1≤H) (c : ℕ → ℚ) :
    ((k+1:ℕ):ℚ)*(∑ t∈K,c t*((k+1).choose (t+1):ℚ)*alpha k t)^2 ≤
      (Fintype.card L :ℚ)*H*(∑ t∈K,(c t)^2/dimension k t*((k+1).choose t:ℚ)*((k+1).choose (t+1):ℚ)) := by
  classical
  let B := slabs (V:=V (k+1)) K
  let place := fun z : Col (k+1) => ((univ \ z.1),z.2)
  let ell := fun p z => G.leaf p (place z)
  let g := fun t (p : Equiv.Perm (V (k+1))) (z : Col (k+1)) => profile k t ((moveSet p z.1)∩z.2).card
  let cost := fun t => (c t)^2/dimension k t
  let N := (Fintype.card (Equiv.Perm (V (k+1))):ℚ)
  let m := ((k+1:ℕ):ℚ)
  have hk : Fintype.card (V (k+1))=k+1 := Fintype.card_fin _
  have np : 0 < N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (V (k+1))))
  have mp : 0 < m := by dsimp [m];positivity
  have placed (z) (hz : z∈B) : Legal (place z) := by
    obtain ⟨tk,q⟩ := slab_mem.mp hz
    have h := (ok _ tk).1
    simp only [Legal,place,comp_size,hk,q];omega
  have rect : Partition.IsRectangle B ell := fun p r z hz d hd he => G.rect p r _ _ (placed z hz) (placed d hd) he
  have valid (p) (z) (hz : z∈B) : G.ans (ell p z)∉z.1 ∧ p (G.ans (ell p z))∈z.2 := by
    have h := G.correct p (place z) (placed z hz)
    exact ⟨(mem_sdiff.mp h.1).2,h.2⟩
  have cn (z : Col (k+1)) : 0 ≤ cost z.1.card := by
    apply div_nonneg (sq_nonneg _)
    exact mul_nonneg (by positivity) (alpha_pos _ _).le
  have cap := Partition.weighted_sockets B ell G.ans rect (fun p z => c z.1.card*g z.1.card p z)
    (fun z => cost z.1.card) H (N/m) cn (div_nonneg np.le mp.le)
    (fun z hz => by have h := slab_mem.mp hz;rw [h.2];exact (ok _ h.1).2) valid (fun j w U T TB hu hc => by
      let T' := fun t => T.filter (fun z => z.1.card=t)
      have hkr : Fintype.card (Rest j)=k := by have e := rest_card j;omega
      have eq : (Fintype.card (Equiv.Perm (Rest j)):ℚ)=N/m := by
        apply (eq_div_iff mp.ne').mpr
        have e := PermFiber.card j
        rw [hk] at e
        rw [mul_comm]
        dsimp only [N,m];exact_mod_cast e.symm
      have z := stack_socket j w hkr K (fun t ht => (ok t ht).1) c U T' hu (fun t z hz => by
        obtain ⟨hm,he⟩ := mem_filter.mp hz
        have h := hc z hm
        exact ⟨h.1,h.2,he,he ▸ (slab_mem.mp (TB hm)).2⟩)
      have sums (p : Equiv.Perm (V (k+1))) :
          (∑ t∈K,c t*(∑ z∈T' t,g t p z))=(∑ z∈T,c z.1.card*g z.1.card p z) := by
        simp only [mul_sum]
        exact Partition.grade_sum T K (fun z => z.1.card) (fun t z => c t*g t p z)
          (fun z hz => (slab_mem.mp (TB hz)).1)
      have costs : (∑ t∈K,cost t*(T' t).card)=(∑ z∈T,cost z.1.card) := by
        have e := Partition.grade_sum T K (fun z => z.1.card) (fun t _ => cost t) (fun z hz => (slab_mem.mp (TB hz)).1)
        simpa [T',nsmul_eq_mul,mul_comm] using e
      change (∑ p∈U,∑ t∈K,c t*(∑ z∈T' t,g t p z))^2 ≤ _*_*(∑ t∈K,cost t*(T' t).card) at z
      simpa only [sums,costs,eq] using z)
  have exp (p : Equiv.Perm (V (k+1))) :
      (∑ z∈B,c z.1.card*g z.1.card p z)=∑ t∈K,c t*((k+1).choose (t+1):ℚ)*alpha k t := by
    rw [←Partition.grade_sum B K (fun z => z.1.card) (fun t z => c t*g t p z) (fun z hz => (slab_mem.mp hz).1)]
    apply sum_congr rfl
    intro t ht
    simp only [B,slab_filter ht,←mul_sum,g,weighted_row hk (ok t ht).1,mul_assoc]
  have costall : (∑ z∈B,cost z.1.card)=
      ∑ t∈K,(c t)^2/dimension k t*((k+1).choose t:ℚ)*((k+1).choose (t+1):ℚ) := by
    rw [←Partition.grade_sum B K (fun z => z.1.card) (fun t _ => cost t) (fun z hz => (slab_mem.mp hz).1)]
    apply sum_congr rfl
    intro t ht
    simp [B,slab_filter ht,layer,hk,V,cost,nsmul_eq_mul] <;> ring
  simp only [exp,costall,sum_const,card_univ,nsmul_eq_mul] at cap
  let x := ∑ t∈K,c t*((k+1).choose (t+1):ℚ)*alpha k t
  let y := ∑ t∈K,(c t)^2/dimension k t*((k+1).choose t:ℚ)*((k+1).choose (t+1):ℚ)
  change (N*x)^2 ≤ (Fintype.card L:ℚ)*H*(N/m)*(N*y) at cap
  have one := mul_le_mul_of_nonneg_right cap mp.le
  have rg : (Fintype.card L:ℚ)*H*(N/m)*(N*y)*m = N^2*((Fintype.card L:ℚ)*H*y) := by field_simp [mp.ne'] <;> ring
  rw [rg] at one
  apply le_of_mul_le_mul_left (a:=N^2) _ (sq_pos_of_pos np)
  change N^2*(m*x^2) ≤ N^2*((Fintype.card L:ℚ)*H*y)
  nlinarith only [one]
end MatchingRectangleFloor.PairProfiles
namespace MatchingRectangleFloor.PairProfiles
open Finset HarmonicLayers LayerOrbit Values
theorem Game.level_sum_bound {k : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game (k+1) L) :
    (∑ t∈range (k/2+1),(k.choose t:ℚ)*(alpha k t)^3) ≤ Fintype.card L := by
  let K := range (k/2+1)
  let m := ((k+1:ℕ):ℚ)
  let H := ((k/2+1:ℕ):ℚ)
  let A := fun t => ((k+1).choose t:ℚ)
  let B := fun t => ((k+1).choose (t+1):ℚ)
  let d := dimension k
  let a := alpha k
  let c := fun t => d t*a t/A t
  let x := fun t => c t*B t*a t
  have member {t : ℕ} (h : t∈K) : t≤k/2 := Nat.le_of_lt_succ (mem_range.mp h)
  have ok (t) (ht : t∈K) : 2*t≤k ∧ t+1≤k/2+1 := by have z:=member ht;omega
  have dp (t) (ht : t∈K) : 0 < d t := dimension_pos (ok t ht).1
  have Ap (t) (ht : t∈K) : 0 < A t := by
    have z:=member ht
    dsimp [A];exact_mod_cast Nat.choose_pos (by omega : t≤k+1)
  have ge (t) (ht : t∈K) : A t≤B t := by
    have z:=member ht
    have eq := choose_step (k+1) t (by omega)
    have lt : t+1≤k+1-t := by omega
    apply Nat.cast_le.mpr
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<t+1)
    rw [eq];exact Nat.mul_le_mul_left _ lt
  have xp (t) (ht : t∈K) : 0 < x t :=
    mul_pos (mul_pos (div_pos (mul_pos (dp t ht) (alpha_pos k t)) (Ap t ht)) ((Ap t ht).trans_le (ge t ht))) (alpha_pos k t)
  have eq (t) (ht : t∈K) : (c t)^2/d t*A t*B t=x t := by
    dsimp only [x,c]
    field_simp [(dp t ht).ne',(Ap t ht).ne']
    <;> ring
  have mix := G.mixed_inequality K ok c
  change m*(∑ t∈K,x t)^2 ≤ (Fintype.card L:ℚ)*H*(∑ t∈K,(c t)^2/d t*A t*B t) at mix
  rw [sum_congr rfl eq] at mix
  have pos : 0 < ∑ t∈K,x t := sum_pos' (fun t ht => (xp t ht).le) ⟨0,by simp [K],xp 0 (by simp [K])⟩
  have weak : m*(∑ t∈K,x t)≤(Fintype.card L:ℚ)*H := by
    apply le_of_mul_le_mul_right (a:=(∑ t∈K,x t)) _ pos
    nlinarith only [mix]
  have mH : H ≤ m := by dsimp [H,m];exact_mod_cast (by omega : k/2+1≤k+1)
  have hpos : 0 < H := by dsimp [H];positivity
  have all (t) (ht : t∈K) : (k.choose t:ℚ)*(alpha k t)^3≤x t := by
    have gt := ge t ht
    have posA := Ap t ht
    have eqmul : A t*x t=(d t*(a t)^2)*B t := by
      dsimp only [x,c];field_simp [posA.ne'] <;> ring
    apply le_of_mul_le_mul_left (a:=A t) _ posA
    rw [eqmul]
    change A t*((k.choose t:ℚ)*(a t)^3) ≤ (((k.choose t:ℚ)*a t)*(a t)^2)*B t
    nlinarith only [mul_le_mul_of_nonneg_left gt (show 0≤(k.choose t:ℚ)*(a t)^3 by
      have z : 0 < a t := alpha_pos _ _;positivity)]
  have x1 := mul_le_mul_of_nonneg_left (sum_le_sum all) hpos.le
  have x2 := mul_le_mul_of_nonneg_right mH pos.le
  apply le_of_mul_le_mul_left (a:=H) _ hpos
  nlinarith only [x1,x2,weak]
end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.SignMoments
open Finset
def mass (k : ℕ) (f : ℕ → ℝ) := ∑ t∈range (k+1),(k.choose t:ℝ)*f t
def sign (k t : ℕ) : ℝ := (k:ℝ)-2*(t:ℝ)
def part (k t : ℕ) : ℝ := ((k-2*t:ℕ):ℝ)

theorem mass_one (k : ℕ) : mass k (fun _ => 1)=2^k := by
  simp only [mass,mul_one]
  exact_mod_cast Nat.sum_range_choose k

theorem shift_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (k : ℕ) :
    (∑ i∈range k,f (i+1))+f 0=∑ i∈range (k+1),f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (fun i => f (i+1)),add_right_comm,ih,←sum_range_succ f (k+1)]

theorem mass_succ (k : ℕ) (f : ℕ → ℝ) :
    mass (k+1) f = mass k (fun i => f i+f (i+1)) := by
  unfold mass
  rw [←shift_sum (fun i => ((k+1).choose i:ℝ)*f i) (k+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,mul_add,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  have switch := shift_sum (fun i => (k.choose i:ℝ)*f i) (k+1)
  rw [sum_range_succ (fun i => (k.choose i:ℝ)*f i) (k+1)] at switch
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),Nat.cast_zero,zero_mul,add_zero] at switch
  linarith only [switch]

theorem variance (k : ℕ) : mass k (fun t => (sign k t)^2) = 2^k*k := by
  induction k with
  | zero => norm_num [mass,sign]
  | succ k ih =>
    rw [mass_succ]
    have alg (t) : sign (k+1) t^2+sign (k+1) (t+1)^2=2*(sign k t)^2+2 := by
      simp only [sign,Nat.cast_add,Nat.cast_one];ring
    simp only [alg]
    have sum : mass k (fun t => 2*(sign k t)^2+2) = 2*mass k (fun t => (sign k t)^2)+2*mass k (fun _ => 1) := by
      simp only [mass,mul_add,sum_add_distrib,mul_sum,mul_one]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    rw [sum,ih,mass_one,pow_succ,Nat.cast_succ];ring

theorem mass_flip (k : ℕ) (f : ℕ → ℝ) :
    mass k (fun t => f (k-t))=mass k f := by
  unfold mass
  apply sum_bij' (fun t _ => k-t) (fun t _ => k-t)
  · intro t ht;apply mem_range.mpr;omega
  · intro t ht;apply mem_range.mpr;omega
  · intro t ht;have := mem_range.mp ht;omega
  · intro t ht;have := mem_range.mp ht;omega
  · intro t ht;rw [Nat.choose_symm (by have := mem_range.mp ht;omega : t≤k)]

theorem third_split (k : ℕ) : mass k (fun t => |sign k t|^3)=
    2*(∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^3) := by
  have formula (t : ℕ) (ht : t≤k) : |sign k t|^3=(part k t)^3+(part k (k-t))^3 := by
    by_cases e : 2*t≤k
    · have c : 0 ≤ sign k t := by apply sub_nonneg.mpr;exact_mod_cast e
      simp only [abs_of_nonneg c,part,Nat.sub_eq_zero_of_le (show k≤2*(k-t) by omega),Nat.cast_zero,zero_pow (by decide : 3≠0),add_zero]
      rw [Nat.cast_sub e];push_cast;rfl
    · have c : sign k t ≤ 0 := by apply sub_nonpos.mpr;exact_mod_cast (by omega : k≤2*t)
      rw [abs_of_nonpos c]
      simp only [part,Nat.sub_eq_zero_of_le (show k≤2*t by omega),Nat.cast_zero,zero_pow (by decide : 3≠0),zero_add]
      rw [Nat.cast_sub (by omega : 2*(k-t)≤k)]
      push_cast [Nat.cast_sub ht]
      dsimp [sign];ring
  have add : mass k (fun t => |sign k t|^3) = mass k (fun t => (part k t)^3) +
      mass k (fun t => (part k (k-t))^3) := by
    unfold mass
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    dsimp only
    rw [formula t (by have := mem_range.mp ht;omega),mul_add]
  rw [add,mass_flip k (fun t => (part k t)^3)]
  have tail : mass k (fun t => (part k t)^3)=∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^3 := by
    symm
    apply sum_subset (range_mono (by omega))
    intro t ht h
    have z := mem_range.mp ht
    have z' : k/2+1≤t := by simpa using h
    simp [part, Nat.sub_eq_zero_of_le (by omega : k≤2*t)]
  rw [tail]
  ring

theorem jensen (k : ℕ) :
    ((2:ℝ)^k)^2*(k:ℝ)^3 ≤ (mass k (fun t => |sign k t|^3))^2 := by
  let r := Real.sqrt (k:ℝ)
  have rp : 0≤r := Real.sqrt_nonneg _
  have rr : r^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have each (t : ℕ) : 3*r*(sign k t)^2-r^3≤2*|sign k t|^3 := by
    have p := mul_nonneg (sq_nonneg (|sign k t|-r)) (show 0≤2*|sign k t|+r by positivity)
    have a := sq_abs (sign k t)
    nlinarith only [p,congrArg (fun z : ℝ => r*z) a]
  have bound := sum_le_sum (s:=range (k+1)) (fun t _ => mul_le_mul_of_nonneg_left (each t) (by positivity : (0:ℝ)≤k.choose t))
  have x (t) : (k.choose t:ℝ)*(3*r*(sign k t)^2-r^3)=3*r*((k.choose t:ℝ)*(sign k t)^2)-r^3*((k.choose t:ℝ)*1) := by ring
  have y (t) : (k.choose t:ℝ)*(2*|sign k t|^3)=2*((k.choose t:ℝ)*|sign k t|^3) := by ring
  simp only [x,y,sum_sub_distrib,←mul_sum] at bound
  change 3*r*mass k (fun t => (sign k t)^2)-r^3*mass k (fun _ => 1)≤2*mass k (fun t => |sign k t|^3) at bound
  rw [mass_one,variance] at bound
  have le : 2^k*r^3 ≤ mass k (fun t => |sign k t|^3) := by
    nlinarith only [bound,congrArg (fun z : ℝ => 2^k*r*z) rr]
  have sq := pow_le_pow_left₀ (show 0≤(2:ℝ)^k*r^3 by positivity) le 2
  rw [←rr]
  nlinarith only [sq]
end MatchingRectangleFloor.SignMoments

namespace MatchingRectangleFloor.PairProfiles
open Finset Values SignMoments
theorem Game.stacked_depth {k : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game (k+1) L) : 4^k ≤ 32*(k+1)^3*Fintype.card L^2 := by
  by_cases zk : k=0
  · subst k
    have : Nonempty L := ⟨G.leaf 1 (∅,∅)⟩
    have hp := Fintype.card_pos (α:=L)
    simp only [pow_zero,zero_add,one_pow,mul_one]
    nlinarith only [hp,Nat.mul_le_mul hp hp]
  let m := ((k+1:ℕ):ℚ)
  have mp : 0 < m := by dsimp [m];positivity
  have low (t : ℕ) : ((k-2*t:ℕ):ℚ) ≤ m*alpha k t := by
    let q := ((k-t+1:ℕ):ℚ)
    have qp : 0 < q := by dsimp [q];positivity
    have qm : q ≤ m := by dsimp [q,m];exact_mod_cast (by omega : k-t+1≤k+1)
    have e : alpha k t*q=((k-2*t+1:ℕ):ℚ) := div_mul_cancel₀ _ qp.ne'
    nlinarith only [e,mul_le_mul_of_nonneg_left qm (alpha_pos k t).le,
      show ((k-2*t:ℕ):ℚ) ≤ ((k-2*t+1:ℕ):ℚ) by exact_mod_cast Nat.le_succ (k-2*t)]
  have pa : (∑ t∈range (k/2+1),(k.choose t:ℚ)*((k-2*t:ℕ):ℚ)^3) ≤ m^3*(Fintype.card L:ℚ) := by
    have each (t : ℕ) : (k.choose t:ℚ)*((k-2*t:ℕ):ℚ)^3 ≤ m^3*((k.choose t:ℚ)*(alpha k t)^3) := by
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (low t) 3) (by positivity : 0 ≤ (k.choose t:ℚ))
      nlinarith only [z]
    have all := sum_le_sum (s:=range (k/2+1)) (fun t _ => each t)
    rw [←mul_sum] at all
    exact all.trans (mul_le_mul_of_nonneg_left G.level_sum_bound (by positivity))
  have pr : (∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^3) ≤ ((k+1:ℕ):ℝ)^3*(Fintype.card L:ℝ) := by
    dsimp only [m] at pa
    dsimp only [part]
    exact_mod_cast pa
  have je := jensen k
  rw [third_split] at je
  have sn : 0≤∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^3 := by
    apply sum_nonneg
    intro t _
    dsimp [part];positivity
  have comp := pow_le_pow_left₀ sn pr 2
  have scale : ((2:ℝ)^k)^2*(k:ℝ)^3 ≤ 4*((k+1:ℕ):ℝ)^6*(Fintype.card L:ℝ)^2 := by nlinarith only [je,comp]
  have small : ((k+1:ℕ):ℝ)^3≤8*(k:ℝ)^3 := by
    have h : ((k+1:ℕ):ℝ)≤2*(k:ℝ) := by exact_mod_cast (by omega : k+1≤2*k)
    nlinarith only [pow_le_pow_left₀ (by positivity) h 3]
  have impact := mul_le_mul_of_nonneg_right small (show 0 ≤ 4*((k+1:ℕ):ℝ)^3*(Fintype.card L:ℝ)^2 by positivity)
  have kp : 0 < (k:ℝ)^3 := by
    have h : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero zk
    exact pow_pos h 3
  have fin : ((2:ℝ)^k)^2 ≤ 32*((k+1:ℕ):ℝ)^3*(Fintype.card L:ℝ)^2 := by
    apply le_of_mul_le_mul_right (a:=(k:ℝ)^3) _ kp
    nlinarith only [scale,impact]
  have power : ((2:ℝ)^k)^2=4^k := by rw [←pow_mul,Nat.mul_comm k 2,pow_mul];norm_num
  rw [power] at fin
  exact_mod_cast fin

theorem Game.three_halves_depth {k d h : ℕ} (G : Game (k+1) (Fin (2^d))) (hh : k+1 ≤ 2^h) :
    2*k ≤ 2*d+3*h+5 := by
  have cnt := G.stacked_depth
  rw [Fintype.card_fin] at cnt
  have cap : 2^(2*k) ≤ 2^(2*d+3*h+5) := calc
    2^(2*k) = 4^k := by rw [pow_mul];norm_num
    _ ≤ 32*(k+1)^3*(2^d)^2 := cnt
    _ ≤ 32*(2^h)^3*(2^d)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 3))
    _ = _ := by rw [show (32:ℕ)=2^5 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add];congr 1;omega
  by_contra! e
  have s : (2*d+3*h+5)+1≤2*k := by omega
  have z := (Nat.pow_le_pow_right (by decide : 0<2) s).trans cap
  rw [pow_succ] at z
  have p : 0<2^(2*d+3*h+5) := by positivity
  omega
end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.Star
open Finset LayerOrbit Values
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Outside (S : Finset V) := {x : V // x∉S}
def lift (S : Finset V) (X : Finset (Outside S)) := X.map ⟨Subtype.val,Subtype.val_injective⟩
def grow (S : Finset V) (X : Finset (Outside S)) := S ∪ lift S X
theorem lift_mem (S : Finset V) (X : Finset (Outside S)) (x : Outside S) : x.val∈lift S X ↔ x∈X := by simp [lift]
theorem disj (S : Finset V) (X : Finset (Outside S)) : Disjoint S (lift S X) := by
  apply Finset.disjoint_left.mpr
  intro x hx mem
  obtain ⟨z,_,rfl⟩ := mem_map.mp mem
  exact z.property hx
theorem grow_card (S : Finset V) (X : Finset (Outside S)) : (grow S X).card=S.card+X.card := by
  rw [grow,card_union_of_disjoint (disj S X)]
  exact congrArg (S.card+·) (card_map _)
theorem grow_olap (S : Finset V) (X Y : Finset (Outside S)) :
    (grow S X∩grow S Y).card = S.card+(X∩Y).card := by
  have eq : grow S X∩grow S Y=grow S (X∩Y) := by
    ext x
    by_cases h : x∈S
    · simp [grow,h]
    · let z : Outside S := ⟨x,h⟩
      change z.val∈_ ↔ z.val∈_
      simp only [grow,mem_inter,mem_union]
      simp only [z.property,false_or,lift_mem,mem_inter]
  rw [eq,grow_card]
theorem grow_inj (S : Finset V) : Function.Injective (grow S) := by
  intro X Y eq
  ext z
  have a (T : Finset (Outside S)) : z.val∈grow S T ↔ z∈T := by simp [grow,z.property,lift_mem]
  rw [←a X,eq,a Y]
theorem grow_surj (S Y : Finset V) (h : S⊆Y) : ∃ X,grow S X=Y := by
  let X := univ.filter (fun z : Outside S => z.val∈Y)
  refine ⟨X,?_⟩
  ext x
  by_cases hx : x∈S
  · simp [grow,hx,h hx]
  · let z : Outside S := ⟨x,hx⟩
    change z.val∈grow S X ↔ z.val∈Y
    simp [grow,z.property,lift_mem,X]
theorem remaining_card (S : Finset V) : Fintype.card (Outside S)=Fintype.card V-S.card := by
  classical
  simp [Outside,Fintype.card_subtype_compl]
def gamma (k t s : ℕ) := alpha k t / alpha (k-s) (t-s)
theorem compress {k t s i : ℕ} (kt : 2*t≤k) (st : s≤t) (it : i≤t-s) :
    profile k t (s+i)= gamma k t s*profile (k-s) (t-s) i := by
  have n₁ : t-(s+i)=t-s-i := by omega
  have n₂ : k-2*t+(s+i)=(k-s)-2*(t-s)+i := by omega
  have n₃ : (k-s)-(t-s)=k-t := by omega
  simp only [profile,HarmonicLayers.weight,n₁,n₂,n₃,gamma]
  field_simp [(alpha_pos (k-s) (t-s)).ne']
theorem price {k t s : ℕ} (kt : 2*t≤k) (st : s≤t) :
    ((s+1:ℕ):ℚ)*gamma k t s ≤ ((k-2*t+1:ℕ):ℚ) := by
  let r := ((k-2*t+1:ℕ):ℚ)
  let den := ((k-t+1:ℕ):ℚ)
  have gp : 0<den := by dsimp [den];positivity
  have rp : 1≤r := by dsimp [r];exact_mod_cast (by omega : 1≤k-2*t+1)
  have e : alpha (k-s) (t-s)= (r+s)/den := by
    dsimp [alpha,r,den]
    rw [show k-s-2*(t-s)+1=(k-2*t+1)+s by omega,show k-s-(t-s)=k-t by omega,Nat.cast_add]
  have formula : gamma k t s=r/(r+s) := by
    dsimp only [gamma]
    rw [e]
    change (r/den)/((r+s)/den)=_
    field_simp [gp.ne',show r+(s:ℚ) ≠ 0 from ne_of_gt (by linarith [Nat.cast_nonneg (α:=ℚ) s])]
  rw [formula]
  change ((s+1:ℕ):ℚ)*(r/(r+s))≤r
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by linarith [show (0:ℚ) ≤ (s:ℚ) from Nat.cast_nonneg _] : 0<r+(s:ℚ))).mpr
  push_cast
  nlinarith only [mul_nonneg (sub_nonneg.mpr rp) (by positivity : (0:ℚ)≤r)]
end MatchingRectangleFloor.Star

namespace MatchingRectangleFloor.Star
open Finset LayerOrbit Values
variable {V : Type} [Fintype V] [DecidableEq V]

def growLevel (S : Finset V) {t : ℕ} (st : S.card≤t) (Y : Level (Outside S) (t-S.card)) : Level V t :=
  ⟨grow S Y.val,by rw [grow_card,Y.property];omega⟩
def liftPair (S : Finset V) {t : ℕ} (st : S.card≤t) (x : Level V t × Level (Outside S) (t-S.card)) : Pair V t :=
  (x.1,growLevel S st x.2)
theorem liftPair_inj {t : ℕ} (S : Finset V) (st : S.card≤t) : Function.Injective (liftPair S st) := by
  intro x y e
  exact Prod.ext (congrArg (fun q : Pair V t => q.1) e) (Subtype.ext (grow_inj S (congrArg (fun q : Pair V t => q.2.val) e)))
theorem liftPair_surj {t : ℕ} (S : Finset V) (st : S.card≤t) (x : Pair V t) (h : S⊆x.2.val) :
    ∃ z,liftPair S st z=x := by
  obtain ⟨Y,hY⟩ := grow_surj S x.2.val h
  have eq := congrArg Finset.card hY
  rw [grow_card,x.2.property] at eq
  exact ⟨(x.1,⟨Y,by omega⟩),Prod.ext rfl (Subtype.ext hY)⟩

theorem kernel_square {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k) (A B : Level V t) :
    conv t (profile k t) A.val B.val=matrix (profile k t) A.val B.val := by
  apply full_square t _ (alpha k t) (diagonal k t ht) (alpha_pos _ _).ne' (fun S hs => actual_down k t hk ht S hs) _ A B
  intro S
  rw [level_sum t (fun X => matrix (profile k t) S.val X ^ 2)]
  simpa only [matrix,inter_comm S.val] using square_layer k t hk ht S.val S.property

theorem kernel_cov {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k) (x y : Pair V t) :
    dimension k t*(∑ p : Equiv.Perm V, pairScore k t p x * pairScore k t p y) =
      (Fintype.card (Equiv.Perm V):ℚ)*(matrix (profile k t) x.1.val y.1.val*matrix (profile k t) x.2.val y.2.val) := by
  have e := exact_covariance t (profile k t) (alpha k t) (diagonal k t ht) (alpha_pos _ _).ne'
    (fun S hs => actual_down k t hk ht S hs) (fun S => by
      rw [level_sum t (fun X => matrix (profile k t) S.val X ^ 2)]
      simpa only [matrix,inter_comm S.val] using square_layer k t hk ht S.val S.property) x.1 y.1 x.2 y.2
  simpa only [dimension,level_card,hk,moment,matrix,pairScore] using e

theorem restricted_energy {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k) (S : Finset V) (st : S.card≤t)
    (T : Finset (Pair V t)) (contains : ∀ x∈T,S⊆x.2.val) :
    dimension k t*(∑ p : Equiv.Perm V,(∑ x∈T,pairScore k t p x)^2) ≤
      (Fintype.card (Equiv.Perm V):ℚ)*gamma k t S.card*T.card := by
  obtain ⟨F,rfl⟩ := PermFiber.parameterize (liftPair S st) T (fun x hx => liftPair_surj S st x (contains x hx))
  let R := Level V t × Level (Outside S) (t-S.card)
  let sm : Finset (Outside S) → Finset (Outside S) → ℚ := matrix (profile (k-S.card) (t-S.card))
  let lg : Finset V → Finset V → ℚ := matrix (profile k t)
  let P := fun x y : R => lg x.1.val y.1.val * sm x.2.val y.2.val
  let z := gamma k t S.card
  have hk' := (remaining_card S).trans (congrArg (fun n => n-S.card) hk)
  have ht' : 2*(t-S.card)≤k-S.card := by omega
  have gp : 0 < z := div_pos (alpha_pos _ _) (alpha_pos _ _)
  have dp := dimension_pos ht
  have cmp (x y : R) : lg (liftPair S st x).2.val (liftPair S st y).2.val=z*sm x.2.val y.2.val := by
    change profile k t ((grow S x.2.val)∩(grow S y.2.val)).card=_
    rw [grow_olap]
    exact compress ht st ((card_le_card inter_subset_left).trans_eq x.2.property)
  have mom (x y : R) : dimension k t/z*(∑ p : Equiv.Perm V,pairScore k t p (liftPair S st x)*pairScore k t p (liftPair S st y)) =
      (Fintype.card (Equiv.Perm V):ℚ)*P x y := by
    have e := kernel_cov hk ht (liftPair S st x) (liftPair S st y)
    change _ = _*(lg x.1.val y.1.val * lg (liftPair S st x).2.val (liftPair S st y).2.val) at e
    rw [cmp] at e
    field_simp [gp.ne']
    dsimp only [P]
    nlinarith only [e]
  have square (x y : R) : (∑ j : R,P x j*P j y)=P x y := by
    rw [Fintype.sum_prod_type]
    have re (i : Level V t) (j : Level (Outside S) (t-S.card)) :
      P x (i,j)*P (i,j) y=(lg x.1.val i.val*lg i.val y.1.val)*(sm x.2.val j.val*sm j.val y.2.val) := by dsimp [P];ring
    simp only [re,←mul_sum,←sum_mul]
    change conv t (profile k t) x.1.val y.1.val * conv (t-S.card) (profile (k-S.card) (t-S.card)) x.2.val y.2.val = _
    rw [kernel_square hk ht,kernel_square hk' ht']
  have e := Harmonic.energy P (fun p x => pairScore k t p (liftPair S st x)) (dimension k t/z) (div_nonneg dp.le gp.le)
    (fun x y => by dsimp [P,lg,sm];rw [matrix_symm _ x.1.val y.1.val,matrix_symm _ x.2.val y.2.val])
    square mom F
  simp only [sum_image (fun _ _ _ _ a => liftPair_inj S st a),card_image_of_injective _ (liftPair_inj S st)]
  have a := mul_le_mul_of_nonneg_right e gp.le
  have reg (b : ℚ) : dimension k t/z*b*z=dimension k t*b := by field_simp [gp.ne']
  rw [reg] at a
  nlinarith only [a]
end MatchingRectangleFloor.Star

namespace MatchingRectangleFloor.PermFiber
open Finset LayerOrbit
variable {V : Type} [Fintype V] [DecidableEq V]
def markedImages (j w : V) (E : Finset V) : Finset (Rest j) :=
  univ.filter (fun x : Rest j => Equiv.swap w j x.val∈E)

theorem images_size (j w : V) (E : Finset V) (h : w∈E) :
    (markedImages j w E).card+1=E.card := by
  let q := Equiv.swap w j
  have mem : j∈moveSet q E := by simpa [q,Equiv.swap_apply_left] using (move_mem q E w).mpr h
  have eq : liftSet j (markedImages j w E)=(moveSet q E).erase j := by
    ext y
    by_cases hy : y=j
    · subst y;simp [lift_missing]
    · let z : Rest j := ⟨y,hy⟩
      change z.val∈liftSet j (markedImages j w E) ↔ z.val∈(moveSet q E).erase j
      rw [lift_mem]
      simp only [markedImages,mem_filter,mem_univ,true_and,mem_erase,ne_eq,z.property,not_false_eq_true]
      have tr := move_mem q E (q z.val)
      simpa [q,Equiv.swap_apply_self] using tr.symm
  have c := congrArg Finset.card eq
  rw [lift_card,card_erase_of_mem mem,move_card] at c
  have p := card_pos.mpr ⟨w,h⟩
  omega
theorem images_included (j w : V) {t : ℕ} (E : Finset V) (x : Pair (Rest j) t) (h : E⊆(placed j w x).2) :
    markedImages j w E ⊆ x.2.val := by
  intro z hz
  have hw : Equiv.swap w j z.val ≠ w := fun a => z.property ((Equiv.swap w j).injective (a.trans (Equiv.swap_apply_right w j).symm))
  have hit := h ((mem_filter.mp hz).2)
  change Equiv.swap w j z.val ∈ insert w (moveSet (Equiv.swap w j) (liftSet j x.2.val)) at hit
  exact (lift_mem j x.2.val z).mp ((move_mem _ _ _).mp ((mem_insert.mp hit).resolve_left hw))
end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.LayerOrbit
open Finset Values
variable {V : Type} [Fintype V] [DecidableEq V]
theorem star_capacity {k : ℕ} (hk : Fintype.card V=k) (K : Finset ℕ)
    (ok : ∀ t∈K,2*t≤k) (T : ∀ t, Finset (Pair V t)) (c : ℕ → ℚ)
    (S : Finset V) (contains : ∀ t,∀ x∈T t,S⊆x.2.val) (U : Finset (Equiv.Perm V)) :
    ((S.card+1:ℕ):ℚ)*(∑ p∈U,∑ t∈K,c t*(∑ x∈T t,pairScore k t p x))^2 ≤
      (Fintype.card (Equiv.Perm V):ℚ)*U.card*(∑ t∈K,((k-2*t+1:ℕ):ℚ)*(c t)^2/dimension k t*(T t).card) := by
  classical
  let g := fun t (p : Equiv.Perm V) => ∑ x∈T t,pairScore k t p x
  have orth (t) (ht : t∈K) (u) (hu : u∈K) (ne : t≠u) :
      (∑ p : Equiv.Perm V,g t p*g u p)=0 := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact pair_orthogonal hk e (ok u hu) _ _
    · simp only [mul_comm (g t _)] 
      exact pair_orthogonal hk e (ok t ht) _ _
  have equiv (t) (ht : t∈K) (u) (hu : u∈K) (ne : t≠u) :
      (∑ p : Equiv.Perm V,(c t*g t p)*(c u*g u p))=0 := by
    have sco (p : Equiv.Perm V) : (c t*g t p)*(c u*g u p) = (c t*c u)*(g t p*g u p) := by ring
    simp only [sco,←mul_sum,orth t ht u hu ne,mul_zero]
  have e := Harmonic.combine_energy K (fun i p => c i*g i p) equiv
  let nb := ((S.card+1:ℕ):ℚ)
  have nn : 0 ≤ nb := by dsimp [nb];positivity
  have each (t) (ht : t∈K) : nb*(∑ p : Equiv.Perm V,(c t*g t p)^2) ≤
      (Fintype.card (Equiv.Perm V):ℚ)*(((k-2*t+1:ℕ):ℚ)*(c t)^2/dimension k t*(T t).card) := by
    by_cases em : T t=∅
    · simp [g,em]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have st : S.card≤t := (card_le_card (contains t x hx)).trans_eq x.2.property
    have en := Star.restricted_energy hk (ok t ht) S st (T t) (contains t)
    have price := Star.price (ok t ht) st
    have dp := dimension_pos (ok t ht)
    let N := (Fintype.card (Equiv.Perm V):ℚ)
    let b := ((k-2*t+1:ℕ):ℚ)
    have z1 := mul_le_mul_of_nonneg_left en (show 0 ≤ nb*(c t)^2 by positivity)
    have z2 := mul_le_mul_of_nonneg_right price (show 0 ≤ N*(c t)^2*(T t).card by positivity)
    change nb*Star.gamma k t S.card ≤ b at price
    change nb*(c t)^2*(dimension k t*(∑ p : Equiv.Perm V,(g t p)^2)) ≤ nb*(c t)^2*(N*Star.gamma k t S.card*(T t).card) at z1
    change nb*Star.gamma k t S.card*(N*(c t)^2*(T t).card) ≤ b*(N*(c t)^2*(T t).card) at z2
    change nb*(∑ p : Equiv.Perm V,(c t*g t p)^2) ≤ N*(b*(c t)^2/dimension k t*(T t).card)
    simp only [mul_pow,←mul_sum]
    apply le_of_mul_le_mul_right (a:=dimension k t) _ dp
    field_simp [dp.ne']
    <;> nlinarith only [z1,z2]
  have sub : (∑ p∈U,(∑ t∈K,c t*g t p)^2) ≤ ∑ p : Equiv.Perm V,(∑ t∈K,c t*g t p)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)
  have bound := sum_le_sum each
  rw [←mul_sum,←mul_sum] at bound
  have h := (mul_le_mul_of_nonneg_left (sub.trans_eq e) nn).trans bound
  have all := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (U.card:ℚ))
  have cs := mul_le_mul_of_nonneg_left (Harmonic.cs U (fun p => ∑ t∈K,c t*g t p)) nn
  change nb*(∑ p∈U,∑ t∈K,c t*g t p)^2 ≤ _
  nlinarith only [cs,all]
end MatchingRectangleFloor.LayerOrbit

namespace MatchingRectangleFloor.PermFiber
open Finset LayerOrbit Values
variable {V : Type} [Fintype V] [DecidableEq V]

theorem star_socket (j w : V) {k : ℕ} (hk : Fintype.card (Rest j)=k) (K : Finset ℕ)
    (ok : ∀ t∈K,2*t≤k) (c : ℕ → ℚ) (U : Finset (Equiv.Perm V)) (T : ℕ → Finset (Finset V × Finset V))
    (E : Finset V) (we : w∈E) (incl : ∀ t,∀ z∈T t,E⊆z.2) (hu : ∀ p∈U,p j=w)
    (hc : ∀ t,∀ z∈T t,j∉z.1 ∧ w∈z.2 ∧ z.1.card=t ∧ z.2.card=t+1) :
    (E.card:ℚ)*(∑ p∈U,∑ t∈K,c t*(∑ z∈T t,profile k t ((moveSet p z.1)∩z.2).card))^2 ≤
      (Fintype.card (Equiv.Perm (Rest j)):ℚ)*U.card*(∑ t∈K,((k-2*t+1:ℕ):ℚ)*(c t)^2/dimension k t*(T t).card) := by
  classical
  obtain ⟨S,rfl⟩ := parameterize (fun p : Fiber j w => p.val) U (by
    intro p hp
    exact ⟨⟨p,hu p hp⟩,rfl⟩)
  have ex (t : ℕ) := parameterize (placed j w (t:=t)) (T t) (by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hc t z hz
    exact placed_exists j w z.1 z.2 h₁ h₂ h₃ h₄)
  choose B eq using ex
  let star := markedImages j w E
  have sub (t) (x) (hx : x∈B t) : star⊆x.2.val := by
    apply images_included j w E x
    apply incl t
    rw [←eq]
    exact mem_image_of_mem _ hx
  have e := star_capacity hk K ok B c star sub (S.image (chart j w))
  rw [show star.card+1=E.card from images_size j w E we] at e
  rw [sum_image (fun _ _ _ _ h => (chart j w).injective h),
      card_image_of_injective _ (chart j w).injective] at e
  rw [sum_image (fun _ _ _ _ h => Subtype.ext h),card_image_of_injective _ Subtype.val_injective]
  have paid (t : ℕ) : (T t).card=(B t).card := by rw [←eq,card_image_of_injective _ (placed_inj j w t)]
  have scores (p : Fiber j w) (t : ℕ) :
      (∑ z∈T t,profile k t ((moveSet p.val z.1)∩z.2).card) =
      ∑ x∈B t,pairScore k t (chart j w p) x := by
    rw [←eq,sum_image (fun _ _ _ _ h => placed_inj j w t h)]
    apply sum_congr rfl
    exact fun x _ => congrArg (profile k t) (score j w p x.1.val x.2.val)
  simpa only [scores,paid] using e
end MatchingRectangleFloor.PermFiber

namespace MatchingRectangleFloor.Partition
open Finset Harmonic
variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
local notation "R" => Equiv.Perm V
local notation "C" => Finset V × Finset V

theorem compressed_sockets (B : Finset C) (ell : R → C → L) (ans : L → V)
    (rect : IsRectangle B ell) (weight : R → C → ℚ) (cost : C → ℚ) (N : ℚ)
    (cn : ∀ z,0≤cost z) (nn : 0≤N)
    (ok : ∀ p,∀ c∈B,ans (ell p c)∉c.1 ∧ p (ans (ell p c))∈c.2)
    (socket : ∀ j w : V,∀ (U : Finset R) (T : Finset C) (E : Finset V), w∈E → (∀ z∈T,E⊆z.2) → T⊆B →
      (∀ p∈U,p j=w) → (∀ z∈T,j∉z.1 ∧ w∈z.2) →
      (E.card:ℚ)*(∑ p∈U,∑ z∈T,weight p z)^2 ≤ N*U.card*(∑ z∈T,cost z)) :
    (∑ p : R,∑ z∈B,weight p z)^2 ≤ (Fintype.card L : ℚ)*N*
      ((Fintype.card R : ℚ)*(∑ z∈B,cost z)) := by
  classical
  let U := rows B ell
  let T := cols B ell
  let color := fun l (p : R) => p (ans l)
  let E := fun l => (U l).image (color l)
  let S := fun l (w : V) => (U l).filter (fun p => color l p=w)
  let f := fun l w => ∑ p∈S l w,∑ c∈T l,weight p c
  let v := fun l => ∑ z∈T l,cost z
  have fits {l} {p : R} {z : C} (hp : p∈U l) (hc : z∈T l) : ans l∉z.1 ∧ color l p∈z.2 := by
    simpa only [active rect hp hc,color] using ok p z (mem_filter.mp hc).1
  have single (l : L) (w : V) (hw : w∈E l) :
      ((E l).card:ℚ)*(f l w)^2 ≤ N*((S l w).card:ℚ)*v l := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hw
    refine socket (ans l) w (S l w) (T l) (E l) hw ?_ (filter_subset _ _) ?_ ?_
    · intro z hz u hu
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
      exact (fits hq hz).2
    · intro q hq;exact (mem_filter.mp hq).2
    · intro z hz;rw [←he];exact fits hp hz
  have line (l : L) : (∑ w∈E l,f l w)^2 ≤ N*(∑ w∈E l,((S l w).card:ℚ))*v l := by
    have h := sum_le_sum (fun w hw => single l w hw)
    rw [←mul_sum,←sum_mul,←mul_sum] at h
    exact (cs (E l) (f l)).trans h
  have lsum := sum_le_sum (s:=(univ : Finset L)) (fun l _ => line l)
  have translate (l : L) : N*(∑ w∈E l,((S l w).card:ℚ))*v l = N*((∑ w∈E l,((S l w).card:ℚ))*v l) := by ring
  simp only [translate,←mul_sum] at lsum
  have scaled := mul_le_mul_of_nonneg_left lsum (show (0:ℚ)≤Fintype.card L by positivity)
  have cap := cs (univ : Finset L) (fun l => ∑ w∈E l,f l w)
  rw [card_univ] at cap
  have full := cap.trans scaled
  have mass (l : L) : (∑ w∈E l,f l w) = ∑ p∈U l,∑ c∈T l,weight p c :=
    split (U l) (color l) (fun p => ∑ c∈T l,weight p c)
  have cnt (l : L) : (∑ w∈E l,((S l w).card : ℚ))=(U l).card := by
    simpa [S,E,nsmul_eq_mul] using split (U l) (color l) (fun _ => (1:ℚ))
  have totals : (∑ l,((U l).card:ℚ)*v l)=(Fintype.card R:ℚ)*(∑ z∈B,cost z) := by
    simpa [U,T,v,nsmul_eq_mul] using total rect (fun _ z => cost z)
  simpa only [mul_assoc,mass,cnt,totals,show (∑ l,∑ p∈U l,∑ c∈T l,weight p c)=_ from total rect weight] using full
end MatchingRectangleFloor.Partition

namespace MatchingRectangleFloor.PairProfiles
open Finset LayerOrbit Values PermFiber SubsetHistogram
theorem Game.compressed_inequality {k : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game (k+1) L) (K : Finset ℕ) (ok : ∀ t∈K,2*t≤k) (c : ℕ → ℚ) :
    ((k+1:ℕ):ℚ)*(∑ t∈K,c t*((k+1).choose (t+1):ℚ)*alpha k t)^2 ≤
      (Fintype.card L :ℚ)*(∑ t∈K,((k-2*t+1:ℕ):ℚ)*(c t)^2/dimension k t*((k+1).choose t:ℚ)*((k+1).choose (t+1):ℚ)) := by
  classical
  let B := slabs (V:=V (k+1)) K
  let place := fun z : Col (k+1) => ((univ \ z.1),z.2)
  let ell := fun p z => G.leaf p (place z)
  let g := fun t (p : Equiv.Perm (V (k+1))) (z : Col (k+1)) => profile k t ((moveSet p z.1)∩z.2).card
  let cost := fun t => ((k-2*t+1:ℕ):ℚ)*(c t)^2/dimension k t
  let N := (Fintype.card (Equiv.Perm (V (k+1))):ℚ)
  let m := ((k+1:ℕ):ℚ)
  have hk : Fintype.card (V (k+1))=k+1 := Fintype.card_fin _
  have np : 0 < N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (V (k+1))))
  have mp : 0 < m := by dsimp [m];positivity
  have placed (z) (hz : z∈B) : Legal (place z) := by
    obtain ⟨tk,q⟩ := slab_mem.mp hz
    have h := ok _ tk
    simp only [Legal,place,comp_size,hk,q];omega
  have rect : Partition.IsRectangle B ell := fun p r z hz d hd he => G.rect p r _ _ (placed z hz) (placed d hd) he
  have valid (p) (z) (hz : z∈B) : G.ans (ell p z)∉z.1 ∧ p (G.ans (ell p z))∈z.2 := by
    have h := G.correct p (place z) (placed z hz)
    exact ⟨(mem_sdiff.mp h.1).2,h.2⟩
  have cn (z : Col (k+1)) : 0 ≤ cost z.1.card := by
    apply div_nonneg (by positivity)
    exact mul_nonneg (by positivity) (alpha_pos _ _).le
  have cap := Partition.compressed_sockets B ell G.ans rect (fun p z => c z.1.card*g z.1.card p z)
    (fun z => cost z.1.card) (N/m) cn (div_nonneg np.le mp.le) valid (fun j w U T E we inc TB hu hc => by
      let T' := fun t => T.filter (fun z => z.1.card=t)
      have hkr : Fintype.card (Rest j)=k := by have e := rest_card j;omega
      have eq : (Fintype.card (Equiv.Perm (Rest j)):ℚ)=N/m := by
        apply (eq_div_iff mp.ne').mpr
        have e := PermFiber.card j
        rw [hk] at e
        rw [mul_comm]
        dsimp only [N,m];exact_mod_cast e.symm
      have z := star_socket j w hkr K ok c U T' E we (fun _ z hz => inc z (mem_filter.mp hz).1) hu (fun t z hz => by
        obtain ⟨hm,he⟩ := mem_filter.mp hz
        have h := hc z hm
        exact ⟨h.1,h.2,he,he ▸ (slab_mem.mp (TB hm)).2⟩)
      have sums (p : Equiv.Perm (V (k+1))) :
          (∑ t∈K,c t*(∑ z∈T' t,g t p z))=(∑ z∈T,c z.1.card*g z.1.card p z) := by
        simp only [mul_sum]
        exact Partition.grade_sum T K (fun z => z.1.card) (fun t z => c t*g t p z)
          (fun z hz => (slab_mem.mp (TB hz)).1)
      have costs : (∑ t∈K,cost t*(T' t).card)=(∑ z∈T,cost z.1.card) := by
        have e := Partition.grade_sum T K (fun z => z.1.card) (fun t _ => cost t) (fun z hz => (slab_mem.mp (TB hz)).1)
        simpa [T',nsmul_eq_mul,mul_comm] using e
      change (E.card:ℚ)*(∑ p∈U,∑ t∈K,c t*(∑ z∈T' t,g t p z))^2 ≤ _*_*(∑ t∈K,cost t*(T' t).card) at z
      simpa only [sums,costs,eq] using z)
  have exp (p : Equiv.Perm (V (k+1))) :
      (∑ z∈B,c z.1.card*g z.1.card p z)=∑ t∈K,c t*((k+1).choose (t+1):ℚ)*alpha k t := by
    rw [←Partition.grade_sum B K (fun z => z.1.card) (fun t z => c t*g t p z) (fun z hz => (slab_mem.mp hz).1)]
    apply sum_congr rfl
    intro t ht
    simp only [B,slab_filter ht,←mul_sum,g,weighted_row hk (ok t ht),mul_assoc]
  have costall : (∑ z∈B,cost z.1.card)=
      ∑ t∈K,((k-2*t+1:ℕ):ℚ)*(c t)^2/dimension k t*((k+1).choose t:ℚ)*((k+1).choose (t+1):ℚ) := by
    rw [←Partition.grade_sum B K (fun z => z.1.card) (fun t _ => cost t) (fun z hz => (slab_mem.mp hz).1)]
    apply sum_congr rfl
    intro t ht
    simp [B,slab_filter ht,layer,hk,V,cost,nsmul_eq_mul] <;> ring
  simp only [exp,costall,sum_const,card_univ,nsmul_eq_mul] at cap
  let x := ∑ t∈K,c t*((k+1).choose (t+1):ℚ)*alpha k t
  let y := ∑ t∈K,((k-2*t+1:ℕ):ℚ)*(c t)^2/dimension k t*((k+1).choose t:ℚ)*((k+1).choose (t+1):ℚ)
  change (N*x)^2 ≤ (Fintype.card L:ℚ)*(N/m)*(N*y) at cap
  have one := mul_le_mul_of_nonneg_right cap mp.le
  have rg : (Fintype.card L:ℚ)*(N/m)*(N*y)*m = N^2*((Fintype.card L:ℚ)*y) := by field_simp [mp.ne'] <;> ring
  rw [rg] at one
  apply le_of_mul_le_mul_left (a:=N^2) _ (sq_pos_of_pos np)
  change N^2*(m*x^2) ≤ N^2*((Fintype.card L:ℚ)*y)
  nlinarith only [one]
end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles
open Finset HarmonicLayers LayerOrbit Values
theorem Game.star_levels {k : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game (k+1) L) :
    (∑ t∈range (k/2+1),((k+1).choose (t+1):ℚ)*(alpha k t)^2) ≤ Fintype.card L := by
  let K := range (k/2+1)
  let m := ((k+1:ℕ):ℚ)
  let A := fun t => ((k+1).choose t:ℚ)
  let B := fun t => ((k+1).choose (t+1):ℚ)
  let d := dimension k
  let a := alpha k
  let r := fun t => ((k-2*t+1:ℕ):ℚ)
  let c := fun t => d t*a t/(r t*A t)
  let x := fun t => c t*B t*a t
  have ok (t) (ht : t∈K) : 2*t≤k := by have := mem_range.mp ht;omega
  have dp (t) (ht : t∈K) : 0 < d t := dimension_pos (ok t ht)
  have Ap (t) (ht : t∈K) : 0 < A t := by
    have z := ok t ht
    dsimp [A];exact_mod_cast Nat.choose_pos (by omega : t≤k+1)
  have Bp (t) (ht : t∈K) : 0 < B t := by
    have z := ok t ht
    dsimp [B];exact_mod_cast Nat.choose_pos (by omega : t+1≤k+1)
  have rp (t : ℕ) : 0 < r t := by dsimp [r];positivity
  have xp (t) (ht : t∈K) : 0 < x t :=
    mul_pos (mul_pos (div_pos (mul_pos (dp t ht) (alpha_pos k t)) (mul_pos (rp _) (Ap t ht))) (Bp t ht)) (alpha_pos k t)
  have eq (t) (ht : t∈K) : r t*(c t)^2/d t*A t*B t=x t := by
    dsimp only [x,c]
    field_simp [(dp t ht).ne',(Ap t ht).ne',(rp t).ne'] <;> ring
  have mix := G.compressed_inequality K ok c
  change m*(∑ t∈K,x t)^2 ≤ (Fintype.card L:ℚ)*(∑ t∈K,r t*(c t)^2/d t*A t*B t) at mix
  rw [sum_congr rfl eq] at mix
  have pos : 0 < ∑ t∈K,x t := sum_pos' (fun t ht => (xp t ht).le) ⟨0,by simp [K],xp 0 (by simp [K])⟩
  have weak : m*(∑ t∈K,x t)≤(Fintype.card L:ℚ) := by
    apply le_of_mul_le_mul_right (a:=(∑ t∈K,x t)) _ pos
    nlinarith only [mix]
  have val (t) (ht : t∈K) : m*x t=B t*(a t)^2 := by
    have h := ok t ht
    let den := ((k-t+1:ℕ):ℚ)
    have dz : den≠0 := by dsimp [den];positivity
    have cp : m*(k.choose t:ℚ)=A t*den := by
      have eq1 := choose_factorials k t (by omega)
      have eq2 := choose_factorials (k+1) t (by omega)
      have neq : k+1-t=(k-t)+1 := by omega
      rw [neq,Nat.factorial_succ (k-t),Nat.factorial_succ k] at eq2
      dsimp only [m,A,den]
      exact_mod_cast (show (k+1)*k.choose t=(k+1).choose t*(k-t+1) by
        apply Nat.eq_of_mul_eq_mul_right (show 0<t.factorial*(k-t).factorial by positivity)
        calc
          _ = (k+1)*(k.choose t*t.factorial*(k-t).factorial) := by ring
          _ = _ := by rw [eq1,←eq2];ring)
    have da : a t*den=r t := div_mul_cancel₀ _ dz
    have rel : m*d t=r t*A t := by
      change m*((k.choose t:ℚ)*a t)=_
      calc
        _ = (m*(k.choose t:ℚ))*a t := by ring
        _ = _ := by rw [cp];nlinarith only [congrArg (fun q : ℚ => q*A t) da]
    dsimp only [x,c]
    field_simp [(rp t).ne',(Ap t ht).ne'] <;> nlinarith only [congrArg (fun q : ℚ => q*(B t*(a t)^2)) rel]
  rw [mul_sum, sum_congr rfl val] at weak
  exact weak
end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.SignMoments
open Finset
theorem second_split (k : ℕ) : mass k (fun t => |sign k t|^2)=
    2*(∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^2) := by
  have formula (t : ℕ) (ht : t≤k) : |sign k t|^2=(part k t)^2+(part k (k-t))^2 := by
    by_cases e : 2*t≤k
    · have c : 0 ≤ sign k t := by apply sub_nonneg.mpr;exact_mod_cast e
      simp only [abs_of_nonneg c,part,Nat.sub_eq_zero_of_le (show k≤2*(k-t) by omega),Nat.cast_zero,zero_pow (by decide : 2≠0),add_zero]
      rw [Nat.cast_sub e];push_cast;rfl
    · have c : sign k t ≤ 0 := by apply sub_nonpos.mpr;exact_mod_cast (by omega : k≤2*t)
      rw [abs_of_nonpos c]
      simp only [part,Nat.sub_eq_zero_of_le (show k≤2*t by omega),Nat.cast_zero,zero_pow (by decide : 2≠0),zero_add]
      rw [Nat.cast_sub (by omega : 2*(k-t)≤k)]
      push_cast [Nat.cast_sub ht]
      dsimp [sign];ring
  have add : mass k (fun t => |sign k t|^2) = mass k (fun t => (part k t)^2) +
      mass k (fun t => (part k (k-t))^2) := by
    unfold mass
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    dsimp only
    rw [formula t (by have := mem_range.mp ht;omega),mul_add]
  rw [add,mass_flip k (fun t => (part k t)^2)]
  have tail : mass k (fun t => (part k t)^2)=∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^2 := by
    symm
    apply sum_subset (range_mono (by omega))
    intro t ht h
    have z := mem_range.mp ht
    have z' : k/2+1≤t := by simpa using h
    simp [part, Nat.sub_eq_zero_of_le (by omega : k≤2*t)]
  rw [tail]
  ring

end MatchingRectangleFloor.SignMoments

namespace MatchingRectangleFloor.PairProfiles
open Finset Values SignMoments
theorem Game.star_depth {k : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game (k+1) L) : 2^k ≤ 4*(k+1)*Fintype.card L := by
  by_cases zk : k=0
  · subst k
    have : Nonempty L := ⟨G.leaf 1 (∅,∅)⟩
    have hp := Fintype.card_pos (α:=L)
    simp only [pow_zero,zero_add,mul_one]
    nlinarith only [hp,Nat.mul_le_mul hp hp]
  let m := ((k+1:ℕ):ℚ)
  have mp : 0 < m := by dsimp [m];positivity
  have low (t : ℕ) : ((k-2*t:ℕ):ℚ) ≤ m*alpha k t := by
    let q := ((k-t+1:ℕ):ℚ)
    have qp : 0 < q := by dsimp [q];positivity
    have qm : q ≤ m := by dsimp [q,m];exact_mod_cast (by omega : k-t+1≤k+1)
    have e : alpha k t*q=((k-2*t+1:ℕ):ℚ) := div_mul_cancel₀ _ qp.ne'
    nlinarith only [e,mul_le_mul_of_nonneg_left qm (alpha_pos k t).le,
      show ((k-2*t:ℕ):ℚ) ≤ ((k-2*t+1:ℕ):ℚ) by exact_mod_cast Nat.le_succ (k-2*t)]
  have pa : (∑ t∈range (k/2+1),(k.choose t:ℚ)*((k-2*t:ℕ):ℚ)^2) ≤ m^2*(Fintype.card L:ℚ) := by
    have each (t : ℕ) : (k.choose t:ℚ)*((k-2*t:ℕ):ℚ)^2 ≤ m^2*((k.choose t:ℚ)*(alpha k t)^2) := by
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (low t) 2) (by positivity : 0 ≤ (k.choose t:ℚ))
      nlinarith only [z]
    have all := sum_le_sum (s:=range (k/2+1)) (fun t _ => each t)
    rw [←mul_sum] at all
    have cmp (t : ℕ) : (k.choose t:ℚ)*(alpha k t)^2 ≤ ((k+1).choose (t+1):ℚ)*(alpha k t)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (show k.choose t ≤ (k+1).choose (t+1) by rw [Nat.choose_succ_succ];omega)
    exact all.trans (mul_le_mul_of_nonneg_left ((sum_le_sum (fun t _ => cmp t)).trans G.star_levels) (by positivity))
  have pr : (∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^2) ≤ ((k+1:ℕ):ℝ)^2*(Fintype.card L:ℝ) := by
    dsimp only [m] at pa
    dsimp only [part]
    exact_mod_cast pa
  have je := second_split k
  simp only [sq_abs,variance] at je
  have small : ((k+1:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : k+1≤2*k)
  have impact := mul_le_mul_of_nonneg_right small (show 0 ≤ 2*((k+1:ℕ):ℝ)*(Fintype.card L:ℝ) by positivity)
  have fin : (2:ℝ)^k ≤ 4*((k+1:ℕ):ℝ)*(Fintype.card L:ℝ) := by
    apply le_of_mul_le_mul_right (a:=(k:ℝ)) _ (by exact_mod_cast Nat.pos_of_ne_zero zk)
    nlinarith only [je,pr,impact]
  exact_mod_cast fin

theorem Game.one_log_depth {k d h : ℕ} (G : Game (k+1) (Fin (2^d))) (hh : k+1 ≤ 2^h) :
    k ≤ d+h+2 := by
  have cnt := G.star_depth
  rw [Fintype.card_fin] at cnt
  have cap : 2^k ≤ 2^(d+h+2) := calc
    _ ≤ 4*(k+1)*2^d := cnt
    _ ≤ 4*(2^h)*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = _ := by rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_add];congr 1;omega
  by_contra! e
  have s : (d+h+2)+1≤k := by omega
  have z := (Nat.pow_le_pow_right (by decide : 0<2) s).trans cap
  rw [pow_succ] at z
  have p : 0<2^(d+h+2) := by positivity
  omega
end MatchingRectangleFloor.PairProfiles
namespace MatchingRectangleFloor.Alternating
open Finset Values HarmonicLayers
theorem row (k t : ℕ) (ht : 2*t≤k) :
    (∑ i∈range (t+1),(t.choose i:ℚ)*((-1:ℚ)^(t-i)*profile k t i))=1 := by
  let F := ((k-t).factorial:ℚ)
  let A := ((k-2*t+1:ℕ):ℚ)
  let B := ((k-t+1:ℕ):ℚ)
  have fn : F ≠ 0 := by dsimp [F];positivity
  have bn : B ≠ 0 := by dsimp [B];positivity
  have pt (i) (hi : i∈range (t+1)) :
      A*((t.choose i:ℚ)*((k-t).choose (t-i):ℚ)*(weight k t i:ℚ)^2) =
      (B*F^2)*((t.choose i:ℚ)*((-1:ℚ)^(t-i)*profile k t i)) := by
    have h := cancel_weight k t i ht (by have := mem_range.mp hi;omega)
    have z : ((k-t).choose (t-i):ℚ)*(weight k t i:ℚ)=(-1:ℚ)^(t-i)*F := by
      dsimp only [F];exact_mod_cast h
    change _ = B*F^2*((t.choose i:ℚ)*((-1:ℚ)^(t-i)*(A/B/F*(weight k t i:ℚ))))
    field_simp [bn,fn] <;> linear_combination A*(t.choose i:ℚ)*(weight k t i:ℚ)*z
  have sum := sum_congr (s₁:=range (t+1)) rfl pt
  rw [←mul_sum,←mul_sum] at sum
  have e := square_sum k t ht
  change A*_ = B*F^2 at e
  rw [e] at sum
  apply mul_left_cancel₀ (a:=B*F^2) (mul_ne_zero bn (pow_ne_zero _ fn))
  simpa only [mul_one] using sum.symm

abbrev Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

instance instCube : ∀ n, Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd Bool (Cube n) _ (instCube n)

def pol : (n : ℕ) → Cube n → ℚ
  | 0,_ => 1
  | n+1,x => (if x.1 then -1 else 1)*pol n x.2

def dist : (n : ℕ) → Cube n → Cube n → ℕ
  | 0,_,_ => 0
  | n+1,x,y => dist n x.2 y.2 + if x.1=y.1 then 0 else 1

theorem sq_pol (n : ℕ) (x : Cube n) : pol n x*pol n x=1 := by
  induction n with
  | zero => norm_num [pol,dist]
  | succ n ih =>
    dsimp only [pol]
    cases x.1 <;> simp [ih,mul_mul_mul_comm]

theorem dist_pol (n : ℕ) (x y : Cube n) : (-1:ℚ)^(dist n x y)=pol n x*pol n y := by
  induction n with
  | zero => norm_num [pol,dist]
  | succ n ih =>
    simp only [dist,pol,pow_add,ih]
    cases x.1 <;> cases y.1 <;> simp <;> ring

theorem mass_step (n : ℕ) (f : ℕ → ℚ) :
    (∑ i∈range (n+2),((n+1).choose i:ℚ)*f i)=
       ∑ i∈range (n+1),(n.choose i:ℚ)*(f i+f (i+1)) := by
  rw [←SignMoments.shift_sum (fun i => ((n+1).choose i:ℚ)*f i) (n+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,mul_add,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  have switch := SignMoments.shift_sum (fun i => (n.choose i:ℚ)*f i) (n+1)
  rw [sum_range_succ (fun i => (n.choose i:ℚ)*f i) (n+1)] at switch
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,zero_mul,add_zero] at switch
  linarith only [switch]

theorem distances (n : ℕ) (x : Cube n) (f : ℕ → ℚ) :
    (∑ y : Cube n,f (dist n x y))=∑ i∈range (n+1),(n.choose i:ℚ)*f i := by
  induction n generalizing f with
  | zero => simp [dist,Cube]
  | succ n ih =>
    rw [mass_step]
    change (∑ y : Bool × Cube n,f (dist (n+1) x y))=_
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    dsimp only [dist]
    cases x.1 <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,add_zero]
    all_goals rw [ih x.2 f,ih x.2 (fun i => f (i+1))]
    all_goals simp only [mul_add,sum_add_distrib] <;> ring

def gram (k t : ℕ) (x y : Cube t) := profile k t (t-dist t x y)

theorem cube_row (k t : ℕ) (ht : 2*t≤k) (x : Cube t) :
    (∑ y : Cube t,gram k t x y*pol t y)=pol t x := by
  have id (y : Cube t) : gram k t x y*pol t y =
      pol t x*(profile k t (t-dist t x y)*(-1)^(dist t x y)) := by
    rw [dist_pol]
    dsimp only [gram]
    linear_combination -(profile k t (t-dist t x y)*pol t y)*(sq_pol t x)
  rw [sum_congr rfl (fun y _ => id y),←mul_sum,distances t x (fun i => profile k t (t-i)*(-1)^i)]
  have rev : (∑ i∈range (t+1),(t.choose i:ℚ)*(profile k t (t-i)*(-1)^i)) =
      ∑ i∈range (t+1),(t.choose i:ℚ)*((-1:ℚ)^(t-i)*profile k t i) := by
    apply sum_bij' (fun i _ => t-i) (fun i _ => t-i)
    · intro i _;apply mem_range.mpr;omega
    · intro i _;apply mem_range.mpr;omega
    · intro i hi;have := mem_range.mp hi;omega
    · intro i hi;have := mem_range.mp hi;omega
    · intro i hi;have u := mem_range.mp hi
      rw [Nat.choose_symm (by omega : i≤t),show t-(t-i)=i by omega];ring
  rw [rev,row k t ht,mul_one]
end MatchingRectangleFloor.Alternating

namespace MatchingRectangleFloor.Alternating
open Finset
theorem positive_half {I : Type} [Fintype I] [DecidableEq I] (P : I → I → ℚ) (s : I → ℚ)
    (symmetric : ∀ i j,P i j=P j i) (eigen : ∀ i,(∑ j,P i j*s j)=s i)
    (signed : ∀ i,s i=1 ∨ s i= -1) (balanced : (∑ i,s i)=0) (quad : 0 ≤ ∑ i,∑ j,P i j) :
    let T := univ.filter (fun i => s i=1)
    (T.card:ℚ) ≤ 2*∑ i∈T,∑ j∈T,P i j := by
  classical
  let T := univ.filter (fun i => s i=1)
  let f := fun i => if s i=1 then (1:ℚ) else 0
  let v := fun i => ∑ j,P i j
  have one (i) : 2*f i=1+s i := by
    rcases signed i with u|u <;> norm_num [f,u]
  have square (i) : s i*s i=1 := by rcases signed i with u|u <;> rw [u] <;> norm_num
  have inner (i) : 2*(∑ j,P i j*f j) = v i+s i := by
    calc
      _ = ∑ j,P i j*(2*f j) := by rw [mul_sum];apply sum_congr rfl;intros;ring
      _ = _ := by simp only [one,mul_add,mul_one,sum_add_distrib,eigen,v]
  have row (i) : 4*(f i*∑ j,P i j*f j) = v i+s i*v i+s i+1 := by
    have z : 4*(f i*∑ j,P i j*f j) = (2*f i)*(2*(∑ j,P i j*f j)) := by ring
    rw [z,one,inner]
    nlinarith only [square i]
  have adj : (∑ i,s i*v i)=0 := by
    simp only [v,mul_sum]
    rw [sum_comm]
    have z (j) : (∑ i,s i*P i j)=s j := by
      simpa only [symmetric _ j,mul_comm (s _) (P j _)] using eigen j
    simp only [z,balanced]
  have k := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ => row i)
  simp only [←mul_sum,sum_add_distrib,adj,balanced,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at k
  have eq : (∑ i,f i*∑ j,P i j*f j)=∑ i∈T,∑ j∈T,P i j := by
    simp [f,T,mul_ite,ite_mul,Finset.sum_filter]
  have cnt := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ => one i)
  simp only [←mul_sum,sum_add_distrib,balanced,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at cnt
  have cf : (∑ i,f i)=(T.card:ℚ) := by simp [T,f]
  rw [cf] at cnt
  rw [eq] at k
  change 0 ≤ ∑ i,v i at quad
  dsimp only
  change (T.card:ℚ) ≤ _
  linarith only [k,cnt,quad]
end MatchingRectangleFloor.Alternating

namespace MatchingRectangleFloor.Alternating
open Finset Values LayerOrbit
variable {V : Type} [Fintype V] [DecidableEq V]

def tail {n : ℕ} (q : Fin (n+1) × Bool ↪ V) : Fin n × Bool ↪ V where
  toFun z := q (z.1.succ,z.2)
  inj' := by
    intro x y h
    have e := q.injective h
    exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst e)) (congrArg (fun a : Fin (n+1) × Bool => a.2) e)

def vertices : (n : ℕ) → (Fin n × Bool ↪ V) → Cube n → Finset V
  | 0,_,_ => ∅
  | n+1,q,x => insert (q (0,x.1)) (vertices n (tail q) x.2)

theorem from_pair (n : ℕ) (q : Fin n × Bool ↪ V) (x : Cube n) {w : V} (hm : w∈vertices n q x) :
    ∃ c, q c=w := by
  induction n with
  | zero => simp [vertices] at hm
  | succ n ih =>
    rcases mem_insert.mp hm with rfl|inTail
    · exact ⟨_,rfl⟩
    · obtain ⟨c,eq⟩ := ih _ _ inTail
      exact ⟨(c.1.succ,c.2),eq⟩

theorem fresh {n : ℕ} (q : Fin (n+1) × Bool ↪ V) (b : Bool) (x : Cube n) :
    q (0,b) ∉ vertices n (tail q) x := by
  intro hm
  obtain ⟨c,e⟩ := from_pair n (tail q) x hm
  have eq := q.injective e
  exact (Fin.succ_ne_zero c.1) (congrArg (fun z : Fin (n+1) × Bool => z.1) eq)

theorem vertices_card (n : ℕ) (q : Fin n × Bool ↪ V) (x : Cube n) : (vertices n q x).card=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vertices,card_insert_of_notMem (fresh q x.1 x.2),ih]

theorem dist_le (n : ℕ) (x y : Cube n) : dist n x y ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [dist];split <;> have := ih x.2 y.2 <;> omega

theorem dist_eq_zero (n : ℕ) (x y : Cube n) (z : dist n x y=0) : x=y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    dsimp only [dist] at z
    by_cases h : x.1=y.1
    · rw [if_pos h,add_zero] at z
      exact Prod.ext h (ih _ _ z)
    · simp [h] at z

theorem vertices_overlap (n : ℕ) (q : Fin n × Bool ↪ V) (x y : Cube n) :
    ((vertices n q x) ∩ (vertices n q y)).card=n-dist n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u := fresh q x.1 y.2
    have v := fresh q y.1 x.2
    have d := dist_le n x.2 y.2
    dsimp only [vertices,dist]
    by_cases h : x.1=y.1
    · have e (a : V) (A B : Finset V) : insert a A∩insert a B=insert a (A∩B) := by
        ext w;simp [or_and_left]
      rw [h,e,card_insert_of_notMem (by intro hh;exact v (mem_inter.mp hh).1),ih]
      simp;omega
    · have xy : q (0,x.1)≠q (0,y.1) := fun e => h (congrArg Prod.snd (q.injective e))
      have e : insert (q (0,x.1)) (vertices n (tail q) x.2)∩insert (q (0,y.1)) (vertices n (tail q) y.2)
          = vertices n (tail q) x.2∩vertices n (tail q) y.2 := by
        ext w
        by_cases a : w=q (0,x.1)
        · subst w;simp [xy,u]
        by_cases b : w=q (0,y.1)
        · subst w;simp [Ne.symm xy,v]
        · simp [a,b]
      rw [if_neg h,e,ih]
      omega

def point (n : ℕ) (q : Fin n × Bool ↪ V) (x : Cube n) : Level V n :=
  ⟨vertices n q x,vertices_card n q x⟩

theorem point_inj (n : ℕ) (q : Fin n × Bool ↪ V) : Function.Injective (point n q) := by
  intro x y e
  have eq : vertices n q x=vertices n q y := congrArg Subtype.val e
  have d := dist_le n x y
  have o := vertices_overlap n q x y
  rw [eq,inter_self,vertices_card] at o
  exact dist_eq_zero n _ _ (by omega)

theorem entry (k t : ℕ) (q : Fin t × Bool ↪ V) (x y : Cube t) :
    matrix (profile k t) (point t q x).val (point t q y).val=gram k t x y := by
  simp only [matrix,point,vertices_overlap,gram]

theorem nonneg_gram {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k) (q : Fin t × Bool ↪ V) :
    0 ≤ ∑ x : Cube t, ∑ y : Cube t,gram k t x y := by
  have s : 0≤∑ u : Level V t,(∑ x : Cube t,matrix (profile k t) (point t q x).val u.val)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have eq (u : Level V t) :
      (∑ x : Cube t,matrix (profile k t) (point t q x).val u.val)^2 =
      ∑ x : Cube t,∑ y : Cube t,matrix (profile k t) (point t q x).val u.val * matrix (profile k t) u.val (point t q y).val := by
    simp only [pow_two,sum_mul,mul_sum,matrix_symm (profile k t) u.val]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp only [eq] at s
  rw [sum_comm] at s
  have one (x : Cube t) :
      (∑ u : Level V t,∑ y : Cube t,matrix (profile k t) (point t q x).val u.val*matrix (profile k t) u.val (point t q y).val)
      = ∑ y : Cube t,gram k t x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    exact (Star.kernel_square hk ht (point t q x) (point t q y)).trans (entry _ _ q x y)
  simpa only [one] using s
end MatchingRectangleFloor.Alternating

namespace MatchingRectangleFloor.Alternating
open Finset LayerOrbit Values
theorem cube_sign (n : ℕ) (x : Cube n) : pol n x=1 ∨ pol n x= -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih x.2 with e|e <;> cases h : x.1 <;> simp [pol,h,e]

theorem balanced_cube {n : ℕ} (hn : 0<n) : (∑ x : Cube n,pol n x)=0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (∑ x : Bool × Cube n,pol (n+1) x)=0
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [pol]

theorem gram_symm (k t : ℕ) (x y : Cube t) : gram k t x y=gram k t y x := by
  have h (n : ℕ) (x y : Cube n) : dist n x y=dist n y x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases e : x.1=y.1
      · simp [dist,e,ih x.2 y.2]
      · simp [dist,e,Ne.symm e,ih x.2 y.2]
  simp only [gram,h _ x y]

def prodGram (k t s : ℕ) (x y : Cube t × Cube (t-s)) :=
  gram k t x.1 y.1 * gram (k-s) (t-s) x.2 y.2
def prodSign (t s : ℕ) (x : Cube t × Cube (t-s)) := pol t x.1*pol (t-s) x.2
noncomputable def plus (t s : ℕ) : Finset (Cube t × Cube (t-s)) := univ.filter (fun x => prodSign t s x=1)

theorem plus_nonempty {t s : ℕ} : (plus t s).Nonempty := by
  have e (n : ℕ) : ∃ x : Cube n,pol n x=1 := by
    induction n with
    | zero => exact ⟨(),rfl⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨(false,x),by simp [pol,hx]⟩
  obtain ⟨x,hx⟩ := e t
  obtain ⟨y,hy⟩ := e (t-s)
  refine ⟨(x,y),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change pol t x*pol (t-s) y=1
  rw [hx,hy,one_mul]

theorem prod_energy {k t s : ℕ} (ht : 2*t≤k) (st : s≤t) (tp : 0<t)
    (ap : 0 ≤ ∑ x : Cube t, ∑ y : Cube t,gram k t x y)
    (bp : 0 ≤ ∑ x : Cube (t-s), ∑ y : Cube (t-s),gram (k-s) (t-s) x y) :
    ((plus t s).card:ℚ) ≤ 2*∑ x∈plus t s,∑ y∈plus t s,prodGram k t s x y := by
  classical
  have ht' : 2*(t-s)≤k-s := by omega
  apply positive_half (prodGram k t s) (prodSign t s)
  · intro x y;simp only [prodGram,gram_symm k t x.1 y.1,gram_symm (k-s) (t-s) x.2 y.2]
  · intro x
    rw [Fintype.sum_prod_type]
    have eq (i : Cube t) (j : Cube (t-s)) : prodGram k t s x (i,j)*prodSign t s (i,j) =
        (gram k t x.1 i*pol t i)*(gram (k-s) (t-s) x.2 j*pol (t-s) j) := by dsimp [prodGram,prodSign];ring
    simp only [eq,←mul_sum,←sum_mul,cube_row k t ht,cube_row (k-s) (t-s) ht']
    <;> rfl
  · intro x;rcases cube_sign t x.1 with a|a <;> rcases cube_sign (t-s) x.2 with b|b <;> norm_num [prodSign,a,b]
  · rw [Fintype.sum_prod_type];simp only [prodSign,←mul_sum,←sum_mul,balanced_cube tp,zero_mul]
  · simp only [Fintype.sum_prod_type,prodGram,←mul_sum,←sum_mul]
    exact mul_nonneg ap bp
end MatchingRectangleFloor.Alternating

namespace MatchingRectangleFloor.Alternating
open Finset Star LayerOrbit Values
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def pair_coords (t : ℕ) (enough : 2*t ≤ Fintype.card V) : Fin t × Bool ↪ V := by
  have c : Fintype.card (Fin t × Bool) ≤ Fintype.card V := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm t 2] using enough
  let e : Fin (Fintype.card (Fin t × Bool)) ↪ Fin (Fintype.card V) :=
    ⟨Fin.castLE c,fun a b eq => Fin.ext (congrArg (fun v : Fin (Fintype.card V) => v.val) eq)⟩
  exact ((Fintype.equivFin _).toEmbedding.trans e).trans (Fintype.equivFin V).symm.toEmbedding

theorem columns {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k) (tp : 0<t)
    (S : Finset V) (st : S.card≤t) :
    ∃ T : Finset (Pair V t), T.Nonempty ∧ (∀ x∈T,S⊆x.2.val) ∧
       (Fintype.card (Equiv.Perm V):ℚ)*gamma k t S.card*T.card ≤
       2*dimension k t*(∑ p : Equiv.Perm V,(∑ x∈T,pairScore k t p x)^2) := by
  classical
  let s := S.card
  let N := (Fintype.card (Equiv.Perm V):ℚ)
  let R := Cube t × Cube (t-s)
  let T := plus t s
  have hk' : Fintype.card (Outside S)=k-s := (remaining_card S).trans (congrArg (fun n => n-s) hk)
  have ht' : 2*(t-s)≤k-s := by dsimp [s];omega
  let q : Fin t × Bool ↪ V := pair_coords _ (ht.trans_eq hk.symm)
  let r : Fin (t-s) × Bool ↪ Outside S := pair_coords _ (ht'.trans_eq hk'.symm)
  let place := fun x : R => liftPair S st (point t q x.1,point (t-s) r x.2)
  have pin : Function.Injective place := by
    intro x y e
    have h := liftPair_inj S st e
    exact Prod.ext (point_inj _ q (congrArg (fun z => z.1) h)) (point_inj _ r (congrArg (fun z => z.2) h))
  refine ⟨T.image place,(plus_nonempty.image place),?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact subset_union_left
  have m (x y : R) : dimension k t*(∑ p : Equiv.Perm V,pairScore k t p (place x)*pairScore k t p (place y)) =
      N*gamma k t s*prodGram k t s x y := by
    have e := kernel_cov hk ht (place x) (place y)
    let z := vertices (t-s) r
    have h : matrix (profile k t) (grow S (z x.2)) (grow S (z y.2)) =
        gamma k t s*gram (k-s) (t-s) x.2 y.2 := by
      rw [matrix,grow_olap,compress ht st ((card_le_card inter_subset_left).trans_eq (vertices_card _ _ x.2))]
      dsimp only [z,gram];rw [vertices_overlap]
    change _ = N*(matrix (profile k t) (point t q x.1).val (point t q y.1).val*
        matrix (profile k t) (grow S (z x.2)) (grow S (z y.2))) at e
    rw [entry,h] at e
    dsimp only [prodGram]
    nlinarith only [e]
  let g := fun (p : Equiv.Perm V) (x : R) => pairScore k t p (place x)
  have area : dimension k t*(∑ p : Equiv.Perm V,(∑ x∈T,g p x)^2) =
      N*gamma k t s*(∑ x∈T,∑ y∈T,prodGram k t s x y) := by
    simp only [pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    have rev (i : Equiv.Perm V) : pairScore k t i (place a)*pairScore k t i (place b) =
        pairScore k t i (place b)*pairScore k t i (place a) := mul_comm _ _
    simpa only [g,mul_sum,rev] using m a b
  have low := prod_energy ht st tp (nonneg_gram hk ht q) (nonneg_gram hk' ht' r)
  have sa := mul_le_mul_of_nonneg_left low (show 0 ≤ N*gamma k t s by exact mul_nonneg (by dsimp [N];positivity) (div_nonneg (alpha_pos _ _).le (alpha_pos _ _).le))
  simp only [sum_image (fun _ _ _ _ e => pin e),card_image_of_injective _ pin]
  change N*gamma k t s*T.card ≤ 2*dimension k t*(∑ p : Equiv.Perm V,(∑ x∈T,g p x)^2)
  nlinarith only [sa,area]
end MatchingRectangleFloor.Alternating
namespace MatchingRectangleFloor.ProjectionSupport
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
def action (P : I → I → ℚ) (f : I → ℚ) (i : I) := ∑ j,P i j*f j

theorem norm (P : I → I → ℚ) (f : I → ℚ) (sym : ∀ i j,P i j=P j i)
    (square : ∀ i j,(∑ b,P i b*P b j)=P i j) :
    (∑ i,(action P f i)^2)=∑ i,f i*action P f i := by
  have expand (a : I) : (action P f a)^2=∑ i,∑ j,P i a*P a j*(f i*f j) := by
    simp only [action,pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sym i a]
    ring
  rw [sum_congr rfl (fun a _ => expand a)]
  simp only [action,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [←sum_mul,square]
  apply sum_congr rfl
  intro j _
  ring

theorem lift_eigen (P : I → I → ℚ) (f : I → ℚ) (e : ℚ) (eig : e=0 ∨ e=1)
    (sym : ∀ i j,P i j=P j i) (square : ∀ i j,(∑ b,P i b*P b j)=P i j)
    (support : ∀ i,f i≠0 → action P f i=e*f i) :
    ∀ i, action P f i=e*f i := by
  let v := action P f
  have local_eq (i : I) : f i*v i=e*(f i)^2 := by
    by_cases z : f i=0
    · simp [z]
    · change f i*action P f i=_
      rw [support i z];ring
  have mass := norm P f sym square
  change (∑ i,(v i)^2)=∑ i,f i*v i at mass
  simp only [local_eq,←mul_sum] at mass
  have zero : (∑ i,(v i-e*f i)^2)=0 := by
    have expand (i) : (v i-e*f i)^2=(v i)^2-2*e*(f i*v i)+e^2*(f i)^2 := by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,local_eq,←mul_sum,mass]
    rcases eig with z|z <;> rw [z] <;> ring
  intro i
  have bound := single_le_sum (s:=univ) (fun j _ => sq_nonneg (v j-e*f j)) (mem_univ i)
  rw [zero] at bound
  change v i=e*f i
  nlinarith only [bound,sq_nonneg (v i-e*f i)]
end MatchingRectangleFloor.ProjectionSupport
namespace MatchingRectangleFloor.Alternating
open Finset LayerOrbit Values HarmonicLayers ProjectionSupport
variable {V : Type} [Fintype V] [DecidableEq V]

theorem even_terms (n : ℕ) : (∑ i∈range (2*n),(-1:ℚ)^i)=0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega,sum_range_succ,sum_range_succ,ih,pow_succ]
    ring

theorem middle_zero (t : ℕ) (odd : ∃ u,t=2*u+1) (x : Cube t) :
    (∑ y : Cube t,gram (2*t) t x y)=0 := by
  dsimp only [gram]
  rw [distances t x (fun i => profile (2*t) t (t-i))]
  have each (i) (hz : i∈range (t+1)) :
      (t.choose i:ℚ)*profile (2*t) t (t-i)=alpha (2*t) t * (-1:ℚ)^i := by
    have it := mem_range.mp hz
    have h := cancel_weight (2*t) t (t-i) (by omega) (by omega)
    rw [show 2*t-t=t by omega,show t-(t-i)=i by omega] at h
    have z : (t.choose i:ℚ)*(weight (2*t) t (t-i):ℚ)=(-1:ℚ)^i*(t.factorial:ℚ) := by exact_mod_cast h
    rw [profile,show 2*t-t=t by omega]
    field_simp [Nat.factorial_ne_zero]
    <;> linear_combination (alpha (2*t) t)*z
  rw [sum_congr rfl each,←mul_sum]
  obtain ⟨u,rfl⟩ := odd
  rw [show 2*u+1+1=2*(u+1) by omega,even_terms,mul_zero]

def liftFn (t : ℕ) (q : Fin t × Bool ↪ V) (h : Cube t → ℚ) (u : Level V t) :=
  ∑ x : Cube t, if point t q x=u then h x else 0

theorem lift_inside (t : ℕ) (q : Fin t × Bool ↪ V) (h : Cube t → ℚ) (x : Cube t) :
    liftFn t q h (point t q x)=h x := by classical simp [liftFn,(point_inj t q).eq_iff]

theorem lift_eval (k t : ℕ) (q : Fin t × Bool ↪ V) (h : Cube t → ℚ) (u : Level V t) :
    action (fun i j : Level V t => matrix (profile k t) i.val j.val) (liftFn t q h) u =
       ∑ x : Cube t,matrix (profile k t) u.val (point t q x).val*h x := by
  classical
  simp only [action,liftFn,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [mul_ite,mul_zero]
  simp

theorem lift_all {k t : ℕ} (hk : Fintype.card V=k) (ht : 2*t≤k) (q : Fin t × Bool ↪ V)
    (h : Cube t → ℚ) (e : ℚ) (binary : e=0 ∨ e=1)
    (eig : ∀ x : Cube t,(∑ y,gram k t x y*h y)=e*h x) (u : Level V t) :
    (∑ y : Cube t,matrix (profile k t) u.val (point t q y).val*h y)=e*liftFn t q h u := by
  classical
  rw [←lift_eval]
  apply lift_eigen _ _ _ binary (fun i j => matrix_symm _ i.val j.val)
    (fun i j => Star.kernel_square hk ht i j) _ u
  intro i non
  by_cases found : ∃ x,point t q x=i
  · obtain ⟨x,rfl⟩ := found
    rw [lift_eval,lift_inside]
    simpa only [entry] using eig x
  · exfalso
    apply non
    exact sum_eq_zero (fun x _ => if_neg (fun eq => found ⟨x,eq⟩))

/-- Twice the true positive-column score at the odd middle layer is the signed
common-transversal count on the two actual coordinate pairings. -/
theorem middle_score {t : ℕ} (hk : Fintype.card V=2*t) (odd : ∃ u,t=2*u+1)
    (q r : Fin t × Bool ↪ V) :
    2*(∑ x : Cube t,∑ y : Cube t, if pol t x*pol t y=1 then
        matrix (profile (2*t) t) (point t q x).val (point t r y).val else 0) =
    ∑ x : Cube t,pol t x*liftFn t r (pol t) (point t q x) := by
  let G := fun x y => matrix (profile (2*t) t) (point t q x).val (point t r y).val
  have same (x y : Cube t) : 2*(if pol t x*pol t y=1 then G x y else 0)=G x y+pol t x*(G x y*pol t y) := by
    rcases cube_sign t x with a|a <;> rcases cube_sign t y with b|b <;> rw [a,b] <;> norm_num <;> ring
  have trivial (x : Cube t) : (∑ y : Cube t,G x y)=0 := by
    have z := lift_all hk (le_refl _) r (fun _ => 1) 0 (Or.inl rfl) (fun z => by simp [middle_zero _ odd z]) (point t q x)
    simpa only [G,mul_one,zero_mul] using z
  have alt (x : Cube t) : (∑ y : Cube t,G x y*pol t y)=liftFn t r (pol t) (point t q x) := by
    have z := lift_all hk (le_refl _) r (pol t) 1 (Or.inr rfl) (fun z => by simpa only [one_mul] using cube_row _ _ (le_refl _) z) (point t q x)
    simpa only [G,one_mul] using z
  change 2*(∑ x : Cube t,∑ y : Cube t,if pol t x*pol t y=1 then G x y else 0)=_
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  simp only [same,sum_add_distrib,←mul_sum,trivial,zero_add,alt]
end MatchingRectangleFloor.Alternating
namespace MatchingRectangleFloor.Alternating
open Finset LayerOrbit Values
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def common (t : ℕ) (q r : Fin t × Bool ↪ V) : Finset (Cube t × Cube t) :=
  univ.filter (fun a => point t q a.1=point t r a.2)

theorem common_sign {t : ℕ} (q r : Fin t × Bool ↪ V) {a b : Cube t × Cube t}
    (ha : a∈common t q r) (hb : b∈common t q r) :
    pol t a.1*pol t a.2=pol t b.1*pol t b.2 := by
  have A : vertices t q a.1=vertices t r a.2 := congrArg Subtype.val (mem_filter.mp ha).2
  have B : vertices t q b.1=vertices t r b.2 := congrArg Subtype.val (mem_filter.mp hb).2
  have u := vertices_overlap t q a.1 b.1
  rw [A,B,vertices_overlap] at u
  have d : dist t a.1 b.1=dist t a.2 b.2 := by have := dist_le t a.1 b.1;have := dist_le t a.2 b.2;omega
  have e := congrArg (fun j : ℕ => (-1:ℚ)^j) d
  change (-1:ℚ)^(dist t a.1 b.1)=(-1:ℚ)^(dist t a.2 b.2) at e
  rw [dist_pol,dist_pol] at e
  rcases cube_sign t a.1 with a1|a1 <;> rcases cube_sign t a.2 with a2|a2 <;>
    rcases cube_sign t b.1 with b1|b1 <;> rcases cube_sign t b.2 with b2|b2 <;> norm_num [a1,a2,b1,b2] at e <;> norm_num [a1,a2,b1,b2]

theorem score_card {t : ℕ} (hk : Fintype.card V=2*t) (odd : ∃ u,t=2*u+1)
    (q r : Fin t × Bool ↪ V) :
    |2*(∑ x : Cube t,∑ y : Cube t,if pol t x*pol t y=1 then
        matrix (profile (2*t) t) (point t q x).val (point t r y).val else 0)| =
      ((common t q r).card:ℚ) := by
  classical
  rw [middle_score hk odd]
  let T := common t q r
  let z := fun a : Cube t × Cube t => pol t a.1*pol t a.2
  have sum : (∑ x : Cube t,pol t x*liftFn t r (pol t) (point t q x)) = ∑ a∈T,z a := by
    simp only [T,common,Finset.sum_filter,Fintype.sum_prod_type,z,liftFn,mul_sum,mul_ite,mul_zero]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases p : point t q a=point t r b
    · simp [p]
    · simp [p,Ne.symm p]
  rw [sum]
  change |∑ a∈T,z a| = (T.card:ℚ)
  by_cases e : T=∅
  · simp [e]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr e
  have rep (b) (hb : b∈T) : z b=z a := common_sign q r hb ha
  rw [sum_congr rfl rep,sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rcases cube_sign t a.1 with a1|a1 <;> rcases cube_sign t a.2 with a2|a2 <;> simp [z,a1,a2,T]
end MatchingRectangleFloor.Alternating

namespace MatchingRectangleFloor.PerfectColor
variable {V : Type} [Fintype V]

def walk (f : V → V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => f (walk f v n)
theorem commutes (f : V → V) (v : V) (n : ℕ) : walk f (f v) n=f (walk f v n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,ih]
theorem join (f : V → V) (v : V) (l n : ℕ) : walk f (walk f v l) n=walk f v (l+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih
theorem inj_walk {f : V → V} (inj : Function.Injective f) (n : ℕ) : Function.Injective (fun v => walk f v n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih => exact inj.comp ih

def orbit (f : V → V) : Setoid V where
  r x y := ∃ l r,walk f x l=walk f y r
  iseqv := {
    refl := fun x => ⟨0,0,rfl⟩
    symm := fun ⟨l,r,e⟩ => ⟨r,l,e.symm⟩
    trans := by
      rintro x y z ⟨l,r,e⟩ ⟨i,j,d⟩
      refine ⟨l+i,j+r,?_⟩
      rw [←join,e,join,Nat.add_comm r i,←join,d,join]
  }
theorem apart {a b : V → V} (aa : ∀ x,a (a x)=x) (bb : ∀ x,b (b x)=x)
    (na : ∀ x,a x≠x) (nb : ∀ x,b x≠x) (v : V) :
    ¬ (orbit (b ∘ a)).r (a v) v := by
  let f := b ∘ a
  have ai : Function.Injective a := fun x y e => by simpa only [aa] using congrArg a e
  have bi : Function.Injective b := fun x y e => by simpa only [bb] using congrArg b e
  have fi : Function.Injective f := bi.comp ai
  have flip (x) : f (a (f x))=a x := by simp [f,aa,bb]
  have never (n : ℕ) (x : V) : a x≠walk f x n := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      intro hit
      rcases n with _|n
      · exact na x hit
      rcases n with _|n
      · exact nb (a x) hit.symm
      apply ih n (by omega) (f x)
      apply fi
      rw [flip,hit,commutes]
      rfl
  rintro ⟨l,r,e⟩
  change walk f (a v) l=walk f v r at e
  by_cases le : l≤r
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le le
    rw [hu,Nat.add_comm l u,←join] at e
    exact never u v (inj_walk fi l e)
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : r≤l)
    rw [hu,Nat.add_comm r u,←join] at e
    apply never u (a v)
    rw [aa];exact (inj_walk fi r e).symm

def Good (a b : V → V) (z : V → Bool) := (∀ x,z (a x)= !(z x)) ∧ (∀ x,z (b x)= !(z x))

theorem colorable {a b : V → V} (aa : ∀ x,a (a x)=x) (bb : ∀ x,b (b x)=x)
    (na : ∀ x,a x≠x) (nb : ∀ x,b x≠x) : ∃ z, Good a b z := by
  classical
  let f := b ∘ a
  let O := Quotient (orbit f)
  let orb : V → O := Quotient.mk _
  letI : Fintype O := Fintype.ofSurjective orb (fun x => Quotient.inductionOn x (fun v => ⟨v,rfl⟩))
  let rank := (Fintype.equivFin O) ∘ orb
  have tick (v) : rank (f v)=rank v := congrArg (Fintype.equivFin O) (Quotient.sound ⟨0,1,rfl⟩)
  have distinct (v) : rank (a v)≠rank v := by
    intro h;exact apart aa bb na nb v (Quotient.exact ((Fintype.equivFin O).injective h))
  let z := fun v => decide (rank v < rank (a v))
  have yes (v) : z (a v)= !(z v) := by
    dsimp only [z];rw [aa]
    by_cases e : rank v < rank (a v)
    · simp [e,not_lt_of_ge e.le]
    · simp [e,lt_of_le_of_ne (le_of_not_gt e) (distinct v)]
  have flip (v) : f (a (f v))=a v := by simp [f,aa,bb]
  have pass (v) : z (f v)=z v := by
    have er := tick (a (f v))
    rw [flip] at er
    dsimp only [z];rw [tick,←er]
  refine ⟨z,yes,?_⟩
  intro v
  have h := pass (a v)
  simpa only [f,Function.comp_apply,aa,yes] using h

def incident (a b : V → V) (v w : V) : Prop := w=a v ∨ w=b v
abbrev Parts (a b : V → V) := Quot (incident a b)
noncomputable instance partFinite (a b : V → V) : Fintype (Parts a b) := by
  classical
  exact Fintype.ofSurjective (Quot.mk (incident a b)) (fun x => Quot.inductionOn x (fun v => ⟨v,rfl⟩))

noncomputable def colorEquiv (a b : V → V) (z : V → Bool) (valid : Good a b z) :
    {f : V → Bool // Good a b f} ≃ (Parts a b → Bool) where
  toFun g := Quot.lift (fun v => xor (g.val v) (z v)) (by
    intro x y e
    rcases e with rfl|rfl
    · rw [g.property.1,valid.1];cases g.val x <;> cases z x <;> rfl
    · rw [g.property.2,valid.2];cases g.val x <;> cases z x <;> rfl)
  invFun g := ⟨fun v => xor (g (Quot.mk _ v)) (z v),by
    constructor
    · intro v
      have eq : (Quot.mk _ v : Parts a b)=Quot.mk _ (a v) := Quot.sound (Or.inl rfl)
      dsimp only
      rw [←eq,valid.1];cases g (Quot.mk _ v) <;> cases z v <;> rfl
    · intro v
      have eq : (Quot.mk _ v : Parts a b)=Quot.mk _ (b v) := Quot.sound (Or.inr rfl)
      dsimp only
      rw [←eq,valid.2];cases g (Quot.mk _ v) <;> cases z v <;> rfl⟩
  left_inv g := by
    apply Subtype.ext;funext v
    change xor (xor (g.val v) (z v)) (z v)=g.val v
    cases g.val v <;> cases z v <;> rfl
  right_inv g := by
    funext x
    induction x using Quot.ind with
    | _ v =>
      change xor (xor (g (Quot.mk _ v)) (z v)) (z v)=g (Quot.mk _ v)
      cases g (Quot.mk _ v) <;> cases z v <;> rfl

theorem exact_count {a b : V → V} (aa : ∀ x,a (a x)=x) (bb : ∀ x,b (b x)=x)
    (na : ∀ x,a x≠x) (nb : ∀ x,b x≠x) :
    Nat.card {z : V → Bool // Good a b z}=2^Fintype.card (Parts a b) := by
  classical
  obtain ⟨z,h⟩ := colorable aa bb na nb
  rw [Nat.card_congr (colorEquiv a b z h),Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
end MatchingRectangleFloor.PerfectColor

namespace MatchingRectangleFloor.Alternating
open Finset Values LayerOrbit PerfectColor
variable {V : Type} [Fintype V] [DecidableEq V]
def atBit : (t : ℕ) → Cube t → Fin t → Bool
  | 0,_ => Fin.elim0
  | t+1,x => Fin.cons x.1 (atBit t x.2)
def pack : (t : ℕ) → (Fin t → Bool) → Cube t
  | 0,_ => ()
  | t+1,z => (z 0,pack t (Fin.tail z))

theorem unpack (t : ℕ) (h : Fin t → Bool) : atBit t (pack t h)=h := by
  induction t with
  | zero => funext i;exact Fin.elim0 i
  | succ t ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change atBit t (pack t (Fin.tail h)) j=h j.succ
      rw [ih];rfl

theorem repack (t : ℕ) (x : Cube t) : pack t (atBit t x)=x := by
  induction t with
  | zero => exact Subsingleton.elim _ _
  | succ t ih =>
    apply Prod.ext
    · rfl
    · change pack t (atBit t x.2)=x.2
      exact ih x.2

theorem read_point (t : ℕ) (q : Fin t × Bool ↪ V) (x : Cube t) (i : Fin t) (b : Bool) :
    q (i,b) ∈ vertices t q x ↔ atBit t x i=b := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [vertices,mem_insert]
      simp only [fresh q b x.2,or_false]
      change q (0,b)=q (0,x.1) ↔ x.1=b
      simp [q.injective.eq_iff,eq_comm]
    · rw [vertices,mem_insert]
      have hz : q (j.succ,b)≠q (0,x.1) := fun e => Fin.succ_ne_zero j (congrArg Prod.fst (q.injective e))
      rw [or_iff_right hz]
      exact ih (tail q) _ j

def flip {t : ℕ} (q : Fin t × Bool ≃ V) (v : V) : V := q ((q.symm v).1, !(q.symm v).2)
theorem flip_twice {t : ℕ} (q : Fin t × Bool ≃ V) (v : V) : flip q (flip q v)=v := by simp [flip]
theorem flip_changes {t : ℕ} (q : Fin t × Bool ≃ V) (v : V) : flip q v≠v := by
  intro eq
  have z := congrArg (fun a => (q.symm a).2) eq
  simp only [flip,Equiv.symm_apply_apply] at z
  cases h : (q.symm v).2 <;> simp [h] at z

def paint {t : ℕ} (q : Fin t × Bool ≃ V) (x : Cube t) (v : V) : Bool := decide (v∈vertices t q.toEmbedding x)
def unpaint {t : ℕ} (q : Fin t × Bool ≃ V) (z : V → Bool) := pack t (fun i => z (q (i,true)))
theorem paint_read {t : ℕ} (q : Fin t × Bool ≃ V) (x : Cube t) (i : Fin t) (b : Bool) :
    paint q x (q (i,b))=decide (atBit t x i=b) := by
  change decide (q.toEmbedding (i,b)∈vertices t q.toEmbedding x)=_
  simp only [read_point]

theorem paint_flips {t : ℕ} (q : Fin t × Bool ≃ V) (x : Cube t) (v : V) : paint q x (flip q v)= !(paint q x v) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := q.surjective v
  simp only [flip,Equiv.symm_apply_apply,paint_read]
  cases b <;> cases atBit t x i <;> rfl

theorem recover {t : ℕ} (q : Fin t × Bool ≃ V) (x : Cube t) : unpaint q (paint q x)=x := by
  unfold unpaint
  have e (i : Fin t) : paint q x (q (i,true))=atBit t x i := by rw [paint_read];cases atBit t x i <;> rfl
  simpa only [e] using repack t x

theorem represent {t : ℕ} (q : Fin t × Bool ≃ V) (z : V → Bool) (op : ∀ v,z (flip q v)= !(z v)) :
    paint q (unpaint q z)=z := by
  funext v
  obtain ⟨⟨i,b⟩,rfl⟩ := q.surjective v
  simp only [paint_read,unpaint,unpack]
  have e := op (q (i,true))
  simp only [flip,Equiv.symm_apply_apply,Bool.not_true] at e
  cases b <;> cases h : z (q (i,true)) <;> simp_all

noncomputable def common_colors {t : ℕ} (q r : Fin t × Bool ≃ V) :
    ↥(common t q.toEmbedding r.toEmbedding) ≃ {z : V → Bool // Good (flip q) (flip r) z} where
  toFun a := ⟨paint q a.val.1,paint_flips q _,by
    have h : vertices t q.toEmbedding a.val.1=vertices t r.toEmbedding a.val.2 :=
      congrArg Subtype.val (mem_filter.mp a.property).2
    simpa only [paint,h] using paint_flips r a.val.2⟩
  invFun g := ⟨(unpaint q g.val,unpaint r g.val),mem_filter.mpr ⟨mem_univ _,by
    apply Subtype.ext
    ext v
    change v∈vertices t q.toEmbedding (unpaint q g.val) ↔ v∈vertices t r.toEmbedding (unpaint r g.val)
    have e := congrFun ((represent q g.val g.property.1).trans (represent r g.val g.property.2).symm) v
    change decide _=decide _ at e
    by_cases fp : v∈vertices t q.toEmbedding (unpaint q g.val) <;> by_cases fr : v∈vertices t r.toEmbedding (unpaint r g.val) <;> simp_all⟩⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · exact recover q _
    · have eq : paint q a.val.1=paint r a.val.2 := by
        have h : vertices t q.toEmbedding a.val.1=vertices t r.toEmbedding a.val.2 :=
          congrArg Subtype.val (mem_filter.mp a.property).2
        funext v;simp only [paint,h]
      change unpaint r (paint q a.val.1)=a.val.2
      rw [eq,recover]
  right_inv g := Subtype.ext (represent q g.val g.property.1)

theorem cycle_score {t : ℕ} (hk : Fintype.card V=2*t) (odd : ∃ u,t=2*u+1)
    (q r : Fin t × Bool ≃ V) :
    |2*(∑ x : Cube t,∑ y : Cube t,if pol t x*pol t y=1 then
        matrix (profile (2*t) t) (point t q.toEmbedding x).val (point t r.toEmbedding y).val else 0)| =
      (2:ℚ)^Fintype.card (Parts (flip q) (flip r)) := by
  rw [score_card hk odd]
  have e := (Nat.card_congr (common_colors q r)).trans (exact_count (flip_twice q) (flip_twice r) (flip_changes q) (flip_changes r))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at e
  exact_mod_cast e
end MatchingRectangleFloor.Alternating

namespace MatchingRectangleFloor.HalfExtrema
open Finset
variable {I : Type} [Fintype I]
def quad (P : I→I→ℚ) (f : I→ℚ) := ∑i,∑j,P i j*f i*f j
def half (s : I→ℚ) := fun x => (1+s x)/2
def Signs (s : I→ℚ) := ∀i,s i=1 ∨ s i= -1

theorem center (P : I→I→ℚ) (s : I→ℚ) (r : ℚ) (row : ∀i,(∑j,P i j)=r)
    (sym : ∀ i j,P i j=P j i) (bal : (∑i,s i)=0) :
    4*quad P (half s) = quad P (fun _ => 1)+quad P s := by
  have col (j : I) : (∑i,P i j)=r := by rw [←row j];apply sum_congr rfl;intro i _;exact sym i j
  have a : (∑i,∑j,P i j*s i)=0 := by simp only [←sum_mul,row,←mul_sum,bal,mul_zero]
  have b : (∑i,∑j,P i j*s j)=0 := by rw [sum_comm];simp only [←sum_mul,col,←mul_sum,bal,mul_zero]
  have exp (i j : I) : 4*(P i j*half s i*half s j)=P i j+P i j*s i+P i j*s j+P i j*s i*s j := by unfold half;ring
  simp only [quad,mul_sum,exp,sum_add_distrib,mul_one] at *
  linarith only [a,b]

theorem maximal (P : I→I→ℚ) (s c : I→ℚ) (hs : Signs s) (hc : Signs c)
    (pos : ∀i j,0<P i j*c i*c j) :
    quad P s ≤ quad P c ∧ (quad P s=quad P c → s=c ∨ s=fun i => -c i) := by
  classical
  let Z := fun i j => P i j*c i*c j-P i j*s i*s j
  have nn (i j : I) : 0≤Z i j := by
    have e := pos i j
    rcases hs i with si|si <;> rcases hs j with sj|sj <;> rcases hc i with ci|ci <;> rcases hc j with cj|cj <;>
      simp only [Z,si,sj,ci,cj,mul_neg,mul_one,neg_neg] at * <;> linarith
  have total : quad P c-quad P s=∑i,∑j,Z i j := by simp only [Z,quad,sum_sub_distrib]
  have cap : 0≤∑i,∑j,Z i j := sum_nonneg (fun i _ => sum_nonneg (fun j _ => nn i j))
  refine ⟨by linarith,?_⟩
  intro eq
  have zero (i j : I) : Z i j=0 := by
    have a := single_le_sum (s:=univ) (fun z _ => nn i z) (mem_univ j)
    have b := single_le_sum (s:=univ) (fun z _ => sum_nonneg (s:=univ) (fun w _ => nn z w)) (mem_univ i)
    linarith only [nn i j,a,b,total,eq]
  have pairwise (i j : I) : s i*s j=c i*c j := by
    have eq := zero i j
    have p := pos i j
    have ne : P i j≠0 := by rintro h;rw [h,zero_mul,zero_mul] at p;exact (lt_irrefl _ p)
    apply mul_left_cancel₀ ne
    dsimp only [Z] at eq
    linarith only [show P i j*(c i*c j)-P i j*(s i*s j)=0 by simpa only [mul_assoc] using eq]
  by_cases empty : IsEmpty I
  · exact Or.inl (funext (fun i => empty.false i |>.elim))
  · obtain ⟨i⟩ := not_isEmpty_iff.mp empty
    have all (j : I) : s i*s j=c i*c j := pairwise i j
    rcases hs i with a|a <;> rcases hc i with b|b
    · exact Or.inl (funext (fun j => by simpa [a,b] using all j))
    · exact Or.inr (funext (fun j => by simpa [a,b] using all j))
    · exact Or.inr (funext (fun j => by have q := all j;simp [a,b] at q;linarith))
    · exact Or.inl (funext (fun j => by simpa [a,b] using all j))

theorem half_maximal (P : I→I→ℚ) (s c : I→ℚ) (hs : Signs s) (hc : Signs c)
    (ps : ∀i j,0<P i j*c i*c j) (r : ℚ) (row : ∀i,(∑j,P i j)=r)
    (sym : ∀ i j,P i j=P j i) (bs : (∑i,s i)=0) (bc : (∑i,c i)=0) :
    quad P (half s) ≤ quad P (half c) ∧
    (quad P (half s)=quad P (half c) → s=c ∨ s=fun i => -c i) := by
  have h := maximal P s c hs hc ps
  have a := center P s r row sym bs
  have b := center P c r row sym bc
  exact ⟨by linarith only [h.1,a,b], fun eq => h.2 (by linarith only [a,b,eq])⟩
end MatchingRectangleFloor.HalfExtrema
namespace MatchingRectangleFloor.PhysicalHalf
open Finset LayerOrbit Values HarmonicLayers Alternating HalfExtrema
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def gridQ (k t : ℕ) (x y : Cube t×Cube t) :=
  gram k t x.1 y.1*gram k t x.2 y.2
noncomputable def checker (t : ℕ) (x : Cube t×Cube t) := pol t x.1*pol t x.2
noncomputable def observed (k t : ℕ) (q r : Fin t×Bool ↪ V) (s : (Cube t×Cube t)→ℚ) (p : Equiv.Perm V) :=
  ∑x : Cube t×Cube t,half s x*pairScore k t p (point t q x.1,point t r x.2)

theorem covariance (k t : ℕ) (ht : 2*t≤k) (hk : Fintype.card V=k)
    (q r : Fin t×Bool ↪ V) (s : (Cube t×Cube t)→ℚ) :
    dimension k t*(∑p : Equiv.Perm V,(observed k t q r s p)^2)=
      (Fintype.card (Equiv.Perm V):ℚ)*quad (gridQ k t) (half s) := by
  let place := fun x : Cube t×Cube t => (point t q x.1,point t r x.2)
  let g := fun p x => half s x*pairScore k t p (place x)
  have moment (x y : Cube t×Cube t) : dimension k t*(∑p : Equiv.Perm V,g p x*g p y)=
       (Fintype.card (Equiv.Perm V):ℚ)*(gridQ k t x y*half s x*half s y) := by
    have m := Star.kernel_cov hk ht (place x) (place y)
    change _*(∑p : Equiv.Perm V,_*_)= _*(matrix _ (point t q x.1).val (point t q y.1).val*matrix _ (point t r x.2).val (point t r y.2).val) at m
    simp only [entry] at m
    have terms (p : Equiv.Perm V) : g p x*g p y=(half s x*half s y)*(pairScore k t p (place x)*pairScore k t p (place y)) := by dsimp only [g];ring
    simp only [terms,←mul_sum,gridQ]
    linear_combination (half s x*half s y)*m
  change dimension k t*(∑p : Equiv.Perm V,(∑x,g p x)^2)=_
  simp only [quad,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have rev (p : Equiv.Perm V) : g p x*g p y=g p y*g p x := mul_comm _ _
  simpa only [mul_sum,rev] using moment x y

theorem gram_signed_pos (k t : ℕ) (ht : 2*t≤k) (x y : Cube t) :
    0<gram k t x y*(pol t x*pol t y) := by
  let j := Alternating.dist t x y
  have jt : j≤t := dist_le t x y
  have ep := cancel_weight k t (t-j) ht (by omega)
  rw [show t-(t-j)=j by omega] at ep
  have zz : ((k-t).choose j:ℚ)*(weight k t (t-j):ℚ)=(-1:ℚ)^j*((k-t).factorial:ℚ) := by exact_mod_cast ep
  have cp : (0:ℚ)<(k-t).choose j := by exact_mod_cast Nat.choose_pos (show j≤k-t by omega)
  have fn : (0:ℚ)<(k-t).factorial := by positivity
  have perm : (-1:ℚ)^j*(-1)^j=1 := by rw [←mul_pow];norm_num
  have sign := dist_pol t x y
  change (-1:ℚ)^j=_ at sign
  rw [←sign]
  change 0<(alpha k t/((k-t).factorial:ℚ)*(weight k t (t-j):ℚ))*(-1)^j
  have val : ((k-t).choose j:ℚ)*((alpha k t/((k-t).factorial:ℚ)*(weight k t (t-j):ℚ))*(-1)^j)=alpha k t := by
    field_simp [fn.ne']
    linear_combination (alpha k t*(-1:ℚ)^j)*zz + (alpha k t*((k-t).factorial:ℚ))*perm
  by_contra! no
  have bad := mul_nonpos_of_nonneg_of_nonpos cp.le no
  rw [val] at bad
  exact (not_le_of_gt (alpha_pos _ _)) bad

theorem max_physical (t k : ℕ) (ht : 2*(t+1)≤k) (hk : Fintype.card V=k)
    (q r : Fin (t+1)×Bool ↪ V) (s : (Cube (t+1)×Cube (t+1))→ℚ)
    (hs : Signs s) (balanced : (∑x,s x)=0) :
    (∑p : Equiv.Perm V,(observed k (t+1) q r s p)^2)≤
      ∑p : Equiv.Perm V,(observed k (t+1) q r (checker (t+1)) p)^2 ∧
    ((∑p : Equiv.Perm V,(observed k (t+1) q r s p)^2)=
      ∑p : Equiv.Perm V,(observed k (t+1) q r (checker (t+1)) p)^2 →
       s=checker (t+1) ∨ s=fun x => -checker (t+1) x) := by
  let n := t+1
  have row (x : Cube n) : (∑y,gram k n x y) = ∑i∈range (n+1),(n.choose i:ℚ)*profile k n (n-i) :=
    distances n x (fun i => profile k n (n-i))
  let a := ∑i∈range (n+1),(n.choose i:ℚ)*profile k n (n-i)
  have grid (x : Cube n×Cube n) : (∑y,gridQ k n x y)=a*a := by
    simp only [Fintype.sum_prod_type,gridQ,←mul_sum,row,←sum_mul,a]
  have sym (x y : Cube n×Cube n) : gridQ k n x y=gridQ k n y x := by
    exact congrArg₂ (·*·) (gram_symm k n _ _) (gram_symm k n _ _)
  have signs : Signs (checker n) := by
    intro x; rcases cube_sign n x.1 with a|a <;> rcases cube_sign n x.2 with b|b <;> simp [checker,a,b]
  have plus : (∑x : Cube n,pol n x)=0 := by
    change (∑x : Bool × Cube t,pol (t+1) x)=0
    simp [Fintype.sum_prod_type,Fintype.sum_bool,pol,sum_neg_distrib]
  have mean : (∑x,checker n x)=0 := by simp only [Fintype.sum_prod_type,checker,←mul_sum,plus,mul_zero,sum_const_zero]
  have pos (x y : Cube n×Cube n) : 0<gridQ k n x y*checker n x*checker n y := by
    have p := mul_pos (gram_signed_pos k n ht x.1 y.1) (gram_signed_pos k n ht x.2 y.2)
    simpa only [gridQ,checker,mul_assoc,mul_comm,mul_left_comm] using p
  have m := half_maximal (gridQ k n) s (checker n) hs signs pos (a*a) grid sym balanced mean
  have left := covariance k n ht hk q r s
  have right := covariance k n ht hk q r (checker n)
  have dp := dimension_pos ht
  have np : (0:ℚ)<Fintype.card (Equiv.Perm V) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply le_of_mul_le_mul_left (a:=dimension k n) _ dp
    rw [left,right]
    exact mul_le_mul_of_nonneg_left m.1 np.le
  · intro eq
    apply m.2
    apply mul_left_cancel₀ np.ne'
    rw [←left,←right,eq]
end MatchingRectangleFloor.PhysicalHalf
namespace MatchingRectangleFloor.EvenRadial
open Finset

theorem across (t r : ℕ) (h : r<t) : (r+1)*t.choose (r+1)=(t-r)*t.choose r := by
  have h0 := Nat.choose_mul_factorial_mul_factorial (show r≤t by omega)
  have h1 := Nat.choose_mul_factorial_mul_factorial (show r+1≤t by omega)
  have dx : t-r=(t-(r+1))+1 := by omega
  apply Nat.eq_of_mul_eq_mul_right (show 0<r.factorial*(t-(r+1)).factorial by positivity)
  calc
    _ = t.factorial := by rw [Nat.factorial_succ] at h1; simpa only [mul_comm,mul_assoc,mul_left_comm] using h1
    _ = _ := by rw [←h0,dx,Nat.factorial_succ];ring

theorem double_step (t r : ℕ) (h : r<t) :
    (2*r+1)*(2*t).choose (2*(r+1))*t.choose r =
      (2*t-2*r-1)*(2*t).choose (2*r)*t.choose (r+1) := by
  have a := across (2*t) (2*r) (by omega)
  have b := across (2*t) (2*r+1) (by omega)
  have c := across t r h
  rw [show 2*r+1+1=2*(r+1) by omega,show 2*t-(2*r+1)=2*t-2*r-1 by omega] at b
  rw [show 2*t-2*r=2*(t-r) by omega] at a
  apply Nat.eq_of_mul_eq_mul_right (show 0<2*(r+1) by omega)
  calc
    _ = (2*r+1)*((2*(r+1))*(2*t).choose (2*(r+1)))*t.choose r := by ring
    _ = (2*t-2*r-1)*((2*r+1)*(2*t).choose (2*r+1))*t.choose r := by rw [b];ring
    _ = (2*t-2*r-1)*(2*t).choose (2*r)*2*((t-r)*t.choose r) := by rw [a];ring
    _ = _ := by rw [←c];ring

def term (t r : ℕ) : ℚ := (-1)^r*((2*t).choose (2*r):ℚ)/(t.choose r:ℚ)

theorem consecutive (t r : ℕ) (h : r<t) :
    (2*(r:ℚ)+1)*term t (r+1) = -(2*(t:ℚ)-2*r-1)*term t r := by
  have hr : 0<t.choose r := Nat.choose_pos (by omega)
  have hs : 0<t.choose (r+1) := Nat.choose_pos (by omega)
  have e : (2*(r:ℚ)+1)*((2*t).choose (2*(r+1)):ℚ)*(t.choose r:ℚ)=
      ((2*t-2*r-1:ℕ):ℚ)*((2*t).choose (2*r):ℚ)*(t.choose (r+1):ℚ) := by exact_mod_cast double_step t r h
  rw [Nat.cast_sub (by omega : 1≤2*t-2*r),Nat.cast_sub (by omega : 2*r≤2*t)] at e
  push_cast at e
  unfold term
  rw [pow_succ]
  field_simp [ne_of_gt (show (0:ℚ)<t.choose r by exact_mod_cast hr),ne_of_gt (show (0:ℚ)<t.choose (r+1) by exact_mod_cast hs)]
  linear_combination -e

theorem boundary (t : ℕ) :
    2*(1-(t:ℚ))*(∑ r∈range (t+1),term t r)=1+(-1:ℚ)^t := by
  have tel (n : ℕ) (hn : n≤t) :
      2*(1-(t:ℚ))*(∑ r∈range n,term t r)=(2*(n:ℚ)-1)*term t n+term t 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have adj := consecutive t n (by omega)
      rw [sum_range_succ,mul_add,ih (by omega)]
      push_cast
      linear_combination -adj
  have zero : term t 0=1 := by simp [term]
  have last : term t t=(-1:ℚ)^t := by simp [term]
  rw [sum_range_succ,mul_add,tel t le_rfl,zero,last];ring

/-- The all-positive Krawtchouk column after eliminating paired signs.
For even t its denominator is 1−t², including t=0. -/
theorem even_endpoint (u : ℕ) :
    (1-(2*(u:ℚ))^2)*((∑ r∈range (2*u+1),term (2*u) r)/(2*u+1))=1 := by
  have e := boundary (2*u)
  rw [pow_mul] at e
  norm_num at e
  have p : (2*(u:ℚ)+1)≠0 := by positivity
  field_simp [p]
  linear_combination ((2*(u:ℚ)+1)/2)*e

theorem odd_endpoint (u : ℕ) :
    (∑ r∈range (2*u+2),term (2*u+1) r)=0 := by
  by_cases z : u=0
  · subst u;norm_num [term,sum_range_succ,Nat.choose]
  · have e := boundary (2*u+1)
    rw [pow_succ,pow_mul] at e
    norm_num at e
    exact e.resolve_left z
end MatchingRectangleFloor.EvenRadial
namespace MatchingRectangleFloor.EvenRadial
open Finset Polynomial
abbrev Poly := Polynomial ℚ
def kernel (t r : ℕ) : ℚ := (-1)^r/((t+1:ℚ)*(t.choose r:ℚ))
noncomputable def integral (t : ℕ) (P : Poly) := ∑ r∈range (t+1),kernel t r*P.coeff (2*r)

theorem up (t r : ℕ) (h : r≤t) : (r+1)*(t+1).choose (r+1)=(t+1)*t.choose r ∧
    (t+1-r)*(t+1).choose r=(t+1)*t.choose r := by
  have c : (r+1)*t.choose (r+1)=(t-r)*t.choose r := by
    by_cases e : r=t
    · subst r;simp
    · exact across t r (by omega)
  have step := across (t+1) r (by omega)
  have first : (r+1)*(t+1).choose (r+1)=(t+1)*t.choose r := by
    rw [Nat.choose_succ_succ]
    nlinarith only [c,congrArg (fun j : ℕ => j*t.choose r) (show t-r+r=t by omega)]
  exact ⟨first,step.symm.trans first⟩

theorem kernel_contract (t r : ℕ) (h : r≤t) :
    kernel (t+1) r-kernel (t+1) (r+1)=kernel t r := by
  obtain ⟨l,k⟩ := up t r h
  have root : (t:ℚ)+1>0 := by positivity
  have n : (t.choose r:ℚ)>0 := by exact_mod_cast Nat.choose_pos h
  have v : ((t+1).choose r:ℚ)>0 := by exact_mod_cast Nat.choose_pos (show r≤t+1 by omega)
  have w : ((t+1).choose (r+1):ℚ)>0 := by exact_mod_cast Nat.choose_pos (show r+1≤t+1 by omega)
  have lR : ((r:ℚ)+1)*((t+1).choose (r+1):ℚ)=((t:ℚ)+1)*(t.choose r:ℚ) := by exact_mod_cast l
  have kR : (((t+1-r:ℕ):ℚ))*((t+1).choose r:ℚ)=((t:ℚ)+1)*(t.choose r:ℚ) := by exact_mod_cast k
  rw [Nat.cast_sub (by omega : r≤t+1)] at kR
  push_cast at kR
  have iv : (1:ℚ)/((t+1).choose r:ℚ)=(t+1-r:ℚ)/(((t:ℚ)+1)*(t.choose r:ℚ)) :=
    (div_eq_div_iff (ne_of_gt v) (ne_of_gt (mul_pos root n))).mpr (by linarith only [kR])
  have iw : (1:ℚ)/((t+1).choose (r+1):ℚ)=(r+1:ℚ)/(((t:ℚ)+1)*(t.choose r:ℚ)) :=
    (div_eq_div_iff (ne_of_gt w) (ne_of_gt (mul_pos root n))).mpr (by linarith only [lR])
  simp only [one_div] at iv iw
  unfold kernel
  rw [pow_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,iv,iw]
  field_simp
  ring

theorem contraction (t : ℕ) (P : Poly) (top : P.coeff (2*(t+1))=0) :
    integral (t+1) ((1-X^2)*P)=integral t P := by
  let lost := fun r : ℕ => if r=0 then (0:ℚ) else P.coeff (2*(r-1))
  have c (r : ℕ) : ((1-X^2)*P).coeff (2*r)=P.coeff (2*r)-lost r := by
    cases r with
    | zero => simp [lost,sub_mul]
    | succ r =>
      simp only [sub_mul,one_mul,coeff_sub]
      change _=P.coeff (2*(r+1))-(if r+1=0 then 0 else P.coeff (2*(r+1-1)))
      rw [show 2*(r+1)=2*r+2 by ring,coeff_X_pow_mul]
      simp
  have l : (∑ r∈range (t+1+1),kernel (t+1) r*lost r)=∑ r∈range (t+1),kernel (t+1) (r+1)*P.coeff (2*r) := by
    rw [sum_range_succ'];simp [lost]
  have hi : (∑ r∈range (t+1+1),kernel (t+1) r*P.coeff (2*r))=∑ r∈range (t+1),kernel (t+1) r*P.coeff (2*r) := by
    rw [sum_range_succ,top,mul_zero,add_zero]
  unfold integral
  simp only [c,mul_sub,sum_sub_distrib]
  rw [l,hi,←sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  rw [←sub_mul,kernel_contract t r (by have := mem_range.mp hr;omega)]

noncomputable def signs (a d : ℕ) (s : ℚ) : Poly := (1-X^2)^a*(1+C s*X)^(2*d)
theorem removal (a d : ℕ) (s : ℚ) : integral (a+d) (signs a d s)=integral d (signs 0 d s) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have degree : (signs a d s).natDegree ≤ 2*(a+d) := by
      unfold signs
      have first : ((1:Poly)-X^2).natDegree≤2 := by compute_degree
      have last : ((1:Poly)+C s*X).natDegree≤1 := by compute_degree
      have one := natDegree_pow_le (p:=(1:Poly)-X^2) (n:=a)
      have two := natDegree_pow_le (p:=(1:Poly)+C s*X) (n:=2*d)
      apply (natDegree_mul_le ..).trans
      nlinarith only [one,two,Nat.mul_le_mul_left a first,Nat.mul_le_mul_left (2*d) last]
    have top := coeff_eq_zero_of_natDegree_lt (p:=signs a d s) (n:=2*((a+d)+1)) (by omega)
    have factorStep : signs (a+1) d s=(1-X^2)*signs a d s := by unfold signs;rw [pow_succ];ring
    rw [show a+1+d=(a+d)+1 by omega,factorStep,contraction _ _ top,ih]

theorem linear_expand (n : ℕ) (s : ℚ) :
    ((1:Poly)+C s*X)^n=∑ i∈range (n+1),C (s^i*(n.choose i:ℚ))*X^i := by
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro i _
  simp [mul_pow,Polynomial.C_pow];ring

theorem linear_coeff (n k : ℕ) (s : ℚ) :
    (((1:Poly)+C s*X)^n).coeff k=s^k*(n.choose k:ℚ) := by
  rw [linear_expand]
  have sums {J : Type} (T : Finset J) (f : J→Poly) : (∑ i∈T,f i).coeff k=∑ i∈T,(f i).coeff k := by
    classical
    induction T using Finset.induction_on with | empty => simp | insert i T hi ih => simp [hi,ih]
  simp only [sums,coeff_C_mul_X_pow]
  by_cases h : k≤n
  · simp [h,mem_range,show k<n+1 by omega,eq_comm]
  · simp [mem_range,show ¬k<n+1 by omega,Nat.choose_eq_zero_of_lt (by omega : n<k),eq_comm]

theorem oriented_end (d : ℕ) {s : ℚ} (sgn : s^2=1) :
    integral d (signs 0 d s)=(∑ r∈range (d+1),term d r)/(d+1) := by
  unfold integral
  rw [sum_div]
  apply sum_congr rfl
  intro r _
  rw [show signs 0 d s=((1:Poly)+C s*X)^(2*d) by simp [signs],linear_coeff,pow_mul,sgn,one_pow,one_mul]
  simp only [kernel,term,div_eq_mul_inv,mul_inv_rev];ring

theorem even_transform (a u : ℕ) {s : ℚ} (sgn : s^2=1) :
    (1-(2*(u:ℚ))^2)*integral (a+2*u) (signs a (2*u) s)=1 := by
  rw [removal,oriented_end _ sgn];push_cast;exact even_endpoint u

theorem odd_transform (a u : ℕ) {s : ℚ} (sgn : s^2=1) :
    integral (a+(2*u+1)) (signs a (2*u+1) s)=0 := by
  rw [removal,oriented_end _ sgn,odd_endpoint];simp
end MatchingRectangleFloor.EvenRadial

namespace MatchingRectangleFloor.EvenRadial
open Polynomial
theorem positive_majority (a d : ℕ) :
    ((1:Poly)-X)^a*(1+X)^(a+2*d)=signs a d 1 := by
  unfold signs
  rw [pow_add,←mul_assoc,←mul_pow]
  simp only [map_one,one_mul]
  rw [show ((1:Poly)-X)*(1+X)=1-X^2 by ring]
theorem negative_majority (a d : ℕ) :
    ((1:Poly)-X)^(a+2*d)*(1+X)^a=signs a d (-1) := by
  unfold signs
  rw [pow_add]
  rw [mul_right_comm,←mul_pow]
  simp only [map_neg,map_one,neg_one_mul]
  rw [show ((1:Poly)-X)*(1+X)=1-X^2 by ring,sub_eq_add_neg (1:Poly) X]

/-- The exact even Walsh coefficient depends only on the difference between the
numbers of opposite signs. -/
theorem full_even (t w u : ℕ) (hw : w≤2*t) (hd : t-w+(w-t)=2*u) :
    (1-(2*(u:ℚ))^2)*integral t (((1:Poly)-X)^w*(1+X)^(2*t-w))=1 := by
  by_cases lo : w≤t
  · have e : 2*t-w=w+2*(2*u) := by omega
    rw [e,positive_majority,show t=w+2*u by omega]
    exact even_transform w u (by norm_num : (1:ℚ)^2=1)
  · let a := 2*t-w
    have e : w=a+2*(2*u) := by dsimp [a];omega
    change _*integral t (((1:Poly)-X)^w*(1+X)^a)=_
    conv_lhs => arg 2;arg 2;lhs;rw [e]
    rw [negative_majority,show t=a+2*u by dsimp [a];omega]
    exact even_transform a u (by norm_num : (-1:ℚ)^2=1)

theorem full_odd (t w u : ℕ) (hw : w≤2*t) (hd : t-w+(w-t)=2*u+1) :
    integral t (((1:Poly)-X)^w*(1+X)^(2*t-w))=0 := by
  by_cases lo : w≤t
  · have e : 2*t-w=w+2*(2*u+1) := by omega
    rw [e,positive_majority,show t=w+(2*u+1) by omega]
    exact odd_transform w u (by norm_num : (1:ℚ)^2=1)
  · let a := 2*t-w
    have e : w=a+2*(2*u+1) := by dsimp [a];omega
    change integral t (((1:Poly)-X)^w*(1+X)^a)=_
    conv_lhs => arg 2;lhs;rw [e]
    rw [negative_majority,show t=a+(2*u+1) by dsimp [a];omega]
    exact odd_transform a u (by norm_num : (-1:ℚ)^2=1)
end MatchingRectangleFloor.EvenRadial

namespace MatchingRectangleFloor.WalshCube
open Finset EvenRadial
def sweep : List Bool → (ℕ→ℚ) → ℕ → ℚ
  | [],f,r => f r
  | b::s,f,r => sweep s f r+(if b then -1 else 1)*sweep s f (r+1)

def left : List Bool → ℕ
  | [] => 0
  | b::s => left s + if b then 0 else 1

theorem congr_range (s : List Bool) (f g : ℕ→ℚ) (r : ℕ)
    (eq : ∀ i, r ≤ i → i ≤ r+s.length → f i=g i) : sweep s f r=sweep s g r := by
  induction s generalizing r with
  | nil => exact eq r (by omega) (by simp)
  | cons b s ih =>
    simp only [List.length_cons] at eq
    simp only [sweep]
    rw [ih r (fun i a h => eq i a (by omega)),ih (r+1) (fun i a h => eq i (by omega) (by omega))]

theorem difference (s : List Bool) (f : ℕ→ℚ) (r : ℕ) :
    sweep s (fun j => f j-f (j+1)) r=sweep s f r-sweep s f (r+1) := by
  induction s generalizing r with
  | nil => rfl
  | cons b s ih => simp only [sweep,ih];ring

theorem reduce (s : List Bool) (d r : ℕ) :
    sweep s (kernel (d+s.length+r)) r =
      sweep (List.replicate (left s) false) (kernel (d+left s+r)) r := by
  induction s generalizing d r with
  | nil => rfl
  | cons b s ih =>
    cases b
    · simp only [sweep,left,Bool.false_eq_true,if_false,List.length_cons,List.replicate_succ]
      change sweep s (kernel (d+(s.length+1)+r)) r+1*sweep s (kernel (d+(s.length+1)+r)) (r+1)=
        sweep (List.replicate (left s) false) (kernel (d+(left s+1)+r)) r+
        1*sweep (List.replicate (left s) false) (kernel (d+(left s+1)+r)) (r+1)
      have a := ih (d+1) r
      have z := ih d (r+1)
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg₂ (fun x y : ℚ => x+1*y) a z
    · simp only [sweep,left,if_true,Nat.add_zero,List.length_cons]
      rw [neg_one_mul,←sub_eq_add_neg,←difference]
      exact (congr_range s _ _ r (fun i _ h => by
        rw [show d+(s.length+1)+r=(d+s.length+r)+1 by omega]
        exact kernel_contract _ _ (by omega))).trans (ih d r)

theorem binomial (m : ℕ) (f : ℕ→ℚ) (r : ℕ) :
    sweep (List.replicate m false) f r=∑i∈range (m+1),(m.choose i:ℚ)*f (r+i) := by
  induction m generalizing r with
  | zero => simp [sweep]
  | succ m ih =>
    rw [List.replicate_succ,sweep,ih,ih,MatchingRectangleFloor.Alternating.mass_step]
    simp only [Bool.false_eq_true,if_false,one_mul,mul_add,sum_add_distrib]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem central (s : List Bool) :
    sweep s (kernel s.length) 0=(∑j∈range (left s+1),(-1:ℚ)^j)/((left s:ℚ)+1) := by
  have a := reduce s 0 0
  simp only [zero_add,add_zero] at a
  rw [a,binomial,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have pos : (0:ℚ)<(left s).choose i := by exact_mod_cast Nat.choose_pos (by have := mem_range.mp hi;omega)
  simp only [zero_add,kernel]
  field_simp

def character : (s : List Bool) → MatchingRectangleFloor.Alternating.Cube s.length → ℚ
  | [],_ => 1
  | b::s,x => (if b && x.1 then -1 else 1)*character s x.2

open MatchingRectangleFloor.Alternating

theorem cube_transform (s : List Bool) (f : ℕ→ℚ) (r : ℕ) (x : Cube s.length) :
    (∑y : Cube s.length,character s y*f (r+dist s.length x y))=character s x*sweep s f r := by
  induction s generalizing r with
  | nil => simp [Cube,Alternating.dist,character,sweep]
  | cons b s ih =>
    change (∑y : Bool × Cube s.length,_)=_
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [character,List.length_cons,Alternating.dist,sweep]
    have add (y : Cube s.length) : r+(Alternating.dist s.length x.2 y+1)=r+1+Alternating.dist s.length x.2 y := by omega
    cases h : x.1 <;> cases b <;>
      simp only [h,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,Bool.and_false,Bool.false_and,
        Bool.true_and,Bool.and_true,one_mul,neg_one_mul,neg_mul,sum_neg_distrib,add_zero,add,ih] <;> ring

theorem diagonalize (s : List Bool) (x : Cube s.length) :
    (∑y : Cube s.length,character s y*kernel s.length (dist s.length x y))=
      character s x*((∑j∈range (left s+1),(-1:ℚ)^j)/((left s:ℚ)+1)) := by
  simpa only [zero_add,central] using cube_transform s (kernel s.length) 0 x
end MatchingRectangleFloor.WalshCube
namespace MatchingRectangleFloor.WalshFrame
open Finset Alternating WalshCube EvenRadial

def chi : (n : ℕ) → Cube n → Cube n → ℚ
  | 0,_,_ => 1
  | n+1,a,x => (if a.1 && x.1 then -1 else 1)*chi n a.2 x.2

def gap : (n : ℕ) → Cube n → ℕ
  | 0,_ => 0
  | n+1,a => gap n a.2+if a.1 then 0 else 1
def make : (s : List Bool) → Cube s.length
  | [] => ()
  | b::s => (b,make s)

theorem surj (n : ℕ) (a : Cube n) : ∃ s,(⟨s.length,make s⟩ : Sigma Cube)=⟨n,a⟩ := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih a.2
    let cons : Sigma Cube → Sigma Cube := fun z => ⟨z.1+1,(a.1,z.2)⟩
    exact ⟨a.1::s,congrArg cons h⟩

theorem at_make (s : List Bool) (x : Cube s.length) : chi s.length (make s) x=character s x := by
  induction s with
  | nil => rfl
  | cons b s ih => exact congrArg (fun y : ℚ => (if b && x.1 then -1 else 1)*y) (ih x.2)

theorem gap_make (s : List Bool) : gap s.length (make s)=left s := by
  induction s with
  | nil => rfl
  | cons b s ih => change gap s.length (make s)+(if b then 0 else 1)=left s+_;rw [ih]

def eig (m : ℕ) : ℚ := (∑i∈range (m+1),(-1:ℚ)^i)/((m:ℚ)+1)
def cell (n : ℕ) (x y : Cube n) := kernel n (Alternating.dist n x y)

theorem diag (n : ℕ) (a x : Cube n) :
    (∑y : Cube n,chi n a y*cell n x y)=chi n a x*eig (gap n a) := by
  let prop := fun z : Sigma Cube => ∀w : Cube z.1,(∑y : Cube z.1,chi z.1 z.2 y*cell z.1 w y)=chi z.1 z.2 w*eig (gap z.1 z.2)
  have all (s : List Bool) : prop ⟨s.length,make s⟩ := by
    intro w
    change (∑y : Cube s.length,chi s.length (make s) y*cell s.length w y)=chi s.length (make s) w*eig (gap s.length (make s))
    simpa only [at_make,gap_make,cell,eig] using diagonalize s w
  obtain ⟨s,h⟩ := surj n a
  have h' : prop ⟨n,a⟩ := Eq.mp (congrArg prop h) (all s)
  exact h' x

open scoped Classical in
theorem orth (n : ℕ) (x y : Cube n) :
    (∑a : Cube n,chi n a x*chi n a y) = if x=y then (2:ℚ)^n else 0 := by
  classical
  induction n with
  | zero => simp [Cube,chi]
  | succ n ih =>
    rcases x with ⟨b,x⟩;rcases y with ⟨d,y⟩
    change (∑a : Bool × Cube n,chi (n+1) a (b,x)*chi (n+1) a (d,y))=_
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases b <;> cases d <;>
      simp [chi,ih,Prod.mk.injEq,neg_mul,mul_neg,sum_neg_distrib,pow_succ] <;>
      (try split_ifs) <;> ring

theorem phase (n : ℕ) (a x : Cube n) : chi n a x=1 ∨ chi n a x= -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rcases ih a.2 x.2 with h|h <;> cases b : (a.1 && x.1) <;> simp [chi,h,b]

theorem alt_sum (u : ℕ) : (∑i∈range (2*u),(-1:ℚ)^i)=0 := by
  induction u with
  | zero => simp
  | succ u ih => rw [show 2*(u+1)=(2*u+1)+1 by omega,sum_range_succ,sum_range_succ,ih,pow_succ];ring

theorem even_eig (u : ℕ) : eig (2*u)=1/((2*u:ℕ)+1:ℚ) := by
  rw [eig,sum_range_succ,alt_sum,pow_mul];norm_num

theorem odd_eig (u : ℕ) : eig (2*u+1)=0 := by
  rw [eig,show 2*u+1+1=2*(u+1) by omega,alt_sum,zero_div]

theorem price (m : ℕ) : 0≤eig m ∧ eig m≤1 ∧ (m≠0 → 3*eig m≤1) := by
  let u := m/2
  obtain e | e : m=2*u ∨ m=2*u+1 := by dsimp only [u];omega
  · rw [e,even_eig]
    have h : (0:ℚ)<(2*u:ℕ)+1 := by positivity
    refine ⟨by positivity,(div_le_iff₀ h).mpr (by push_cast;linarith only [Nat.cast_nonneg (α:=ℚ) u]),?_⟩
    intro non
    have u1 : 1≤u := by omega
    have z : (1:ℚ)≤u := by exact_mod_cast u1
    rw [mul_one_div,div_le_iff₀ h]
    push_cast;linarith
  · simp [e,odd_eig]

def top : (n : ℕ) → Cube n
  | 0 => ()
  | n+1 => (true,top n)
theorem top_iff (n : ℕ) (a : Cube n) : gap n a=0 ↔ a=top n := by
  induction n with
  | zero => simp [gap,top,Cube]
  | succ n ih =>
    rcases a with ⟨b,a⟩
    cases b <;> simp [gap,top,ih,Prod.mk.injEq]
end MatchingRectangleFloor.WalshFrame
namespace MatchingRectangleFloor.SpectralPrice
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def coef (X : J→I→ℚ) (f : I→ℚ) (a : J) := ∑i,X a i*f i
theorem inversion [DecidableEq I] (X : J→I→ℚ) (N : ℚ)
    (orth : ∀i j,(∑a,X a i*X a j)=if i=j then N else 0)
    (f : I→ℚ) (i : I) : (∑a,coef X f a*X a i)=N*f i := by
  classical
  unfold coef
  simp only [sum_mul]
  rw [sum_comm]
  have row (j : I) : (∑a,X a j*f j*X a i)=(if j=i then N else 0)*f j := by
    rw [←orth]
    simp only [sum_mul]
    apply sum_congr rfl
    intro a _;ring
  simp only [row,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]

theorem product (X : J→I→ℚ) (N : ℚ) [DecidableEq I]
    (orth : ∀i j,(∑a,X a i*X a j)=if i=j then N else 0)
    (f g : I→ℚ) : (∑a,coef X f a*coef X g a)=N*∑ i,f i*g i := by
  have row (a) : coef X f a*coef X g a=∑i,(coef X f a*X a i)*g i := by
    unfold coef;rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [sum_congr rfl (fun a _ => row a),sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←sum_mul,inversion X N orth]
  ring

theorem price (X : J→I→ℚ) (N : ℚ) [DecidableEq I]
    (orth : ∀i j,(∑a,X a i*X a j)=if i=j then N else 0)
    (P : I→I→ℚ) (sym : ∀i j,P i j=P j i) (lam : J→ℚ)
    (diag : ∀a i,(∑j,X a j*P i j)=lam a*X a i) (f : I→ℚ) :
    (∑a,lam a*(coef X f a)^2)=N*∑i,∑j,P i j*f i*f j := by
  let g := fun i => ∑j,P i j*f j
  have step (a : J) : coef X g a=lam a*coef X f a := by
    simp only [coef,g,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    have part (i : I) : X a i*(P i j*f j)=(X a i*P j i)*f j := by rw [sym i j];ring
    simp only [part,←sum_mul,diag];ring
  have p := product X N orth f g
  simp only [step] at p
  have row (i : I) : f i*g i=∑j,P i j*f i*f j := by
    simp only [g,mul_sum]
    apply sum_congr rfl
    intro j _;ring
  simp only [row] at p
  rw [←p]
  apply sum_congr rfl
  intro a _;ring

/-- Extract the top coefficient and the uniform residual spectral gap
without introducing square roots. -/
theorem gap_bound [DecidableEq J] (star : J) (lam F : J→ℚ)
    (unit : lam star=1) (gap : ∀a,a≠star→3*lam a≤1) :
    3*(∑a,lam a*(F a)^2) ≤ (∑a,(F a)^2)+2*(F star)^2 := by
  classical
  have each (a : J) : 3*(lam a*(F a)^2) ≤ (F a)^2+(if a=star then 2*(F star)^2 else 0) := by
    by_cases e : a=star
    · subst a;simp [unit];ring_nf;exact le_rfl
    · simp only [if_neg e,add_zero]
      simpa only [mul_one,one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (gap a e) (sq_nonneg (F a))
  have z := sum_le_sum (s:=univ) (fun a _ => each a)
  simpa only [←mul_sum,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true] using z

/-- Scalar form of the row-and-column comparison, with a top amplitude a,
residual variance K/3 and row-indicator efficiency R. -/
theorem both_shores (a x y K C R : ℝ) (k : 0≤K) (cn : 0≤C) (rn : 0≤R)
    (top : x^2≤C*R) (rest : 3*y^2≤C*K) :
    3*(a*x+y)^2 ≤ C*(K+a^2)*(3*R+1) := by
  by_cases zero : K=0
  · subst K
    have yy : y=0 := by nlinarith only [rest,sq_nonneg y]
    rw [yy,add_zero,zero_add]
    have h := mul_le_mul_of_nonneg_left top (sq_nonneg a)
    nlinarith only [h,mul_nonneg cn (sq_nonneg a)]
  · have kp := lt_of_le_of_ne k (Ne.symm zero)
    apply le_of_mul_le_mul_left (a:=K) _ kp
    have wide := mul_nonneg k (sub_nonneg.mpr top)
    have h := mul_nonneg (add_nonneg k (sq_nonneg a)) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) wide) (sub_nonneg.mpr rest))
    nlinarith only [h,sq_nonneg (K*x-a*y)]
end MatchingRectangleFloor.SpectralPrice
namespace MatchingRectangleFloor.GridFrame
open Finset Alternating WalshFrame PhysicalHalf LayerOrbit Values HarmonicLayers HalfExtrema SpectralPrice EvenRadial
noncomputable def mode (n : ℕ) (a x : Cube n × Cube n) := chi n a.1 x.1*chi n a.2 x.2
def lam (n : ℕ) (a : Cube n × Cube n) := eig (gap n a.1)*eig (gap n a.2)
def star (n : ℕ) : Cube n × Cube n := (top n,top n)
def vol (n : ℕ) : ℚ := (2^n)^2

theorem separate {I J : Type} [Fintype I] [Fintype J] (f : I→ℚ) (g : J→ℚ) :
    (∑x : I×J,f x.1*g x.2)=(∑i,f i)*(∑j,g j) := by
  simp only [Fintype.sum_prod_type,←mul_sum,←sum_mul]

theorem orth (n : ℕ) [DecidableEq (Cube n)] (x y : Cube n × Cube n) :
    (∑a,mode n a x*mode n a y)=if x=y then vol n else 0 := by
  have e := separate (fun a => chi n a x.1*chi n a y.1) (fun a => chi n a x.2*chi n a y.2)
  simp only [WalshFrame.orth] at e
  calc
    _ = ∑a : Cube n × Cube n,(chi n a.1 x.1*chi n a.1 y.1)*(chi n a.2 x.2*chi n a.2 y.2) := by
      apply sum_congr rfl
      intro a _;dsimp only [mode];ring
    _ = _ := by rw [e];rcases x with ⟨x,z⟩;rcases y with ⟨y,w⟩;by_cases h : x=y <;> by_cases g : z=w <;> simp [h,g,vol,pow_two]

theorem gram_cell (n : ℕ) (x y : Cube n) : gram (2*n) n x y=cell n x y := by
  let j := Alternating.dist n x y
  have jt : j≤n := dist_le n x y
  have ep := cancel_weight (2*n) n (n-j) (by omega) (by omega)
  rw [show 2*n-n=n by omega,show n-(n-j)=j by omega] at ep
  have zz : (n.choose j:ℚ)*(weight (2*n) n (n-j):ℚ)=(-1:ℚ)^j*(n.factorial:ℚ) := by exact_mod_cast ep
  have cp : (0:ℚ)<n.choose j := by exact_mod_cast Nat.choose_pos jt
  have fn : (0:ℚ)<n.factorial := by positivity
  change alpha (2*n) n / ((2*n-n).factorial:ℚ)*(weight (2*n) n (n-j):ℚ)=(-1)^j/(((n:ℚ)+1)*(n.choose j:ℚ))
  rw [alpha,show 2*n-n=n by omega,Nat.sub_self]
  push_cast
  field_simp [cp.ne',fn.ne']
  linear_combination zz

theorem eigen (n : ℕ) (a x : Cube n × Cube n) :
    (∑y,mode n a y*gridQ (2*n) n x y)=lam n a*mode n a x := by
  have e := separate (fun y => chi n a.1 y*cell n x.1 y) (fun y => chi n a.2 y*cell n x.2 y)
  simp only [WalshFrame.diag] at e
  calc
    _ = ∑y : Cube n×Cube n,(chi n a.1 y.1*cell n x.1 y.1)*(chi n a.2 y.2*cell n x.2 y.2) := by
        apply sum_congr rfl
        intro y _;simp only [mode,gridQ,gram_cell];ring
    _ = _ := by rw [e];dsimp only [mode,lam];ring

theorem gap_star (n : ℕ) : lam n (star n)=1 ∧ ∀a,a≠star n → 3*lam n a≤1 := by
  have h := (top_iff n (top n)).mpr rfl
  have identity : eig 0=1 := by norm_num [eig]
  refine ⟨by simp [lam,star,h,identity],?_⟩
  intro a an
  have d : gap n a.1≠0 ∨ gap n a.2≠0 := by
    by_contra! bad
    exact an (Prod.ext ((top_iff n _).mp bad.1) ((top_iff n _).mp bad.2))
  have p := WalshFrame.price (gap n a.1)
  have q := WalshFrame.price (gap n a.2)
  dsimp only [lam]
  rcases d with d|d
  · have w := mul_le_mul_of_nonneg_right (p.2.2 d) q.1
    nlinarith only [w,q.2.1]
  · have w := mul_le_mul_of_nonneg_left (q.2.2 d) p.1
    nlinarith only [w,p.2.1]

theorem card_cube (n : ℕ) : Fintype.card (Cube n)=2^n := by
  induction n with
  | zero => simp [Cube]
  | succ n ih => change Fintype.card (Bool × Cube n)=_;rw [Fintype.card_prod,ih];simp [pow_succ,Nat.mul_comm]

theorem price_all (n : ℕ) (s : Cube n × Cube n→ℚ) (signed : Signs s):
    3*vol n*quad (gridQ (2*n) n) s ≤ (vol n)^2+2*(coef (mode n) s (star n))^2 := by
  classical
  have sym (i j : Cube n × Cube n) : gridQ (2*n) n i j=gridQ (2*n) n j i :=
    congrArg₂ (·*·) (gram_symm (2*n) n _ _) (gram_symm (2*n) n _ _)
  have h := SpectralPrice.price (mode n) (vol n) (orth n) _ sym (lam n) (eigen n) s
  have g := gap_bound (star n) (lam n) (coef (mode n) s) (gap_star n).1 (gap_star n).2
  have norm := SpectralPrice.product (mode n) (vol n) (orth n) s s
  have sq (i) : s i*s i=1 := by rcases signed i with a|a <;> simp [a]
  have ncard : ((Fintype.card (Cube n × Cube n):ℕ):ℚ)=vol n := by simp [Fintype.card_prod,card_cube,vol,pow_two]
  simp only [sq,sum_const,card_univ,nsmul_eq_mul,mul_one,ncard,←pow_two] at norm
  rw [h,norm] at g
  simpa only [quad,mul_assoc] using g
end MatchingRectangleFloor.GridFrame
namespace MatchingRectangleFloor.GridFrame
open Finset Alternating WalshFrame PhysicalHalf LayerOrbit Values HarmonicLayers HalfExtrema SpectralPrice
variable {V : Type} [Fintype V] [DecidableEq V]

theorem top_pol (n : ℕ) (x : Cube n) : chi n (top n) x=pol n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [top,chi,pol,Bool.true_and,ih]

theorem star_mode (n : ℕ) (x : Cube n × Cube n) : mode n (star n) x=checker n x := by
  simp [mode,star,checker,top_pol]

theorem grid_sign (n : ℕ) : Signs (checker n) := by
  intro x;rcases cube_sign n x.1 with a|a <;> rcases cube_sign n x.2 with b|b <;> simp [checker,a,b]

theorem row_total (n : ℕ) : ∃ r : ℚ,∀x : Cube n×Cube n,(∑y,gridQ (2*n) n x y)=r := by
  let a := ∑i∈range (n+1),(n.choose i:ℚ)*profile (2*n) n (n-i)
  have row (x : Cube n) : (∑y,gram (2*n) n x y)=a := distances n x (fun i => profile (2*n) n (n-i))
  refine ⟨a*a,?_⟩
  intro x
  simp only [Fintype.sum_prod_type,gridQ,←mul_sum,row,←sum_mul]

theorem grid_mean (n : ℕ) : (∑x,checker (n+1) x)=0 := by
  have a : (∑x : Cube (n+1),pol (n+1) x)=0 := by
    change (∑x : Bool × Cube n,pol (n+1) x)=0
    simp [Fintype.sum_prod_type,Fintype.sum_bool,pol,sum_neg_distrib]
  simp only [Fintype.sum_prod_type,checker,←mul_sum,a,mul_zero,sum_const_zero]

theorem checker_square (n : ℕ) : quad (gridQ (2*n) n) (checker n)=vol n := by
  have e (x : Cube n × Cube n) : (∑y,checker n y*gridQ (2*n) n x y)=checker n x := by
    simpa only [star_mode,(gap_star n).1,one_mul] using eigen n (star n) x
  have each (x : Cube n × Cube n) : (∑y,gridQ (2*n) n x y*checker n x*checker n y)=1 := by
    calc
      _ = (∑y,checker n y*gridQ (2*n) n x y)*checker n x := by
        rw [sum_mul];apply sum_congr rfl;intro y _;ring
      _ = _ := by rw [e];rcases grid_sign n x with a|a <;> simp [a]
  simp only [quad,each,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,card_cube,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,vol,pow_two]

open scoped Classical in
theorem stable (t : ℕ) (hk : Fintype.card V=2*(t+1)) (q r : Fin (t+1)×Bool ↪ V)
    (s : Cube (t+1)×Cube (t+1)→ℚ) (signed : Signs s) (mean : (∑x,s x)=0) :
    let n := t+1
    let h : ℚ := (univ.filter fun x => s x≠checker n x).card
    2*(Fintype.card (Equiv.Perm V):ℚ)*h*(vol n-h) ≤
      3*vol n*dimension (2*n) n*((∑p : Equiv.Perm V,(observed (2*n) n q r (checker n) p)^2)-
        ∑p : Equiv.Perm V,(observed (2*n) n q r s p)^2) := by
  classical
  let n := t+1
  let Q := gridQ (2*n) n
  let c := checker n
  let A := (univ : Finset (Cube n×Cube n)).filter fun x => s x≠c x
  have price := price_all n s signed
  have card : ((Fintype.card (Cube n×Cube n):ℕ):ℚ)=vol n := by simp [Fintype.card_prod,card_cube,vol,pow_two]
  have dot : coef (mode n) s (star n)=vol n-2*(A.card:ℚ) := by
    have one (x : Cube n×Cube n) : mode n (star n) x*s x=1-(if s x≠c x then 2 else 0) := by
      rw [star_mode];change c x*s x=_
      rcases signed x with a|a <;> rcases grid_sign n x with b|b <;> change c x=_ at b <;> norm_num [a,b]
    simp only [coef,one,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,card,←sum_filter]
    simp [A,mul_comm]
    congr 1 <;> ext v <;> simp
  rw [dot] at price
  obtain ⟨a,row⟩ := row_total n
  have sym (i j : Cube n×Cube n) : Q i j=Q j i :=
    congrArg₂ (·*·) (gram_symm (2*n) n _ _) (gram_symm (2*n) n _ _)
  have z := center Q s a row sym mean
  have w := center Q c a row sym (grid_mean t)
  have w' : quad Q c=vol n := checker_square n
  have pos : 0≤vol n := by dsimp [vol];positivity
  have comp : 2*(A.card:ℚ)*(vol n-A.card)≤3*vol n*(quad Q (half c)-quad Q (half s)) := by
    change 3*vol n*quad Q s≤_ at price
    nlinarith only [price,congrArg (fun v : ℚ => vol n*v) z,congrArg (fun v : ℚ => vol n*v) w,
      congrArg (fun v : ℚ => vol n*v) w']
  have left := covariance (2*n) n (le_refl _) hk q r s
  have right := covariance (2*n) n (le_refl _) hk q r c
  have all := mul_le_mul_of_nonneg_left comp (show (0:ℚ)≤Fintype.card (Equiv.Perm V) by positivity)
  change 2*(Fintype.card (Equiv.Perm V):ℚ)*A.card*(vol n-A.card)≤_
  change dimension (2*n) n*_= (Fintype.card (Equiv.Perm V):ℚ)*quad Q (half s) at left
  change dimension (2*n) n*_= (Fintype.card (Equiv.Perm V):ℚ)*quad Q (half c) at right
  nlinarith only [all,congrArg (fun v : ℚ => 3*vol n*v) left,congrArg (fun v : ℚ => 3*vol n*v) right]
end MatchingRectangleFloor.GridFrame
