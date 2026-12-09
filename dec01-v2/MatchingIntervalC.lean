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
namespace MatchingRectangleFloor.PairProfiles
open Finset HarmonicLayers Values SignMoments
theorem Game.star_depth_exact {k : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game (k+1) L) :
    2^k ≤ (k+1)*Fintype.card L := by
  by_cases kn : k=0
  · subst k
    have : Nonempty L := ⟨G.leaf 1 (∅,∅)⟩
    have hp : 0 < Fintype.card L := Fintype.card_pos
    norm_num only [pow_zero,zero_add,one_mul]
    omega
  let m := ((k+1:ℕ):ℚ)
  let K := range (k/2+1)
  have mp : 0 < m := by dsimp [m];positivity
  have each (t) (ht : t∈K) :
      2*((k.choose t:ℚ)*((k-2*t:ℕ):ℚ)^2) ≤ (k:ℚ)*m*(((k+1).choose (t+1):ℚ)*(alpha k t)^2) := by
    have h : 2*t≤k := by have := mem_range.mp ht;omega
    let u := ((k-2*t:ℕ):ℚ)
    let j := ((t+1:ℕ):ℚ)
    let q := ((k-t+1:ℕ):ℚ)
    let a := alpha k t
    let A := (k.choose t:ℚ)
    let B := ((k+1).choose (t+1):ℚ)
    have cp : B*j=m*A := by
      have e := choose_factorials (k+1) (t+1) (by omega)
      have f := choose_factorials k t (by omega)
      rw [show (k+1)-(t+1)=k-t by omega,Nat.factorial_succ t,Nat.factorial_succ k] at e
      dsimp only [B,j,m,A]
      exact_mod_cast (show (k+1).choose (t+1)*(t+1)=(k+1)*k.choose t by
        apply Nat.eq_of_mul_eq_mul_right (show 0<t.factorial*(k-t).factorial by positivity)
        calc
          _ = (k+1).choose (t+1)*((t+1)*t.factorial)*(k-t).factorial := by ring
          _ = _ := by rw [e,←f];ring)
    have aq : a*q=u+1 := by
      have qn : q≠0 := by dsimp [q];positivity
      change ((k-2*t+1:ℕ):ℚ)/q*q=u+1
      rw [div_mul_cancel₀ _ qn,Nat.cast_add,Nat.cast_one]
    have uj : 2*j ≤ (k:ℚ)+2 := by dsimp [j];exact_mod_cast (by omega : 2*(t+1)≤k+2)
    have uk : u ≤ (k:ℚ) := by dsimp [u];exact_mod_cast Nat.sub_le k (2*t)
    have qm : q ≤ m := by dsimp [q,m];exact_mod_cast (by omega : k-t+1≤k+1)
    have up : 0 ≤ u := Nat.cast_nonneg _
    have U : 2*j*u^2≤(k:ℚ)*(u+1)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right uj (sq_nonneg u),mul_le_mul_of_nonneg_right uk up, Nat.cast_nonneg (α:=ℚ) k]
    have ma : u+1 ≤ m*a := by nlinarith only [aq,mul_le_mul_of_nonneg_right qm (alpha_pos k t).le]
    have bound := U.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [up]) ma 2) (Nat.cast_nonneg k))
    have big := mul_le_mul_of_nonneg_left bound (show 0 ≤ B from Nat.cast_nonneg _)
    apply le_of_mul_le_mul_left (a:=m) _ mp
    change m*(2*(A*u^2)) ≤ m*((k:ℚ)*m*(B*a^2))
    nlinarith only [big,congrArg (fun z : ℚ => 2*z*u^2) cp]
  have all := sum_le_sum each
  rw [←mul_sum,←mul_sum] at all
  have scale := all.trans (mul_le_mul_of_nonneg_left G.star_levels (show 0 ≤ (k:ℚ)*m by positivity))
  have pr : 2*(∑ t∈K,(k.choose t:ℝ)*(part k t)^2) ≤ (k:ℝ)*((k+1:ℕ):ℝ)*(Fintype.card L:ℝ) := by
    dsimp only [m] at scale
    dsimp only [part]
    exact_mod_cast scale
  have je := second_split k
  simp only [sq_abs,variance] at je
  change 2*(∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^2) ≤ _ at pr
  rw [←je] at pr
  have fin : (2:ℝ)^k ≤ ((k+1:ℕ):ℝ)*(Fintype.card L:ℝ) := by
    apply le_of_mul_le_mul_right (a:=(k:ℝ)) _ (by exact_mod_cast Nat.pos_of_ne_zero kn)
    nlinarith only [pr]
  exact_mod_cast fin

theorem Game.one_log_exact {k d h : ℕ} (G : Game (k+1) (Fin (2^d))) (hh : k+1≤2^h) :
    k ≤ d+h := by
  have g := G.star_depth_exact
  rw [Fintype.card_fin] at g
  have bound := g.trans (Nat.mul_le_mul_right (2^d) hh)
  rw [←pow_add] at bound
  by_contra! ne
  have s : h+d+1≤k := by omega
  have z := (Nat.pow_le_pow_right (by decide : 0<2) s).trans bound
  rw [pow_succ] at z
  have p : 0<2^(h+d) := by positivity
  omega
end MatchingRectangleFloor.PairProfiles



namespace MatchingRectangleFloor.ThresholdAmplification

def step (q : ℚ) : ℚ := 3*q^2-2*q^3

def err (q : ℚ) : ℕ → ℚ
  | 0 => q
  | i+1 => step (err q i)

private theorem closed {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) :
    0 ≤ step q ∧ step q ≤ q := by
  constructor
  · unfold step
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 3-2*q by linarith)]
  · unfold step
    nlinarith [mul_nonneg (mul_nonneg hq (show 0 ≤ 1-q by linarith)) (show 0 ≤ 1-2*q by linarith)]

private theorem valid {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i : ℕ) :
    0 ≤ err q i ∧ err q i ≤ 1/2 := by
  induction i with
  | zero => exact ⟨hq,hb⟩
  | succ i ih => exact ⟨(closed ih.1 ih.2).1, (closed ih.1 ih.2).2.trans ih.2⟩

private theorem bias {q : ℚ} (hq : 1/4 ≤ q) (hb : q ≤ 1/2) :
    (11/8)*(1/2-q) ≤ 1/2-step q := by
  unfold step
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1/2-q by linarith) (show 0 ≤ 3/4-q by linarith))
    (show 0 ≤ q-1/4 by linarith)]

private theorem first_phase {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i : ℕ) :
    err q i ≤ 1/4 ∨ (11/8 : ℚ)^i*(1/2-q) ≤ 1/2-err q i := by
  induction i with
  | zero => right; simp [err]
  | succ i ih =>
    obtain ⟨h0,h1⟩ := valid hq hb i
    by_cases small : err q i ≤ 1/4
    · exact Or.inl ((closed h0 h1).2.trans small)
    · have h := ih.resolve_left small
      have b := bias (le_of_not_ge small) h1
      right
      change _ ≤ 1/2-step (err q i)
      rw [pow_succ]
      nlinarith

private theorem second_phase {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i t : ℕ) :
    3*err q (i+t) ≤ (3*err q i)^(2^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hz,_⟩ := valid hq hb (i+t)
    have hp : 0 ≤ 3*err q (i+t) := by linarith
    have bound := mul_self_le_mul_self hp ih
    change 3*step (err q (i+t)) ≤ (3*err q i)^(2^(t+1))
    rw [pow_succ 2, pow_mul, pow_two]
    unfold step
    nlinarith [mul_nonneg (sq_nonneg (err q (i+t))) hz]

private theorem small_bias {q : ℚ} (hq : 1/3 ≤ q) (hb : q ≤ 1/2) :
    (13/9)*(1/2-q) ≤ 1/2-step q := by
  let x := 1/2-q
  have p : 0 ≤ x := by dsimp [x];linarith
  have up : x ≤ 1/6 := by dsimp [x];linarith
  have mag := pow_le_pow_left₀ p up 2
  have z := mul_le_mul_of_nonneg_right mag p
  dsimp [x] at z
  unfold step
  nlinarith only [z]

private theorem quarter_double (q : ℚ) (hq : 0 ≤ q) (hb : q≤1/2) (i : ℕ) :
    err q i ≤ 1/3 ∨ (13/9:ℚ)^i*(1/2-q) ≤ 1/2-err q i := by
  induction i with
  | zero => right;simp [err]
  | succ i ih =>
    obtain ⟨h0,h1⟩ := valid hq hb i
    by_cases small : err q i ≤ 1/3
    · exact Or.inl ((closed h0 h1).2.trans small)
    · right
      have b := small_bias (le_of_not_ge small) h1
      rw [pow_succ]
      change _ ≤ 1/2-step (err q i)
      nlinarith only [ih.resolve_left small,b]

theorem amplified_faster (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h)
    (q : ℚ) (hq : 0 ≤ q) (start : 4*(m:ℚ)*(1/2-q) ≥ 1) :
    (2:ℚ)^m * err q ((2*h+2)+(h+2)) < 1 := by
  have p : 0 < (m:ℚ) := by exact_mod_cast hm
  have hb : q ≤ 1/2 := by
    by_contra ng
    have hn := mul_neg_of_pos_of_neg (show 0 < 4*(m:ℚ) by positivity) (show 1/2-q < 0 by linarith)
    linarith
  have third : err q (2*h) ≤ 1/3 := by
    rcases quarter_double q hq hb (2*h) with ok | budget
    · exact ok
    · have base : (2:ℚ) ≤ (13/9:ℚ)^2 := by norm_num
      have a : (m:ℚ) ≤ (2:ℚ)^h := by exact_mod_cast hh
      have grow := a.trans (pow_le_pow_left₀ (by norm_num) base h)
      rw [←pow_mul] at grow
      have scale := mul_le_mul_of_nonneg_right grow (show 0 ≤ 1/2-q by linarith)
      linarith
  have toquarter (p : ℚ) (hp : 0 ≤ p) (e : p ≤ 1/3) : step (step p) ≤ 1/4 := by
    have mon (a b : ℚ) (le : a≤b) (na : 0≤a) (hb : b≤1/2) : step a ≤ step b := by
      have t : 0 ≤ 3*a+3*b-2*a^2-2*a*b-2*b^2 := by
        nlinarith only [na,mul_nonneg na (sub_nonneg.mpr hb),mul_nonneg (na.trans le) (sub_nonneg.mpr hb),
          mul_nonneg na (sub_nonneg.mpr (le.trans hb))]
      unfold step
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) t]
    have e1 := mon p (1/3) e hp (by norm_num)
    have e2 := mon (step p) (step (1/3)) e1 (closed hp (by linarith)).1 (by norm_num [step])
    exact e2.trans (by norm_num [step])
  have head : err q (2*h+2) ≤ 1/4 := toquarter _ (valid hq hb _).1 third
  have tail := second_phase hq hb (2*h+2) (h+2)
  have sane := valid hq hb (2*h+2)
  have monot := pow_le_pow_left₀ (show 0 ≤ 3*err q (2*h+2) by linarith [sane.1])
    (show 3*err q (2*h+2) ≤ (3:ℚ)/4 by linarith) (2^(h+2))
  have space : 4*m ≤ 2^(h+2) := by rw [pow_add]; omega
  have decrease := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num : (3:ℚ)/4 ≤ 1) space
  have bound : 3*err q ((2*h+2)+(h+2)) ≤ (1/2:ℚ)^m := by
    apply ((tail.trans monot).trans decrease).trans
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℚ)^m by positivity)
  rw [←mul_pow] at prod
  norm_num at prod
  linarith

/-- Each starting error at least `1/(4m)` below one half becomes smaller
than `2^(-m)` using `4h+2` recursive majorities, for every `m ≤ 2^h`. -/
theorem amplified (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h)
    (q : ℚ) (hq : 0 ≤ q) (start : 4*(m:ℚ)*(1/2-q) ≥ 1) :
    (2:ℚ)^m * err q (3*h+(h+2)) < 1 := by
  have p : 0 < (m:ℚ) := by exact_mod_cast hm
  have hb : q ≤ 1/2 := by
    by_contra ng
    have hn := mul_neg_of_pos_of_neg (show 0 < 4*(m:ℚ) by positivity) (show 1/2-q < 0 by linarith)
    linarith
  have head : err q (3*h) ≤ 1/4 := by
    rcases first_phase hq hb (3*h) with ok | budget
    · exact ok
    · have base : (2:ℚ) ≤ (11/8:ℚ)^3 := by norm_num
      have a : (m:ℚ) ≤ (2:ℚ)^h := by exact_mod_cast hh
      have grow := (a.trans (pow_le_pow_left₀ (by norm_num) base h))
      rw [←pow_mul] at grow
      have scale := mul_le_mul_of_nonneg_right grow (show 0 ≤ 1/2-q by linarith)
      linarith
  have tail := second_phase hq hb (3*h) (h+2)
  have sane := valid hq hb (3*h)
  have monot := pow_le_pow_left₀ (show 0 ≤ 3*err q (3*h) by linarith [sane.1])
    (show 3*err q (3*h) ≤ (3:ℚ)/4 by linarith) (2^(h+2))
  have space : 4*m ≤ 2^(h+2) := by rw [pow_add]; omega
  have decrease := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num : (3:ℚ)/4 ≤ 1) space
  have bound : 3*err q (3*h+(h+2)) ≤ (1/2:ℚ)^m := by
    apply ((tail.trans monot).trans decrease).trans
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℚ)^m by positivity)
  rw [←mul_pow] at prod
  norm_num at prod
  linarith

end MatchingRectangleFloor.ThresholdAmplification


namespace MatchingRectangleFloor.MajoritySamples
open Finset

def bit (b : Bool) : ℚ := if b then 1 else 0
def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

def mean {S : Type} [Fintype S] (f : S → ℚ) : ℚ := (∑ s, f s) / Fintype.card S

theorem one {S : Type} [Fintype S] [Nonempty S] : mean (fun _ : S => (1:ℚ)) = 1 := by
  have p : (Fintype.card S:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,p]

theorem add {S : Type} [Fintype S] (f g : S → ℚ) :
    mean (fun s => f s+g s) = mean f+mean g := by simp [mean,sum_add_distrib,add_div]

theorem sub {S : Type} [Fintype S] (f g : S → ℚ) :
    mean (fun s => f s-g s) = mean f-mean g := by simp [mean,sum_sub_distrib,sub_div]

theorem prod {S T : Type} [Fintype S] [Fintype T] (f : S → ℚ) (g : T → ℚ) :
    mean (fun p : S×T => f p.1*g p.2) = mean f*mean g := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [←mul_sum]
  rw [←sum_mul,div_mul_div_comm]

theorem triple {S : Type} [Fintype S] (f g h : S → ℚ) :
    mean (fun p : S×S×S => f p.1*(g p.2.1*h p.2.2)) = mean f*(mean g*mean h) := by
  exact (prod f (fun p : S×S => g p.1*h p.2)).trans (by rw [prod g h])

def hit (qt : Bool) (x : Bool) := decide (x ≠ qt)

theorem step_error {S : Type} [Fintype S] [Nonempty S] (b : S → Bool) (t : Bool) :
    let q := mean (fun s => bit (hit t (b s)))
    mean (fun p : S×S×S => bit (hit t (maj (b p.1) (b p.2.1) (b p.2.2)))) = 3*q^2-2*q^3 := by
  let e := fun s => bit (hit t (b s))
  let u := fun _ : S => (1:ℚ)
  let term (f g h : S→ℚ) := fun p : S×S×S => f p.1*(g p.2.1*h p.2.2)
  have exact_bit (a b c t : Bool) : bit (hit t (maj a b c)) =
      (bit (hit t a)*(bit (hit t b)*1)+bit (hit t a)*(1*bit (hit t c))+1*(bit (hit t b)*bit (hit t c))) -
      (bit (hit t a)*(bit (hit t b)*bit (hit t c))+bit (hit t a)*(bit (hit t b)*bit (hit t c))) := by
    cases a <;> cases b <;> cases c <;> cases t <;> norm_num [bit,hit,maj]
  have eq : (fun p : S×S×S => bit (hit t (maj (b p.1) (b p.2.1) (b p.2.2)))) =
      fun p => (term e e u p+term e u e p+term u e e p)-(term e e e p+term e e e p) :=
    funext (fun p => exact_bit _ _ _ _)
  dsimp only
  rw [eq,sub,add,add,add]
  have factor (f g h : S → ℚ) : mean (term f g h)=mean f*(mean g*mean h) := triple f g h
  rw [factor e e u, factor e u e, factor u e e, factor e e e]
  simp only [u,one,mul_one,one_mul]
  change _ = 3*(mean e)^2-2*(mean e)^3
  ring

/-- A distribution on formulas whose error is strictly smaller than the
reciprocal of the board count at each board has one correct deterministic seed. -/
theorem fix_seed {S X : Type} [Fintype S] [Nonempty S] [Fintype X] [Nonempty X]
    (wrong : S → X → Bool)
    (small : ∀ x, (Fintype.card X:ℚ)*mean (fun s => bit (wrong s x))<1) :
    ∃ s, ∀ x, wrong s x=false := by
  classical
  have ns : 0 < (Fintype.card S:ℚ) := by exact_mod_cast Fintype.card_pos
  have count (x:X) : Fintype.card X*(univ.filter (fun s => wrong s x=true)).card < Fintype.card S := by
    have bound := small x
    rw [mean, ←mul_div_assoc] at bound
    have smaller := (div_lt_iff₀ ns).mp bound
    simp only [one_mul] at smaller
    have ex : (∑ s,bit (wrong s x)) = ((univ.filter (fun s => wrong s x=true)).card : ℚ) := by
      rw [card_filter,Nat.cast_sum]
      apply sum_congr rfl
      intro s _
      cases hs : wrong s x <;> simp [bit,hs]
    rw [ex] at smaller
    exact_mod_cast smaller
  by_contra ng
  push_neg at ng
  have total : Fintype.card S ≤ ∑ s,(univ.filter (fun x => wrong s x=true)).card := by
    calc
      _ = ∑ _s : S,1 := by simp
      _ ≤ _ := sum_le_sum (fun s _ => by
        obtain ⟨x,hx⟩ := ng s
        exact card_pos.mpr ⟨x, by simpa [hx] using hx⟩)
  have tight := Finset.sum_lt_sum_of_nonempty (s:=(univ:Finset X)) univ_nonempty (fun x _ => count x)
  rw [←mul_sum] at tight
  have transpose : (∑ x,(univ.filter (fun s => wrong s x=true)).card) =
      ∑ s,(univ.filter (fun x => wrong s x=true)).card := by simp only [card_filter];rw [sum_comm]
  rw [transpose] at tight
  simp only [sum_const,card_univ,nsmul_eq_mul] at tight
  exact (not_lt_of_ge (Nat.mul_le_mul_left (Fintype.card X) total)) tight

end MatchingRectangleFloor.MajoritySamples


namespace MatchingRectangleFloor.PositiveThreshold
open Finset MajoritySamples ThresholdAmplification

inductive Tree (i : Type) where
  | var (v : i)
  | lit (b : Bool)
  | and (l r : Tree i)
  | or (l r : Tree i)

namespace Tree
variable {i : Type}

def val (x : i → Bool) : Tree i → Bool
  | .var v => x v
  | .lit b => b
  | .and l r => val x l && val x r
  | .or l r => val x l || val x r

def depth : Tree i → ℕ
  | .var _ | .lit _ => 0
  | .and l r | .or l r => max (depth l) (depth r)+1

def vote (a b c : Tree i) := or (or (and a b) (and a c)) (and b c)

theorem depth_vote {a b c : Tree i} {h:ℕ} (a0 : depth a ≤ h) (b0 : depth b ≤ h) (c0 : depth c ≤ h) :
    depth (vote a b c) ≤ h+3 := by simp only [vote,depth];omega

end Tree

abbrev Leaves (m k : ℕ) := Fin m ⊕ Fin m ⊕ Fin (2*m-2*k+1) ⊕ Fin (2*k-1)

def literal {m k : ℕ} : Leaves m k → Tree (Fin m)
  | .inl v | .inr (.inl v) => .var v
  | .inr (.inr (.inl _)) => .lit true
  | .inr (.inr (.inr _)) => .lit false

private theorem size_leaves (m k : ℕ) (one : 1 ≤ k) (km : k ≤ m) :
    Fintype.card (Leaves m k) = 4*m := by
  simp only [Leaves,Fintype.card_sum,Fintype.card_fin]; omega

private theorem bitsum {m:ℕ} (x : Finset (Fin m)) :
    (∑ i, bit (decide (i ∈ x))) = (x.card:ℚ) := by simp [bit]

private theorem hits_start {m k : ℕ} (one : 1 ≤ k) (km : k ≤ m) (x : Finset (Fin m)) :
    let t := decide (k ≤ x.card)
    let q := mean (fun s : Leaves m k => bit (hit t ((literal s).val (fun i => decide (i∈x)))))
    0 ≤ q ∧ 1 ≤ 4*(m:ℚ)*(1/2-q) := by
  have hm : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have nh : 0 < 4*(m:ℚ) := by positivity
  have sizes := size_leaves m k one km
  have probs : (∑ s : Leaves m k, bit ((literal s).val (fun i => decide (i∈x)))) =
      2*(x.card:ℚ)+(2*m-2*k+1:ℕ) := by
    simp only [Leaves,Fintype.sum_sum_type,literal,Tree.val]
    rw [bitsum];simp [bit];ring
  have negbit (b : Bool) : bit (hit true b) = 1-bit b := by cases b <;> norm_num [bit,hit]
  have posbit (b : Bool) : bit (hit false b) = bit b := by cases b <;> norm_num [bit,hit]
  have ks : (2*m-2*k+1:ℕ) = 2*m+1-2*k := by omega
  have cc : ((2*m-2*k+1:ℕ):ℚ)=2*(m:ℚ)+1-2*(k:ℚ) := by
    rw [ks,Nat.cast_sub (by omega : 2*k≤2*m+1)];push_cast;ring
  dsimp only
  constructor
  · unfold mean
    apply div_nonneg
    · apply sum_nonneg
      intro s _
      unfold bit
      split <;> norm_num
    · positivity
  · by_cases lo : k ≤ x.card
    · have ctl : (k:ℚ) ≤ x.card := by exact_mod_cast lo
      simp only [lo,decide_true,mean,negbit,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
        sizes,probs,cc,mul_one,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      nlinarith
    · have ctl : (x.card:ℚ)+1 ≤ k := by exact_mod_cast (show x.card+1≤k by omega)
      simp only [lo,decide_false,mean,posbit,sizes,probs,cc,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      nlinarith

abbrev Seeds (S : Type) : ℕ → Type
  | 0 => S
  | n+1 => Seeds S n × Seeds S n × Seeds S n

instance seedFintype (S : Type) [Fintype S] (n : ℕ) : Fintype (Seeds S n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype S)
  | succ n ih =>
    letI : Fintype (Seeds S n) := ih
    exact inferInstanceAs (Fintype (Seeds S n × Seeds S n × Seeds S n))

instance seedNonempty (S : Type) [Nonempty S] (n : ℕ) : Nonempty (Seeds S n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty S)
  | succ n ih =>
    letI : Nonempty (Seeds S n) := ih
    exact inferInstanceAs (Nonempty (Seeds S n × Seeds S n × Seeds S n))

def sample {m k : ℕ} : (i : ℕ) → Seeds (Leaves m k) i → Tree (Fin m)
  | 0, s => literal s
  | i+1, s => Tree.vote (sample i s.1) (sample i s.2.1) (sample i s.2.2)

theorem sample_depth {m k : ℕ} (i : ℕ) (s : Seeds (Leaves m k) i) :
    (sample i s).depth ≤ 3*i := by
  induction i with
  | zero => rcases s with a | b | c | d <;> rfl
  | succ i ih => exact (Tree.depth_vote (ih _) (ih _) (ih _)).trans (by omega)

theorem eval_error {m k : ℕ} [Nonempty (Leaves m k)] (i : ℕ) (x : Fin m → Bool) (t : Bool) :
    mean (fun s : Seeds (Leaves m k) i => bit (hit t ((sample i s).val x))) =
      err (mean (fun s : Leaves m k => bit (hit t ((literal s).val x)))) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change mean (fun s : Seeds (Leaves m k) i × Seeds (Leaves m k) i × Seeds (Leaves m k) i =>
      bit (hit t (maj ((sample i s.1).val x) ((sample i s.2.1).val x) ((sample i s.2.2).val x)))) = _
    exact (step_error (fun s : Seeds (Leaves m k) i => (sample i s).val x) t).trans (by rw [ih];rfl)

/-- A deterministic positive threshold formula with explicit logarithmic depth. -/
theorem exists_threshold (m k h : ℕ) (hk : 1 ≤ k) (km : k ≤ m) (height : m ≤ 2^h) :
    ∃ F : Tree (Fin m), F.depth ≤ 12*h+6 ∧
      ∀ x : Finset (Fin m), F.val (fun i => decide (i∈x))=decide (k≤x.card) := by
  letI : Nonempty (Leaves m k) := ⟨Sum.inl ⟨0,by omega⟩⟩
  let it := 3*h+(h+2)
  let wrong := fun (s : Seeds (Leaves m k) it) (x : Finset (Fin m)) =>
    hit (decide (k≤x.card)) ((sample it s).val (fun i => decide (i∈x)))
  have small (x : Finset (Fin m)) : (Fintype.card (Finset (Fin m)):ℚ)*mean (fun s => bit (wrong s x))<1 := by
    obtain ⟨hq,hb⟩ := hits_start hk km x
    have bound := amplified m h (by omega) height _ hq hb
    dsimp only [wrong]
    rw [eval_error it (fun i => decide (i∈x)) (decide (k≤x.card))]
    simpa only [it,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using bound
  obtain ⟨s,hs⟩ := fix_seed wrong small
  refine ⟨sample it s,(sample_depth it s).trans (by dsimp [it];omega),?_⟩
  intro x
  simpa [wrong,hit] using hs x

theorem exists_threshold_fast (m k h : ℕ) (hk : 1 ≤ k) (km : k ≤ m) (height : m ≤ 2^h) :
    ∃ F : Tree (Fin m), F.depth ≤ 9*h+12 ∧
      ∀ x : Finset (Fin m), F.val (fun i => decide (i∈x))=decide (k≤x.card) := by
  letI : Nonempty (Leaves m k) := ⟨Sum.inl ⟨0,by omega⟩⟩
  let it := (2*h+2)+(h+2)
  let wrong := fun (s : Seeds (Leaves m k) it) (x : Finset (Fin m)) =>
    hit (decide (k≤x.card)) ((sample it s).val (fun i => decide (i∈x)))
  have small (x : Finset (Fin m)) : (Fintype.card (Finset (Fin m)):ℚ)*mean (fun s => bit (wrong s x))<1 := by
    obtain ⟨hq,hb⟩ := hits_start hk km x
    have bound := amplified_faster m h (by omega) height _ hq hb
    dsimp only [wrong]
    rw [eval_error it (fun i => decide (i∈x)) (decide (k≤x.card))]
    simpa only [it,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using bound
  obtain ⟨s,hs⟩ := fix_seed wrong small
  refine ⟨sample it s,(sample_depth it s).trans (by dsimp [it];omega),?_⟩
  intro x
  simpa [wrong,hit] using hs x

end MatchingRectangleFloor.PositiveThreshold

namespace MatchingRectangleFloor.PositiveThreshold.Tree
variable {i : Type}

/-- Padded deterministic transcript. True selects the right subtree. -/
def tape : (n : ℕ) → Tree i → (i→Bool) → (i→Bool) → Fin n → Bool
  | 0, _, _, _ => Fin.elim0
  | _+1,.lit _,_,_ | _+1,.var _,_,_ => fun _ => false
  | n+1,.and a b,x,y => Fin.cons (a.val y) (tape n (if a.val y then b else a) x y)
  | n+1,.or a b,x,y => Fin.cons (!(a.val x)) (tape n (if a.val x then a else b) x y)

def read : (n : ℕ) → Tree i → (Fin n→Bool) → Option i
  | _,.var j,_ => some j
  | _,.lit _,_ => none
  | 0,_,_ => none
  | n+1,.and a b,w | n+1,.or a b,w => read n (if w 0 then b else a) (fun j => w j.succ)

private theorem equal_head {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : (Fin.cons a x : Fin (n+1)→Bool) = (Fin.cons b y : Fin (n+1)→Bool)) : a=b := by
  simpa using congrFun h 0

private theorem equal_tail {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : (Fin.cons a x : Fin (n+1)→Bool) = (Fin.cons b y : Fin (n+1)→Bool)) : x=y := by
  funext j
  simpa using congrFun h j.succ

theorem tape_cross (n:ℕ) (f : Tree i) (x₁ x₂ y₁ y₂ : i→Bool)
    (eq : tape n f x₁ y₁=tape n f x₂ y₂) : tape n f x₁ y₂=tape n f x₁ y₁ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | var j => rfl
    | lit v => rfl
    | and a b =>
      have same : a.val y₁ = a.val y₂ := equal_head eq
      have tail := equal_tail eq
      change tape n (if a.val y₁ then b else a) x₁ y₁=tape n (if a.val y₂ then b else a) x₂ y₂ at tail
      unfold tape
      rw [←same] at tail ⊢
      rw [ih _ tail]
    | or a b =>
      have rev : (!(a.val x₁))=(!(a.val x₂)) := equal_head eq
      have same : a.val x₁ = a.val x₂ := by simpa using congrArg (!·) rev
      have tail := equal_tail eq
      change tape n (if a.val x₁ then a else b) x₁ y₁=tape n (if a.val x₂ then a else b) x₂ y₂ at tail
      rw [←same] at tail
      unfold tape
      rw [ih _ tail]

theorem tape_answer (n : ℕ) (f : Tree i) (x y : i→Bool) (h : f.depth≤n)
    (hx : f.val x=true) (hy : f.val y=false) :
    ∃ j, read n f (tape n f x y)=some j ∧ x j=true ∧ y j=false := by
  induction n generalizing f with
  | zero =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b => simp [depth] at h
    | or a b => simp [depth] at h
  | succ n ih =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have tx := Bool.and_eq_true_iff.mp hx
      cases row : a.val y with
      | false => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) tx.1 row
      | true =>
        have rb : b.val y=false := by simpa [val,row] using hy
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) tx.2 rb
    | or a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have ty := Bool.or_eq_false_iff.mp hy
      cases row : a.val x with
      | false =>
        have rb : b.val x=true := by simpa [val,row] using hx
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) rb ty.2
      | true => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) row ty.1

end MatchingRectangleFloor.PositiveThreshold.Tree

namespace MatchingRectangleFloor.PositiveThreshold
open Finset

/-- The mask, padded threshold-formula transcript, and Alice's preimage suffice
as a public label. The answer is the third component of the label. -/
theorem masked_game {m H : ℕ} (hm : 0 < m)
    (F : Finset (Fin m) → Tree (Fin m)) (budget : ∀ A,(F A).depth ≤ H)
    (rep : ∀ A X : Finset (Fin m), (F A).val (fun i => decide (i∈X)) = decide (A.card≤X.card)) :
    ∃ key : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) →
        Finset (Fin m) × (Fin H → Bool) × Fin m,
    (∀ π₁ π₂ p₁ p₂,key π₁ p₁=key π₂ p₂ → key π₁ p₂=key π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → (key π p).2.2∈p.1 ∧ π (key π p).2.2∈p.2) := by
  classical
  let defaultVertex : Fin m := ⟨0,hm⟩
  let image := fun (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) => A.map π.toEmbedding
  let XX := fun π A (v : Fin m) => decide (v∈image π A)
  let YY := fun (B : Finset (Fin m)) (v:Fin m) => decide (v∈Bᶜ)
  let word := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m) × Finset (Fin m)) =>
    Tree.tape H (F p.1) (XX π p.1) (YY p.2)
  let key := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m)×Finset (Fin m)) => (p.1, word π p, π.symm ((Tree.read H (F p.1) (word π p)).getD defaultVertex))
  refine ⟨key,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ hk
    have same : p₁.1=p₂.1 := congrArg (fun z : Finset (Fin m)×(Fin H → Bool)×Fin m => z.1) hk
    have code : word π₁ p₁=word π₂ p₂ := congrArg (fun z => z.2.1) hk
    have cross : word π₁ p₂=word π₁ p₁ := by
      dsimp only [word] at code ⊢
      rw [←same] at code ⊢
      exact Tree.tape_cross H (F p₁.1) (XX π₁ p₁.1) (XX π₂ p₁.1) (YY p₁.2) (YY p₂.2) code
    simp only [key,cross,←same]
  · intro π p legal
    have hx : (F p.1).val (XX π p.1)=true := by simpa [XX,image] using rep p.1 (image π p.1)
    have fewer : ¬ p.1.card≤p.2ᶜ.card := by
      have cap : p.2.card ≤ m := by simpa using card_le_univ p.2
      rw [card_compl,Fintype.card_fin];omega
    have hy : (F p.1).val (YY p.2)=false := by simpa [YY,fewer] using rep p.1 p.2ᶜ
    obtain ⟨v,out,xv,yv⟩ := Tree.tape_answer H (F p.1) _ _ (budget _) hx hy
    change Tree.read H (F p.1) (word π p)=some v at out
    have inside : v ∈ image π p.1 := of_decide_eq_true xv
    obtain ⟨i,hi,hiv⟩ := mem_map.mp inside
    have eqiv : π i = v := hiv
    have r : v∈p.2 := by simpa [YY] using yv
    simpa [key,out,←eqiv] using And.intro hi (show π i∈p.2 from eqiv.symm ▸ r)

/-- `m+13h+6` is a deterministic rectangle depth upper bound whenever `m≤2^h`. -/
theorem matching_kw_upper (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h) :
    ∃ (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^(m+13*h+6)))
      (ans : Fin (2^(m+13*h+6)) → Fin m),
    (∀ π₁ π₂ p₁ p₂,leaf π₁ p₁=leaf π₂ p₂ → leaf π₁ p₂=leaf π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let H := 12*h+6
  have supply (A : Finset (Fin m)) : ∃ T : Tree (Fin m), T.depth ≤ H ∧
      ∀ X : Finset (Fin m),T.val (fun i => decide (i∈X))=decide (A.card≤X.card) := by
    by_cases empty : A.card=0
    · refine ⟨.lit true, by simp [Tree.depth], ?_⟩
      intro X; simp [Tree.val,empty]
    · apply exists_threshold m A.card h (by omega) _ hh
      simpa using card_le_univ A
  choose F depth good using supply
  obtain ⟨keys,cross,correct⟩ := masked_game hm F depth good
  let L := Finset (Fin m) × (Fin H → Bool) × Fin m
  have fits : Fintype.card L ≤ 2^(m+13*h+6) := by
    simp only [L,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    calc
      _ ≤ 2^m*(2^H*2^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
      _ = _ := by rw [←pow_add,←pow_add];congr 1;dsimp [H];omega
  let cast : Fin (Fintype.card L) ↪ Fin (2^(m+13*h+6)) :=
    ⟨Fin.castLE fits,fun a b eq => Fin.ext (congrArg (fun z : Fin (2^(m+13*h+6)) => z.val) eq)⟩
  let e := (Fintype.equivFin L).toEmbedding.trans cast
  let ans := fun j : Fin (2^(m+13*h+6)) => if hit : ∃ z:L,e z=j then hit.choose.2.2 else ⟨0,hm⟩
  have get (z : L) : ans (e z)=z.2.2 := by
    have hit : ∃ a:L,e a=e z := ⟨z,rfl⟩
    simp only [ans,dif_pos hit]
    rw [e.injective hit.choose_spec]
  refine ⟨fun π p => e (keys π p),ans,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ eq
    exact congrArg e (cross _ _ _ _ (e.injective eq))
  · intro π p legal
    simpa only [get] using correct π p legal

end MatchingRectangleFloor.PositiveThreshold
namespace MatchingRectangleFloor.PositiveThreshold
open Finset
theorem inverse_mask {m H : ℕ} (hm : 0 < m)
    (F : Finset (Fin m) → Tree (Fin m)) (budget : ∀ A,(F A).depth ≤ H)
    (rep : ∀ A X : Finset (Fin m), (F A).val (fun i => decide (i∈X)) = decide (A.card≤X.card)) :
    ∃ decode : Finset (Fin m) × (Fin H → Bool) → Fin m, ∃ key : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) →
        Finset (Fin m) × (Fin H → Bool),
    (∀ π₁ π₂ p₁ p₂,key π₁ p₁=key π₂ p₂ → key π₁ p₂=key π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → decode (key π p)∈p.1 ∧ π (decode (key π p))∈p.2) := by
  classical
  let defaultVertex : Fin m := ⟨0,hm⟩
  let image := fun (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) => A.map π.toEmbedding
  let XX := fun π A (v : Fin m) => decide (v∈image π A)
  let YY := fun (B : Finset (Fin m)) (v:Fin m) => decide (v∈Bᶜ)
  let word := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m) × Finset (Fin m)) =>
    Tree.tape H (F p.2) (XX π.symm p.2) (YY p.1)
  let decode := fun z : Finset (Fin m) × (Fin H → Bool) => (Tree.read H (F z.1) z.2).getD defaultVertex
  let key := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m) × Finset (Fin m)) => (p.2,word π p)
  refine ⟨decode,key,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ hk
    have same : p₁.2=p₂.2 := congrArg (fun z : Finset (Fin m)×(Fin H → Bool) => z.1) hk
    have code : word π₁ p₁=word π₂ p₂ := congrArg (fun z => z.2) hk
    have cross : word π₁ p₂=word π₁ p₁ := by
      dsimp only [word] at code ⊢
      rw [←same] at code ⊢
      exact Tree.tape_cross H (F p₁.2) (XX π₁.symm p₁.2) (XX π₂.symm p₁.2) (YY p₁.1) (YY p₂.1) code
    simp only [key,cross,←same]
  · intro π p legal
    have hx : (F p.2).val (XX π.symm p.2)=true := by simpa [XX,image] using rep p.2 (image π.symm p.2)
    have fewer : ¬ p.2.card≤p.1ᶜ.card := by
      have cap : p.1.card ≤ m := by simpa using card_le_univ p.1
      rw [card_compl,Fintype.card_fin];omega
    have hy : (F p.2).val (YY p.1)=false := by simpa [YY,fewer] using rep p.2 p.1ᶜ
    obtain ⟨v,out,xv,yv⟩ := Tree.tape_answer H (F p.2) _ _ (budget _) hx hy
    change Tree.read H (F p.2) (word π p)=some v at out
    have inside : v ∈ image π.symm p.2 := of_decide_eq_true xv
    obtain ⟨i,hi,hiv⟩ := mem_map.mp inside
    have eqiv : π.symm i = v := hiv
    have r : v∈p.1 := by simpa [YY] using yv
    have ok : π v∈p.2 := by simpa [←eqiv] using hi
    simpa [key,decode,out] using And.intro r ok

theorem matching_kw_inverse_upper (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h) :
    ∃ (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^(m+12*h+6)))
      (ans : Fin (2^(m+12*h+6)) → Fin m),
    (∀ π₁ π₂ p₁ p₂,leaf π₁ p₁=leaf π₂ p₂ → leaf π₁ p₂=leaf π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let H := 12*h+6
  have supply (A : Finset (Fin m)) : ∃ T : Tree (Fin m), T.depth ≤ H ∧
      ∀ X : Finset (Fin m),T.val (fun i => decide (i∈X))=decide (A.card≤X.card) := by
    by_cases empty : A.card=0
    · refine ⟨.lit true, by simp [Tree.depth], ?_⟩
      intro X; simp [Tree.val,empty]
    · apply exists_threshold m A.card h (by omega) _ hh
      simpa using card_le_univ A
  choose F depth good using supply
  obtain ⟨decode,keys,cross,correct⟩ := inverse_mask hm F depth good
  let L := Finset (Fin m) × (Fin H → Bool)
  have fits : Fintype.card L ≤ 2^(m+12*h+6) := by
    simp only [L,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [H];omega)
  let cast : Fin (Fintype.card L) ↪ Fin (2^(m+12*h+6)) :=
    ⟨Fin.castLE fits,fun a b eq => Fin.ext (congrArg (fun z : Fin (2^(m+12*h+6)) => z.val) eq)⟩
  let e := (Fintype.equivFin L).toEmbedding.trans cast
  let ans := fun j : Fin (2^(m+12*h+6)) => if hit : ∃ z:L,e z=j then decode hit.choose else ⟨0,hm⟩
  have get (z : L) : ans (e z)=decode z := by
    have hit : ∃ a:L,e a=e z := ⟨z,rfl⟩
    simp only [ans,dif_pos hit]
    rw [e.injective hit.choose_spec]
  refine ⟨fun π p => e (keys π p),ans,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ eq
    exact congrArg e (cross _ _ _ _ (e.injective eq))
  · intro π p legal
    simpa only [get] using correct π p legal

theorem matching_kw_faster_upper (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h) :
    ∃ (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^(m+9*h+12)))
      (ans : Fin (2^(m+9*h+12)) → Fin m),
    (∀ π₁ π₂ p₁ p₂,leaf π₁ p₁=leaf π₂ p₂ → leaf π₁ p₂=leaf π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let H := 9*h+12
  have supply (A : Finset (Fin m)) : ∃ T : Tree (Fin m), T.depth ≤ H ∧
      ∀ X : Finset (Fin m),T.val (fun i => decide (i∈X))=decide (A.card≤X.card) := by
    by_cases empty : A.card=0
    · refine ⟨.lit true, by simp [Tree.depth], ?_⟩
      intro X; simp [Tree.val,empty]
    · apply exists_threshold_fast m A.card h (by omega) _ hh
      simpa using card_le_univ A
  choose F depth good using supply
  obtain ⟨decode,keys,cross,correct⟩ := inverse_mask hm F depth good
  let L := Finset (Fin m) × (Fin H → Bool)
  have fits : Fintype.card L ≤ 2^(m+9*h+12) := by
    simp only [L,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [H];omega)
  let cast : Fin (Fintype.card L) ↪ Fin (2^(m+9*h+12)) :=
    ⟨Fin.castLE fits,fun a b eq => Fin.ext (congrArg (fun z : Fin (2^(m+9*h+12)) => z.val) eq)⟩
  let e := (Fintype.equivFin L).toEmbedding.trans cast
  let ans := fun j : Fin (2^(m+9*h+12)) => if hit : ∃ z:L,e z=j then decode hit.choose else ⟨0,hm⟩
  have get (z : L) : ans (e z)=decode z := by
    have hit : ∃ a:L,e a=e z := ⟨z,rfl⟩
    simp only [ans,dif_pos hit]
    rw [e.injective hit.choose_spec]
  refine ⟨fun π p => e (keys π p),ans,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ eq
    exact congrArg e (cross _ _ _ _ (e.injective eq))
  · intro π p legal
    simpa only [get] using correct π p legal


end MatchingRectangleFloor.PositiveThreshold

namespace MatchingRectangleFloor.PairProfiles
/-- Least feasible padded depth in the matching rectangle model. -/
theorem exact_interval {k h : ℕ} (hh : k+1 ≤ 2^h) :
    ∃ D, Nonempty (Game (k+1) (Fin (2^D))) ∧
      (∀ d, Nonempty (Game (k+1) (Fin (2^d))) → D ≤ d) ∧ k ≤ D+h ∧ D ≤ k+1+9*h+12 := by
  classical
  obtain ⟨leaf,ans,rect,valid⟩ := PositiveThreshold.matching_kw_faster_upper (k+1) h (by omega) hh
  have u : Nonempty (Game (k+1) (Fin (2^(k+1+9*h+12)))) :=
    ⟨⟨leaf,ans,fun π σ p q _ _ eq => rect π σ p q eq,valid⟩⟩
  have e : ∃ d, Nonempty (Game (k+1) (Fin (2^d))) := ⟨_,u⟩
  refine ⟨Nat.find e,Nat.find_spec e,fun d hd => Nat.find_min' e hd,?_,Nat.find_min' e u⟩
  exact Game.one_log_exact (Nat.find_spec e).some hh
end MatchingRectangleFloor.PairProfiles
