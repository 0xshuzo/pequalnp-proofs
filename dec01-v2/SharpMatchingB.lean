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
namespace MatchingRectangleFloor.HarmonicLayers
theorem adjacent_central (u : ℕ) :
    (u+1)*(2*u+1).choose u=(2*u+1)*(2*u).choose u := by
  have h₁ := choose_factorials (2*u) u (by omega)
  have h₂ := choose_factorials (2*u+1) u (by omega)
  rw [show 2*u-u=u by omega] at h₁
  rw [show 2*u+1-u=u+1 by omega,Nat.factorial_succ u,Nat.factorial_succ (2*u)] at h₂
  apply Nat.eq_of_mul_eq_mul_right (show 0 < u.factorial*u.factorial by positivity)
  calc
    _ = (2*u+1)*(2*u).factorial := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h₂
    _ = _ := by rw [←h₁];ring

theorem double_central (u : ℕ) :
    (2*(u+1)).choose (u+1)=2*(2*u+1).choose u := by
  have symm : (2*u+1).choose (u+1)=(2*u+1).choose u := by
    simpa only [show 2*u+1-u=u+1 by omega] using Nat.choose_symm (by omega : u≤2*u+1)
  rw [show 2*(u+1)=(2*u+1)+1 by omega, Nat.choose_succ_succ,symm]
  omega

theorem sharp_even (u : ℕ) (hp : 0<u) : (16:ℕ)^u ≤ 4*u*((2*u).choose u)^2 := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases z : u=0
    · subst u;decide
    have hi := ih (by omega)
    let A := (2*u).choose u
    let B := (2*u+1).choose u
    have ratio : (u+1)*B=(2*u+1)*A := adjacent_central u
    have scaled : ((u+1)*B)^2=((2*u+1)*A)^2 := congrArg (fun n : ℕ => n^2) ratio
    change 16^(u+1) ≤ 4*(u+1)*((2*(u+1)).choose (u+1))^2
    rw [pow_succ,double_central]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<u+1)
    change 16^u ≤ 4*u*A^2 at hi
    change (u+1)*(16^u*16) ≤ (u+1)*(4*(u+1)*(2*B)^2)
    nlinarith only [Nat.mul_le_mul_right (16*(u+1)) hi,scaled,Nat.zero_le (A^2)]

theorem square_middle (k : ℕ) : 4^k ≤ 4*(k+1)*(k.choose (k/2))^2 := by
  let u := k/2
  by_cases z : u=0
  · have j : k=0 ∨ k=1 := by dsimp [u] at z;omega
    rcases j with rfl|rfl <;> decide
  have e := sharp_even u (by omega)
  have ev : (4:ℕ)^(2*u)=16^u := by rw [pow_mul];norm_num
  have parity : k=2*u ∨ k=2*u+1 := by dsimp [u];omega
  change 4^k ≤ 4*(k+1)*(k.choose u)^2
  rcases parity with he|ho
  · rw [he,ev]
    exact e.trans (Nat.mul_le_mul_right _ (by omega))
  · let A := (2*u).choose u
    let B := (2*u+1).choose u
    have ratio : (u+1)*B=(2*u+1)*A := adjacent_central u
    have scaled := congrArg (fun n : ℕ => n^2) ratio
    rw [ho,pow_succ,ev]
    change 16^u ≤ 4*u*A^2 at e
    change 16^u*4 ≤ 4*(2*u+1+1)*B^2
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<u+1)
    nlinarith only [Nat.mul_le_mul_right (4*(u+1)) e,scaled,Nat.zero_le (A^2),Nat.zero_le (u*A^2),Nat.zero_le (u^2*A^2)]
end MatchingRectangleFloor.HarmonicLayers
namespace MatchingRectangleFloor.HarmonicLayers

theorem binomial_drop (k i : ℕ) (hi : i<k/2) :
    k*(k.choose (k/2-i)) ≤ k*(k.choose (k/2-(i+1)))+4*(i+1)*(k.choose (k/2)) := by
  let v := k/2-i
  let n := k-v+1
  let A := (k.choose v : ℤ)
  let B := (k.choose (v-1) : ℤ)
  let C := (k.choose (k/2) : ℤ)
  have hv : 0<v := by dsimp [v];omega
  have e := choose_step k (v-1) (by dsimp [v];omega)
  rw [show v-1+1=v by omega, show k-(v-1)=n by dsimp [v,n];omega] at e
  have eq : A*(v:ℤ)=B*(n:ℤ) := by dsimp only [A,B];exact_mod_cast e
  have nv : (v:ℤ)≤(n:ℤ) := by exact_mod_cast (by dsimp [n,v];omega : v≤n)
  have np : (0:ℤ)<n := by dsimp [n];positivity
  have an : (0:ℤ)≤A := by dsimp [A];positivity
  have ac : A≤C := by dsimp only [A,C];exact_mod_cast Nat.choose_le_middle v k
  have ab : B≤A := by
    apply le_of_mul_le_mul_left (a:=(n:ℤ)) _ np
    nlinarith only [eq,mul_le_mul_of_nonneg_left nv an]
  have kn : (k:ℤ)≤2*(n:ℤ) := by exact_mod_cast (by dsimp [n,v];omega : k≤2*n)
  have diff : (n:ℤ)-(v:ℤ)≤2*((i:ℤ)+1) := by
    have e : n≤v+2*(i+1) := by dsimp [n,v];omega
    omega
  have p := mul_le_mul_of_nonneg_right kn (sub_nonneg.mpr ab)
  have q := mul_le_mul_of_nonneg_right diff an
  have s := mul_le_mul_of_nonneg_left ac (by positivity : (0:ℤ)≤4*(i+1))
  rw [show k/2-(i+1)=v-1 by dsimp [v];omega]
  have concl : (k:ℤ)*A≤(k:ℤ)*B+4*((i:ℤ)+1)*C := by nlinarith only [eq,p,q,s]
  dsimp only [A,B,C] at concl
  exact_mod_cast concl

theorem binomial_step_sum (k s : ℕ) (hs : s≤k/2) :
    k*k.choose (k/2) ≤ k*k.choose (k/2-s)+4*s^2*k.choose (k/2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have prev := ih (by omega)
    have step := binomial_drop k s hs
    nlinarith only [prev,step,Nat.zero_le (s*k.choose (k/2))]

theorem near_middle (k s : ℕ) (pos : 0<k) (hs : s≤k/2) (small : 16*s^2≤k) :
    3*k.choose (k/2)≤4*k.choose (k/2-s) := by
  have eq := binomial_step_sum k s hs
  have scale := Nat.mul_le_mul_right (k.choose (k/2)) small
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [eq,scale]

end MatchingRectangleFloor.HarmonicLayers
namespace MatchingRectangleFloor.HarmonicLayers

/-- An integral offset selected without floor-square-root conversion. -/
theorem choose_offset (k : ℕ) (large : 64≤k) :
    ∃ s : ℕ, 0<s ∧ s≤k/2 ∧ 16*s^2≤k ∧ k+1≤256*s^2 := by
  have existsAt : ∃ v : ℕ,k<64*v^2 := ⟨k+1,by nlinarith only [Nat.zero_le k,Nat.zero_le (k^2)]⟩
  let v := Nat.find existsAt
  have vg : k<64*v^2 := Nat.find_spec existsAt
  have vp : 1<v := by
    by_contra! e
    have h : v=0 ∨ v=1 := by omega
    rcases h with a|a <;> rw [a] at vg <;> omega
  let s := v-1
  have sv : s+1=v := by dsimp [s];omega
  have sp : 0<s := by omega
  have small : ¬k<64*s^2 := Nat.find_min existsAt (show s<v by omega)
  have big : k+1≤64*(s+1)^2 := by rw [sv];omega
  have ss : s ≤ s^2 := by nlinarith only [Nat.mul_le_mul_left s sp]
  refine ⟨s,sp,by omega,by omega,?_⟩
  nlinarith only [big,sp,ss]

theorem offcenter_scale (k L : ℕ) (a d C M : ℚ)
    (ap : 0 ≤ a) (dim : d=a*M) (mpos : 0<M) (cpos : 0≤C)
    (center : ((2^k:ℕ):ℚ)^2 ≤ 4*((k+1:ℕ):ℚ)*C^2)
    (drop : 3*C≤4*M) (wide : 1≤64*((k+1:ℕ):ℚ)*a^2)
    (area : a^2*d≤(L:ℚ)) :
    2^k ≤ 4096*(k+1)^2*L := by
  let m := ((k+1:ℕ):ℚ)
  have mp : 0 < m := by dsimp [m];positivity
  have p : a^3*M ≤ (L:ℚ) := by rw [dim] at area;nlinarith only [area]
  have c : C≤2*M := by linarith only [drop,mpos]
  have cc : C^2≤(2*M)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr c) (add_nonneg cpos (by positivity : 0≤2*M))]
  have loc : ((2^k:ℕ):ℚ)^2 ≤ 16*m*M^2 := by nlinarith only [center,mul_le_mul_of_nonneg_left cc (show 0≤4*m by positivity)]
  have cube : (1:ℚ)≤(64*m*a^2)^3 := by
    calc
      (1:ℚ) = 1^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) wide 3
  have sq : (a^3*M)^2 ≤ (L:ℚ)^2 := by
    apply pow_le_pow_left₀ (by positivity) p
  have mulc := mul_le_mul_of_nonneg_left cube (show 0 ≤ 16*m*M^2 by positivity)
  have muls := mul_le_mul_of_nonneg_right sq (show 0 ≤ 4194304*m^4 by positivity)
  have l2 : ((2^k:ℕ):ℚ)^2≤(4096*m^2*(L:ℚ))^2 := by
    nlinarith only [loc,mulc,muls,show 0 ≤ m^4*(L:ℚ)^2 by positivity]
  have all : ((2^k:ℕ):ℚ) ≤ 4096*m^2*(L:ℚ) := by
    by_contra! h
    have rhs : 0≤4096*m^2*(L:ℚ) := by positivity
    nlinarith only [l2,mul_pos (sub_pos.mpr h) (show 0<((2^k:ℕ):ℚ)+4096*m^2*(L:ℚ) by positivity)]
  dsimp only [m] at all
  exact_mod_cast all

end MatchingRectangleFloor.HarmonicLayers
namespace MatchingRectangleFloor.PairProfiles
open HarmonicLayers Values
theorem Game.harmonic_offcenter {k : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (G : Game (k+1) L) : 2^k ≤ 4096*(k+1)^2*Fintype.card L := by
  by_cases large : 64 ≤ k
  · obtain ⟨s,sp,hs,small,big⟩ := choose_offset k large
    let t := k/2-s
    have ht : 2*t ≤ k := by dsimp [t];omega
    let a := alpha k t
    let M := (k.choose t : ℚ)
    let C := (k.choose (k/2) : ℚ)
    let m := ((k+1:ℕ):ℚ)
    let b := ((t+1:ℕ):ℚ)
    let q := ((k+1-t:ℕ):ℚ)
    have ap : 0 < a := alpha_pos k t
    have mp : 0 < m := by dsimp [m];positivity
    have bp : 0 < b := by dsimp [b];positivity
    have qp : 0 < q := by dsimp [q];exact_mod_cast (by omega : 0 < k+1-t)
    have pp : 0 < M := by dsimp [M];exact_mod_cast Nat.choose_pos (by omega : t ≤ k)
    have bb : b^2 ≤ m*q := by
      have bm : b ≤ m := by dsimp [b,m];exact_mod_cast (by omega : t+1 ≤ k+1)
      have bq : b ≤ q := by dsimp [b,q];exact_mod_cast (by omega : t+1 ≤ k+1-t)
      simpa [pow_two] using mul_le_mul bm bq bp.le mp.le
    have h := G.harmonic_area ht
    change m*q*a^2*(M*a) ≤ (Fintype.card L : ℚ)*b^2 at h
    have areal : a^2*(a*M) ≤ Fintype.card L := by
      apply le_of_mul_le_mul_left (a:=b^2) _ (sq_pos_of_pos bp)
      nlinarith only [h,mul_le_mul_of_nonneg_right bb (show 0 ≤ a^2*(M*a) by positivity)]
    have aq : a*q = ((k-2*t+1:ℕ):ℚ) := by
      dsimp only [a,alpha,q]
      rw [show k+1-t=k-t+1 by omega]
      exact div_mul_cancel₀ _ (by positivity)
    have qm : q ≤ m := by dsimp [q,m];exact_mod_cast (by omega : k+1-t ≤ k+1)
    have low : 2*(s:ℚ) ≤ a*m := calc
      _ ≤ ((k-2*t+1:ℕ):ℚ) := by exact_mod_cast (by dsimp [t];omega : 2*s ≤ k-2*t+1)
      _ = a*q := aq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left qm ap.le
    have sq := pow_le_pow_left₀ (show (0:ℚ) ≤ 2*s by positivity) low 2
    have upper : m ≤ 256*(s:ℚ)^2 := by dsimp [m];exact_mod_cast big
    have wide : 1 ≤ 64*m*a^2 := by
      apply le_of_mul_le_mul_left (a:=m) _ mp
      nlinarith only [sq,upper]
    apply offcenter_scale k (Fintype.card L) a (a*M) C M ap.le rfl pp (by dsimp [C];positivity) _ _ wide areal
    · dsimp [C]
      have c := square_middle k
      have eq : (2^k)^2=4^k := by rw [←pow_mul,Nat.mul_comm k 2,pow_mul];norm_num
      rw [←eq] at c
      exact_mod_cast c
    · dsimp [C,M,t]
      exact_mod_cast near_middle k s (by omega) hs small
  · have h := G.harmonic_middle
    have small : k+1 ≤ 64 := by omega
    have sq := Nat.pow_le_pow_left small 2
    nlinarith only [h,Nat.mul_le_mul_left (Fintype.card L*(k+1)^2) sq]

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

namespace MatchingRectangleFloor.PairProfiles

/-- Feasible padded transcript depth in the legal-column matching rectangle model. -/
def HasDepth (m d : ℕ) : Prop := Nonempty (Game m (Fin (2^d)))

theorem feasible_upper (k h : ℕ) (hh : k+1≤2^h) :
    HasDepth (k+1) ((k+1)+13*h+6) := by
  obtain ⟨leaf,ans,rect,valid⟩ := PositiveThreshold.matching_kw_upper (k+1) h (by omega) hh
  exact ⟨⟨leaf,ans,fun π σ p q _ _ eq => rect π σ p q eq,valid⟩⟩

theorem depth_interval {k h : ℕ} (hh : k+1≤2^h) :
    ∃ D, HasDepth (k+1) D ∧ (∀ d,HasDepth (k+1) d → D≤d) ∧
         k≤D+4*h ∧ D≤k+1+13*h+6 := by
  classical
  have e : ∃ d,HasDepth (k+1) d := ⟨_,feasible_upper k h hh⟩
  refine ⟨Nat.find e,Nat.find_spec e,fun d hd => Nat.find_min' e hd,?_,Nat.find_min' e (feasible_upper k h hh)⟩
  obtain ⟨G⟩ := Nat.find_spec e
  exact matching_kw_depth_harmonic k (Nat.find e) h hh G.leaf G.ans G.rect G.correct

end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles

theorem matching_kw_depth_two_logs {k d h : ℕ} (hh : k+1 ≤ 2^h)
    (G : Game (k+1) (Fin (2^d))) : k ≤ d+2*h+12 := by
  have cnt := G.harmonic_offcenter
  rw [Fintype.card_fin] at cnt
  have bound : 2^k ≤ 2^(d+2*h+12) := calc
    2^k ≤ 4096*(k+1)^2*2^d := cnt
    _ ≤ 4096*(2^h)^2*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2))
    _ = _ := by
      rw [show (4096:ℕ)=2^12 by decide,←pow_mul,←pow_add,←pow_add]
      congr 1;omega
  by_contra! e
  have s : d+2*h+12+1≤k := by omega
  have z := (Nat.pow_le_pow_right (by decide : 0<2) s).trans bound
  rw [pow_succ] at z
  have p : 0<2^(d+2*h+12) := by positivity
  omega

theorem optimal_depth_interval {k h : ℕ} (hh : k+1 ≤ 2^h) :
    ∃ D, HasDepth (k+1) D ∧ (∀ d,HasDepth (k+1) d → D ≤ d) ∧
         k ≤ D+2*h+12 ∧ D ≤ k+1+13*h+6 := by
  obtain ⟨D,hd,minimum,_,upper⟩ := depth_interval hh
  exact ⟨D,hd,minimum,matching_kw_depth_two_logs hh hd.some,upper⟩

end MatchingRectangleFloor.PairProfiles
