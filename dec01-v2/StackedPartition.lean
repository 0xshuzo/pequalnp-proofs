import Mathlib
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
namespace MatchingRectangleFloor.Partition
open Finset Harmonic
variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
local notation "R" => Equiv.Perm V
local notation "C" => Finset V × Finset V

theorem grade_sum {C I : Type} [DecidableEq I] (S : Finset C) (K : Finset I) (g : C → I) (f : I → C → ℚ)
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
