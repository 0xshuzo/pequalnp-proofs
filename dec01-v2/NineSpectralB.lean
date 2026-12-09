import Mathlib

namespace ParityTree

inductive Prot (X Y O : Type) where
  | leaf (o : O)
  | alice (q : X → Bool) (no yes : Prot X Y O)
  | bob (q : Y → Bool) (no yes : Prot X Y O)

namespace Prot

def run (t : Prot X Y O) (x : X) (y : Y) : O :=
  match t with
  | .leaf o => o
  | .alice q a b => if q x then b.run x y else a.run x y
  | .bob q a b => if q y then b.run x y else a.run x y

def leaves (t : Prot X Y O) : ℕ :=
  match t with
  | .leaf _ => 1
  | .alice _ a b | .bob _ a b => a.leaves + b.leaves

end Prot

private lemma splitCard {V : Type} (s : Finset V) (q : V → Bool) :
    (s.filter (fun v => q v = false)).card + (s.filter (fun v => q v = true)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    cases h : q x <;> simp [Finset.filter_insert, h, hx] <;> omega

private lemma combine {u v l r a b z : ℕ}
    (hu : u ^ 2 ≤ l * a * z) (hv : v ^ 2 ≤ r * b * z) :
    (u+v)^2 ≤ (l+r)*(a+b)*z := by
  have hp := Nat.mul_le_mul hu hv
  have hcross : 2*u*v ≤ l*b*z + r*a*z := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 2*u*v)
    have hw := Nat.mul_le_mul_right (l*b*z+r*a*z) (Nat.le_of_lt h)
    have hd := sq_nonneg ((l:ℤ)*b*z-(r:ℤ)*a*z)
    zify at hp hh hw ⊢
    nlinarith only [hp, hh, hw, hd]
  nlinarith only [hu,hv,hcross]

/-- Every edge has a unique prescribed answer. For any one answer,
    its edges must have pairwise distinct left and right endpoints. -/
theorem mass {I X Y O : Type} (left : I → X) (right : I → Y) (label : I → O)
    (t : Prot X Y O) (S : Finset I) (A : Finset X) (B : Finset Y)
    (coverL : ∀ i ∈ S, left i ∈ A) (coverR : ∀ i ∈ S, right i ∈ B)
    (correct : ∀ i ∈ S, t.run (left i) (right i) = label i)
    (uniqueL : ∀ i ∈ S, ∀ j ∈ S, left i = left j → label i = label j → i = j)
    (uniqueR : ∀ i ∈ S, ∀ j ∈ S, right i = right j → label i = label j → i = j) :
    S.card ^ 2 ≤ t.leaves * A.card * B.card := by
  classical
  induction t generalizing S A B with
  | leaf o =>
    have h₁ : S.card ≤ A.card := Finset.card_le_card_of_injOn left coverL
      (fun i hi j hj h => uniqueL i hi j hj h ((correct i hi).symm.trans (correct j hj)))
    have h₂ : S.card ≤ B.card := Finset.card_le_card_of_injOn right coverR
      (fun i hi j hj h => uniqueR i hi j hj h ((correct i hi).symm.trans (correct j hj)))
    simpa [Prot.leaves, pow_two] using Nat.mul_le_mul h₁ h₂
  | alice q t₀ t₁ ih₀ ih₁ =>
    let S' := fun c : Bool => S.filter (fun i => q (left i) = c)
    let A' := fun c : Bool => A.filter (fun x => q x = c)
    have step (c : Bool) (t : Prot X Y O)
        (ih : ∀ (T : Finset I) (U : Finset X) (V : Finset Y),
          (∀ i ∈ T, left i ∈ U) → (∀ i ∈ T, right i ∈ V) →
          (∀ i ∈ T, t.run (left i) (right i) = label i) →
          (∀ i ∈ T, ∀ j ∈ T, left i = left j → label i = label j → i = j) →
          (∀ i ∈ T, ∀ j ∈ T, right i = right j → label i = label j → i = j) →
          T.card^2 ≤ t.leaves*U.card*V.card)
        (hc : ∀ i ∈ S' c, t.run (left i) (right i) = label i) :
        (S' c).card^2 ≤ t.leaves * (A' c).card * B.card := by
      refine ih _ _ _ ?_ ?_ hc ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨coverL i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      · exact fun i hi => coverR i (Finset.mem_filter.mp hi).1
      · exact fun i hi j hj => uniqueL i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      · exact fun i hi j hj => uniqueR i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have h₀ := step false t₀ ih₀ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h₁ := step true t₁ ih₁ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h := combine h₀ h₁
    dsimp [S', A'] at h
    rw [splitCard S (fun i => q (left i)), splitCard A q] at h
    exact h
  | bob q t₀ t₁ ih₀ ih₁ =>
    let S' := fun c : Bool => S.filter (fun i => q (right i) = c)
    let B' := fun c : Bool => B.filter (fun y => q y = c)
    have step (c : Bool) (t : Prot X Y O)
        (ih : ∀ (T : Finset I) (U : Finset X) (V : Finset Y),
          (∀ i ∈ T, left i ∈ U) → (∀ i ∈ T, right i ∈ V) →
          (∀ i ∈ T, t.run (left i) (right i) = label i) →
          (∀ i ∈ T, ∀ j ∈ T, left i = left j → label i = label j → i = j) →
          (∀ i ∈ T, ∀ j ∈ T, right i = right j → label i = label j → i = j) →
          T.card^2 ≤ t.leaves*U.card*V.card)
        (hc : ∀ i ∈ S' c, t.run (left i) (right i) = label i) :
        (S' c).card^2 ≤ t.leaves * (B' c).card * A.card := by
      rw [mul_right_comm]
      refine ih _ _ _ ?_ ?_ hc ?_ ?_
      · exact fun i hi => coverL i (Finset.mem_filter.mp hi).1
      · intro i hi
        exact Finset.mem_filter.mpr ⟨coverR i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      · exact fun i hi j hj => uniqueL i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      · exact fun i hi j hj => uniqueR i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have h₀ := step false t₀ ih₀ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h₁ := step true t₁ ih₁ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h := combine h₀ h₁
    dsimp [S', B'] at h
    rw [splitCard S (fun i => q (right i)), splitCard B q, mul_right_comm] at h
    exact h

end ParityTree

namespace ParityTree

abbrev Word (k : ℕ) := Fin k → Bool

def par {k : ℕ} (x : Word k) : Bool :=
  decide (((Finset.univ : Finset (Fin k)).filter (fun j => x j = true)).card % 2 = 1)

def KW {k : ℕ} (f : Word k → Bool) (x y : Word k) (i : Fin k) : Prop :=
  f x = true ∧ f y = false ∧ x i ≠ y i

def Solves (P : Prot X Y O) (R : X → Y → O → Prop) : Prop :=
  ∀ x y, (∃ o, R x y o) → R x y (P.run x y)

private def flip {k : ℕ} (x : Word k) (i : Fin k) : Word k :=
  fun j => if j = i then !(x j) else x j

private theorem flip_twice {k : ℕ} (x : Word k) (i : Fin k) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem par_flip {k : ℕ} (x : Word k) (i : Fin k) :
    par (flip x i) = !(par x) := by
  classical
  let T := (Finset.univ : Finset (Fin k)).filter (fun j => x j = true)
  let U := (Finset.univ : Finset (Fin k)).filter (fun j => flip x i j = true)
  have changeBit : (if x i then insert i U = T else insert i T = U) := by
    cases hx : x i
    · simp only [Bool.false_eq_true, if_false]
      ext j
      by_cases hj : j = i <;> simp [U, T, flip, hj, hx]
    · simp only [if_true]
      ext j
      by_cases hj : j = i <;> simp [U, T, flip, hj, hx]
  change decide (U.card % 2 = 1) = !(decide (T.card % 2 = 1))
  cases hx : x i with
  | false =>
    have hn : i ∉ T := by simp [T, hx]
    have hc : T.card + 1 = U.card := by
      simpa [hx, Finset.card_insert_of_notMem hn] using congrArg Finset.card (show insert i T = U from by simpa [hx] using changeBit)
    by_cases h : T.card % 2 = 1
    · have h' : U.card % 2 ≠ 1 := by omega
      simp [h, h']
    · have h' : U.card % 2 = 1 := by omega
      simp [h,h']
  | true =>
    have hn : i ∉ U := by simp [U, flip, hx]
    have hc : U.card + 1 = T.card := by
      simpa [Finset.card_insert_of_notMem hn] using congrArg Finset.card (show insert i U = T from by simpa [hx] using changeBit)
    by_cases h : T.card % 2 = 1
    · have h' : U.card % 2 ≠ 1 := by omega
      simp [h,h']
    · have h' : U.card % 2 = 1 := by omega
      simp [h,h']

end ParityTree
namespace ParityTree
end ParityTree
namespace ParityTree.Walsh
def signZ (b : Bool) : ℤ := if b then -1 else 1
def digit (b x : Bool) := signZ (b && x)
def chi (s x : Word n) : ℤ := ∏ i, digit (s i) (x i)
def hat (f : Word n → ℤ) (s : Word n) := ∑ x,chi s x*f x
def adj (f : Word n → ℤ) (y : Word n) := ∑ i,f (flip y i)
def eigen (s : Word n) := ∑ i,signZ (s i)

private theorem dot (x y : Word n) :
    (∑ s : Word n,chi s x*chi s y) = if x=y then (2:ℤ)^n else 0 := by
  classical
  simp only [chi,←Finset.prod_mul_distrib]
  let factor (i : Fin n) (b : Bool) := digit b (x i)*digit b (y i)
  change (∑ s : Fin n → Bool, ∏ i, factor i (s i))=_
  rw [←Fintype.prod_sum]
  have localTerm (i : Fin n) : (∑ b, factor i b) = if x i=y i then 2 else 0 := by
    cases ex:x i <;> cases ey:y i <;> simp [factor,ex,ey,Fintype.sum_bool,digit,signZ]
  simp_rw [localTerm]
  by_cases eq:x=y
  · simp [eq]
  · rw [if_neg eq]
    obtain ⟨i,ne⟩ : ∃ i,x i≠y i := by by_contra! h;exact eq (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg ne

theorem parseval (f : Word n → ℤ) : (∑ s,(hat f s)^2)=2^n*∑ x,(f x)^2 := by
  classical
  calc
    _ = ∑ s, ∑ x, ∑ z, (chi s x*chi s z)*(f x*f z) := by
      simp only [hat,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro s _
      apply Finset.sum_congr rfl;intro x _
      apply Finset.sum_congr rfl;intro z _;ring
    _ = ∑ x,∑ z,(∑ s,chi s x*chi s z)*(f x*f z) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro x _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [dot,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
          ←Finset.mul_sum,pow_two]

private theorem flip_char (s x : Word n) (i : Fin n) :
    chi s (flip x i)=signZ (s i)*chi s x := by
  classical
  let ratio (j : Fin n) := if j=i then signZ (s i) else 1
  have one (j : Fin n) : digit (s j) (flip x i j)=ratio j*digit (s j) (x j) := by
    by_cases eq:j=i
    · subst j;cases es:s i <;> cases ex:x i <;> simp [digit,signZ,ratio,flip,es,ex]
    · simp [ratio,eq,flip]
  simp only [chi,one,Finset.prod_mul_distrib]
  simp [ratio,Finset.prod_ite_eq']

theorem diagonal (f : Word n → ℤ) (s : Word n) : hat (adj f) s=eigen s*hat f s := by
  classical
  unfold hat adj eigen
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  let E : Word n ≃ Word n := ⟨fun x => flip x i,fun x => flip x i,fun x => flip_twice x i,fun x => flip_twice x i⟩
  have hs:=Equiv.sum_comp E (fun x => chi s x*f (flip x i))
  change (∑ x,chi s (flip x i)*f (flip (flip x i) i)) = _ at hs
  rw [←hs]
  simp only [flip_twice,flip_char,Finset.mul_sum,mul_assoc]
end ParityTree.Walsh
namespace ParityTree.Walsh
private def noneNine : Word 9 := fun _ => false
private def allNine : Word 9 := fun _ => true
private def unitNine (i : Fin 9) : Word 9 := fun j => decide (j=i)
private def coNine (i : Fin 9) : Word 9 := fun j => decide (j≠i)
private def hit (s t : Word 9) : ℤ := if s=t then 1 else 0
private def extra (s : Word 9) : ℤ := 80*(hit s noneNine+hit s allNine) +
    48*∑ i, (hit s (unitNine i)+hit s (coNine i))
private theorem modes : ∀ s : Word 9,1+extra s≤(eigen s)^2 := by decide +kernel
private theorem at_zero : ∀ x : Word 9, chi noneNine x=1 := by decide +kernel
private theorem at_all : ∀ x : Word 9,chi allNine x=signZ (par x) := by decide +kernel
private theorem at_unit : ∀ (i : Fin 9) (x : Word 9),chi (unitNine i) x=signZ (x i) := by decide +kernel
private theorem at_co : ∀ (i : Fin 9) (x : Word 9),chi (coNine i) x=signZ (par x)*signZ (x i) := by decide +kernel

theorem nine_modes (f : Word 9 → ℤ) :
    512*(∑ x,(f x)^2)+80*((hat f noneNine)^2+(hat f allNine)^2)+
      48*∑ i, ((hat f (unitNine i))^2+(hat f (coNine i))^2) ≤
    512*∑ y,(adj f y)^2 := by
  classical
  let z (s : Word 9) := (hat f s)^2
  have hitSum (t : Word 9) : (∑ s,hit s t*z s)=z t := by simp [hit,ite_mul]
  have fsum : (∑ s,z s) = 512*∑ x,(f x)^2 := by simpa only [z,show (2:ℤ)^9=512 by decide] using parseval f
  have both (i : Fin 9) : (∑ s,(hit s (unitNine i)+hit s (coNine i))*z s)=z (unitNine i)+z (coNine i) := by
    simp only [add_mul,Finset.sum_add_distrib,hitSum]
  have aggregate : (∑ s,∑ i,(hit s (unitNine i)+hit s (coNine i))*z s)=∑ i,(z (unitNine i)+z (coNine i)) := by
    rw [Finset.sum_comm];simp only [both]
  have pt (s : Word 9) : (1+extra s)*z s = z s+80*(hit s noneNine*z s+hit s allNine*z s)+
      48*∑ i,(hit s (unitNine i)+hit s (coNine i))*z s := by
    unfold extra;rw [←Finset.sum_mul];ring
  have prod : (∑ s,(1+extra s)*z s)=
      512*(∑ x,(f x)^2)+80*(z noneNine+z allNine)+48*∑ i,(z (unitNine i)+z (coNine i)) := by
    simp only [pt,Finset.sum_add_distrib,←Finset.mul_sum,hitSum,fsum,aggregate]
  have le:=Finset.sum_le_sum (s:=Finset.univ) (fun s _ => mul_le_mul_of_nonneg_right (modes s) (sq_nonneg (hat f s)))
  change (∑ s,(1+extra s)*z s)≤_ at le
  rw [prod] at le
  have eq : (∑ s,(eigen s)^2*(hat f s)^2) = 512*∑ y,(adj f y)^2 := by
    simp only [←mul_pow,←diagonal]
    simpa only [show (2:ℤ)^9=512 by decide] using parseval (adj f)
  exact le.trans_eq eq

def indicator (A : Finset (Word 9)) (x : Word 9) : ℤ := if x∈A then 1 else 0
private theorem hat_at (A : Finset (Word 9)) (s : Word 9) : hat (indicator A) s=∑ x∈A,chi s x := by
  classical
  simp [hat,indicator,mul_ite,Finset.sum_ite_mem]
def bias (A : Finset (Word 9)) (i : Fin 9) : ℤ := (A.card:ℤ)-2*((A.filter (fun x => x i=true)).card:Nat)

theorem nine_physical_spectral (A : Finset (Word 9)) (oddSide : ∀ x∈A,par x=true) :
    256*(A.card:ℤ)+80*(A.card:ℤ)^2+48*(∑ i,(bias A i)^2) ≤
      256*∑ y,(adj (indicator A) y)^2 := by
  classical
  let f:=indicator A
  have sumf : (∑ x,(f x)^2)=(A.card:ℤ) := by simp [f,indicator,ite_pow,Finset.sum_boole]
  have zero : hat f noneNine=(A.card:ℤ) := by rw [hat_at];simp only [at_zero,Finset.sum_const,Int.nsmul_eq_mul,one_mul,mul_one]
  have all : hat f allNine=-(A.card:ℤ) := by
    rw [hat_at]
    calc
      _ = ∑ _x∈A,(-1:ℤ) := Finset.sum_congr rfl (fun x hx => by rw [at_all,oddSide x hx];rfl)
      _ = _ := by simp
  have unit (i : Fin 9) : hat f (unitNine i)=bias A i := by
    have pt (x : Word 9) : signZ (x i)=1-2*(if x i=true then 1 else 0) := by cases e:x i <;> decide
    rw [hat_at];simp only [at_unit,pt,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole]
    simp [bias]
  have co (i : Fin 9) : hat f (coNine i) = -(bias A i) := by
    rw [←unit,hat_at,hat_at,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x hx => by rw [at_co,at_unit,oddSide x hx];cases e:x i <;> decide)
  have z:=nine_modes f
  simp only [zero,all,unit,co,sumf,neg_sq,←two_mul,←Finset.mul_sum] at z
  linarith
end ParityTree.Walsh
