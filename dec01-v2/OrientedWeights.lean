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
namespace ParityTree
private theorem weighted_add (a b u v : Nat) :
    a*b*(u+v)^2 ≤ (a+b)*(b*u^2+a*v^2) := by
  zify
  nlinarith only [sq_nonneg ((b:ℤ)*u-(a:ℤ)*v)]

def sqMass (w : Word n → Nat) (A : Finset (Word n)) := ∑ x∈A,(w x)^2
def wDegree (w : Word n → Nat) (A : Finset (Word n)) (y : Word n) :=
  ∑ i : Fin n, if flip y i∈A then w (flip y i) else 0
private theorem massCut (w : Word n → Nat) (A : Finset (Word n)) (q : Word n → Bool) :
    sqMass w (A.filter (fun x => q x=false))+sqMass w (A.filter (fun x => q x=true))=sqMass w A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [sqMass]
  | @insert x A hx ih =>
    unfold sqMass at *
    cases h : q x <;> simp [Finset.filter_insert,h,hx] <;> omega
def sideOf (A : Finset (Word n)) (i : Fin n) := decide (∃ x∈A,x i=true)
def charge (Z : Fin n × Bool → Nat) : Prot (Word n) (Word n) (Fin n) → Finset (Word n) → Nat
  | .leaf i,A => Z (i,sideOf A i)
  | .alice q p t,A => charge Z p (A.filter (fun x => q x=false))+charge Z t (A.filter (fun x => q x=true))
  | .bob _ p t,A => charge Z p A+charge Z t A

private theorem chargeSum (p : Prot (Word n) (Word n) (Fin n)) (A : Finset (Word n)) (Z : Fin n × Bool → Nat) :
    charge Z p A=∑ g,charge (fun h => if h=g then 1 else 0) p A * Z g := by
  classical
  induction p generalizing A with
  | leaf i => simp [charge,ite_mul]
  | alice q p t hp ht =>
    simp only [charge,add_mul,Finset.sum_add_distrib,←hp,←ht]
  | bob q p t hp ht =>
    simp only [charge,add_mul,Finset.sum_add_distrib,←hp,←ht]

def orientDegree (Z : Fin n × Bool → Nat) (w : Word n → Nat) (A : Finset (Word n)) (y : Word n) :=
  ∑ i : Fin n, if flip y i∈A then Z (i,flip y i i)*w (flip y i) else 0

private theorem orientSplit (Z : Fin n × Bool → Nat) (w : Word n → Nat) (A : Finset (Word n)) (q : Word n → Bool) (y : Word n) :
    orientDegree Z w (A.filter (fun x => q x=false)) y+orientDegree Z w (A.filter (fun x => q x=true)) y=orientDegree Z w A y := by
  simp only [orientDegree,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  cases eq:q (flip y i) <;> simp [eq]
/-- Integer row weights on any physical parity-game rectangle. -/
theorem orientedEnergy (Z : Fin n × Bool → Nat) (p : Prot (Word n) (Word n) (Fin n)) (w : Word n → Nat) (wpos : ∀ x,0<w x)
    (A B : Finset (Word n)) (valid : ∀ x∈A,∀ y∈B,x (p.run x y) ≠ y (p.run x y)) :
    (∑ y∈B,(orientDegree Z w A y)^2) ≤ sqMass w A*charge (fun g => (Z g)^2) p A := by
  classical
  induction p generalizing A B with
  | leaf o =>
    have term (y : Word n) (hy : y∈B) : orientDegree Z w A y =
        if flip y o∈A then Z (o,sideOf A o)*w (flip y o) else 0 := by
      unfold orientDegree
      rw [Finset.sum_eq_single o]
      · by_cases ax:flip y o∈A
        · have active : (flip y o) o=sideOf A o := by
            have good : ∀ x∈A,x o ≠ y o := fun x hx => valid x hx y hy
            cases bit:(flip y o) o
            · have none : ¬∃ x∈A,x o=true := by
                rintro ⟨x,hx,h⟩
                have a:=good _ ax;have b:=good _ hx
                cases e:y o <;> simp_all
              simp [sideOf,none]
            · have one : ∃ x∈A,x o=true := ⟨_,ax,bit⟩
              simp [sideOf,one]
          rw [if_pos ax,if_pos ax,active]
        · simp [ax]
      · intro i _ ne
        have notin : flip y i∉A := by
          intro bad
          have h:=valid (flip y i) bad y hy
          change flip y i o ≠ y o at h
          exact h (by simp [flip,Ne.symm ne])
        simp [notin]
      · simp
    let D:=B.filter (fun y => flip y o∈A)
    have im : D.image (fun y => flip y o) ⊆ A := by
      intro x hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx;exact (Finset.mem_filter.mp hy).2
    have inj : Set.InjOn (fun y => flip y o) (D : Set (Word n)) :=
      fun y _ z _ h => by simpa only [flip_twice] using congrArg (fun a => flip a o) h
    calc
      _ = ∑ y∈D,(Z (o,sideOf A o))^2*(w (flip y o))^2 := by
        simp only [D,Finset.sum_filter];apply Finset.sum_congr rfl;intro y hy
        rw [term y hy];split <;> simp_all [mul_pow]
      _ = (Z (o,sideOf A o))^2*∑ x∈D.image (fun y => flip y o),(w x)^2 := by
        rw [Finset.sum_image inj,Finset.mul_sum]
      _ ≤ (Z (o,sideOf A o))^2*∑ x∈A,(w x)^2 := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg im (fun x _ _ => Nat.zero_le _))
      _ = _ := by simp [sqMass,charge,mul_comm]
  | bob q p t hp ht =>
    let C (b : Bool) := B.filter (fun y => q y=b)
    have hl:=hp A (C false) (by
      intro x ax y byy; obtain ⟨by',ans⟩:=Finset.mem_filter.mp byy
      simpa [Prot.run,ans] using valid x ax y by')
    have hr:=ht A (C true) (by
      intro x ax y byy; obtain ⟨by',ans⟩:=Finset.mem_filter.mp byy
      simpa [Prot.run,ans] using valid x ax y by')
    have both:=Nat.add_le_add hl hr
    have split : B=C false ∪ C true := by ext y;cases eq:q y <;> simp [C,eq]
    have dis : Disjoint (C false) (C true) := by
      apply Finset.disjoint_left.mpr;intro y ha hb
      have l:=(Finset.mem_filter.mp ha).2;have r:=(Finset.mem_filter.mp hb).2
      simp_all
    rw [split,Finset.sum_union dis]
    simpa only [charge,Nat.mul_add] using both
  | alice q p t hp ht =>
    let C (b : Bool) := A.filter (fun x => q x=b)
    have hl:=hp (C false) B (by
      intro x ax y byy; obtain ⟨ax',ans⟩:=Finset.mem_filter.mp ax
      simpa [Prot.run,ans] using valid x ax' y byy)
    have hr:=ht (C true) B (by
      intro x ax y byy; obtain ⟨ax',ans⟩:=Finset.mem_filter.mp ax
      simpa [Prot.run,ans] using valid x ax' y byy)
    have count: sqMass w (C false)+sqMass w (C true)=sqMass w A := massCut w A q
    change _ ≤ sqMass w A*((charge (fun g => (Z g)^2) p (C false))+(charge (fun g => (Z g)^2) t (C true)))
    have empty (z : Bool) (h : sqMass w (C z)=0) (y : Word n) : orientDegree Z w (C z) y=0 := by
      have no : C z=∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨x,hx⟩
        have le : (w x)^2 ≤ sqMass w (C z) := Finset.single_le_sum (fun x _ => Nat.zero_le ((w x)^2)) hx
        have pos : 0 < (w x)^2 := pow_pos (wpos x) 2
        omega
      simp [orientDegree,no]
    by_cases l : (sqMass w (C false))=0
    · have e (y : Word n) : orientDegree Z w A y=orientDegree Z w (C true) y := by
        simpa [C,empty false l y] using (orientSplit Z w A q y).symm
      simp_rw [e];rw [l,zero_add] at count
      exact hr.trans (Nat.mul_le_mul (by omega) (by omega))
    by_cases r : (sqMass w (C true))=0
    · have e (y : Word n) : orientDegree Z w A y=orientDegree Z w (C false) y := by
        simpa [C,empty true r y] using (orientSplit Z w A q y).symm
      simp_rw [e];rw [r,add_zero] at count
      exact hl.trans (Nat.mul_le_mul (by omega) (by omega))
    let a:=(sqMass w (C false))
    let b:=(sqMass w (C true))
    have item (y : Word n) : a*b*(orientDegree Z w A y)^2 ≤ (a+b)*
        (b*(orientDegree Z w (C false) y)^2+a*(orientDegree Z w (C true) y)^2) := by
      rw [←orientSplit Z w A q y];exact weighted_add _ _ _ _
    have total:=Finset.sum_le_sum (s:=B) (fun y _ => item y)
    simp only [←Finset.mul_sum,Finset.sum_add_distrib] at total
    have combined:=(Nat.mul_le_mul_left (a+b) (Nat.add_le_add (Nat.mul_le_mul_left b hl) (Nat.mul_le_mul_left a hr)))
    have end' : (a+b)*(b*((sqMass w (C false))*(charge (fun g => (Z g)^2) p (C false)))+a*((sqMass w (C true))*(charge (fun g => (Z g)^2) t (C true)))) =
        a*b*((sqMass w A)*((charge (fun g => (Z g)^2) p (C false))+(charge (fun g => (Z g)^2) t (C true)))) := by rw [←count];dsimp only [a,b];ring
    rw [end'] at combined
    have positive : 0<a*b := Nat.mul_pos (Nat.pos_of_ne_zero l) (Nat.pos_of_ne_zero r)
    exact Nat.le_of_mul_le_mul_left (total.trans combined) positive
theorem directedWeights (p : Prot (Word n) (Word n) (Fin n)) (A B : Finset (Word n))
    (valid : ∀ x∈A,∀ y∈B,x (p.run x y) ≠ y (p.run x y)) :
    ∃ counts : Fin n × Bool → Nat,(∑ g,counts g)=p.leaves ∧
    ∀ (Z : Fin n × Bool → Nat) (w : Word n → Nat), (∀ x,0<w x) →
      (∑ y∈B,(orientDegree Z w A y)^2) ≤ sqMass w A*∑ g,counts g*(Z g)^2 := by
  refine ⟨fun g => charge (fun h => if h=g then 1 else 0) p A,?_,?_⟩
  · have const : ∀ (t : Prot (Word n) (Word n) (Fin n)) (D : Finset (Word n)),charge (fun _ => 1) t D=t.leaves := by
      intro t;induction t with
      | leaf => intro D;rfl
      | alice q p t hp ht | bob q p t hp ht => intro D;simp [charge,hp,ht,Prot.leaves]
    simpa only [mul_one,const] using (chargeSum p A (fun _ => 1)).symm
  · intro Z w wp
    simpa only [←chargeSum] using orientedEnergy Z p w wp A B valid
end ParityTree
