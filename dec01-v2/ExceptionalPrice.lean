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
private theorem wSplit (w : Word n → Nat) (A : Finset (Word n)) (q : Word n → Bool) (y : Word n) :
    wDegree w (A.filter (fun x => q x=false)) y+wDegree w (A.filter (fun x => q x=true)) y=wDegree w A y := by
  simp only [wDegree,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  cases eq:q (flip y i) <;> simp [eq]
/-- Integer row weights on any physical parity-game rectangle. -/
theorem weightedEnergy (p : Prot (Word n) (Word n) (Fin n)) (w : Word n → Nat) (wpos : ∀ x,0<w x)
    (A B : Finset (Word n)) (valid : ∀ x∈A,∀ y∈B,x (p.run x y) ≠ y (p.run x y)) :
    (∑ y∈B,(wDegree w A y)^2) ≤ sqMass w A*p.leaves := by
  classical
  induction p generalizing A B with
  | leaf o =>
    have term (y : Word n) (hy : y∈B) : wDegree w A y = if flip y o∈A then w (flip y o) else 0 := by
      unfold wDegree
      apply Finset.sum_eq_single o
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
      _ = ∑ y∈D,(w (flip y o))^2 := by
        simp only [D,Finset.sum_filter];apply Finset.sum_congr rfl;intro y hy
        rw [term y hy];split <;> simp_all
      _ = ∑ x∈D.image (fun y => flip y o),(w x)^2 := by rw [Finset.sum_image inj]
      _ ≤ ∑ x∈A,(w x)^2 := Finset.sum_le_sum_of_subset_of_nonneg im (fun x _ _ => Nat.zero_le _)
      _ = _ := by simp [sqMass,Prot.leaves]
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
    simpa only [Prot.leaves,Nat.mul_add] using both
  | alice q p t hp ht =>
    let C (b : Bool) := A.filter (fun x => q x=b)
    have hl:=hp (C false) B (by
      intro x ax y byy; obtain ⟨ax',ans⟩:=Finset.mem_filter.mp ax
      simpa [Prot.run,ans] using valid x ax' y byy)
    have hr:=ht (C true) B (by
      intro x ax y byy; obtain ⟨ax',ans⟩:=Finset.mem_filter.mp ax
      simpa [Prot.run,ans] using valid x ax' y byy)
    have count: sqMass w (C false)+sqMass w (C true)=sqMass w A := massCut w A q
    change _ ≤ sqMass w A*(p.leaves+t.leaves)
    have empty (z : Bool) (h : sqMass w (C z)=0) (y : Word n) : wDegree w (C z) y=0 := by
      have no : C z=∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨x,hx⟩
        have le : (w x)^2 ≤ sqMass w (C z) := Finset.single_le_sum (fun x _ => Nat.zero_le ((w x)^2)) hx
        have pos : 0 < (w x)^2 := pow_pos (wpos x) 2
        omega
      simp [wDegree,no]
    by_cases l : (sqMass w (C false))=0
    · have e (y : Word n) : wDegree w A y=wDegree w (C true) y := by
        simpa [C,empty false l y] using (wSplit w A q y).symm
      simp_rw [e];rw [l,zero_add] at count
      exact hr.trans (Nat.mul_le_mul (by omega) (by omega))
    by_cases r : (sqMass w (C true))=0
    · have e (y : Word n) : wDegree w A y=wDegree w (C false) y := by
        simpa [C,empty true r y] using (wSplit w A q y).symm
      simp_rw [e];rw [r,add_zero] at count
      exact hl.trans (Nat.mul_le_mul (by omega) (by omega))
    let a:=(sqMass w (C false))
    let b:=(sqMass w (C true))
    have item (y : Word n) : a*b*(wDegree w A y)^2 ≤ (a+b)*
        (b*(wDegree w (C false) y)^2+a*(wDegree w (C true) y)^2) := by
      rw [←wSplit w A q y];exact weighted_add _ _ _ _
    have total:=Finset.sum_le_sum (s:=B) (fun y _ => item y)
    simp only [←Finset.mul_sum,Finset.sum_add_distrib] at total
    have combined:=(Nat.mul_le_mul_left (a+b) (Nat.add_le_add (Nat.mul_le_mul_left b hl) (Nat.mul_le_mul_left a hr)))
    have end' : (a+b)*(b*((sqMass w (C false))*p.leaves)+a*((sqMass w (C true))*t.leaves)) =
        a*b*((sqMass w A)*(p.leaves+t.leaves)) := by rw [←count];dsimp only [a,b];ring
    rw [end'] at combined
    have positive : 0<a*b := Nat.mul_pos (Nat.pos_of_ne_zero l) (Nat.pos_of_ne_zero r)
    exact Nat.le_of_mul_le_mul_left (total.trans combined) positive
end ParityTree
namespace ParityTree
private def shore (k : Nat) (s : Bool) := (Finset.univ : Finset (Word k)).filter (fun x => par x = s)
private theorem fiberSum {X I : Type} [Fintype I] [DecidableEq I] (π : X → I)
    (D : Finset X) (g : I → Nat) (c : Nat)
    (uniform : ∀ i,(D.filter (fun x => π x=i)).card=c) :
    (∑ x∈D,g (π x))=c * ∑ i,g i := by
  classical
  calc
    _ = ∑ x∈D,∑ i : I,if π x=i then g i else 0 := by simp
    _ = ∑ i : I,∑ x∈D,if π x=i then g i else 0 := Finset.sum_comm
    _ = ∑ i : I,c*g i := by
      apply Finset.sum_congr rfl;intro i _
      rw [←Finset.sum_filter];simp [uniform]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A weighted certificate can be evaluated on local syndromes when both physical
shores have equal-size fibers and each coordinate flip acts on the syndromes. -/
theorem quotientPrice {I : Type} [Fintype I] [DecidableEq I] (π : Word n → I)
    (step : Fin n → I → I) (C : Finset I) (w : I → Nat) (wpos : ∀ i,0<w i)
    (c : Nat) (pos : 0<c)
    (uniform : ∀ (b : Bool) (i : I),((shore n b).filter (fun x => π x=i)).card=c)
    (flipStep : ∀ y i,π (flip y i)=step i (π y))
    (p : Prot (Word n) (Word n) (Fin n))
    (ok : ∀ x,par x=true → π x∈C → ∀ y,par y=false → x (p.run x y)≠y (p.run x y)) :
    (∑ z : I, (∑ i : Fin n,if step i z∈C then w (step i z) else 0)^2)
      ≤ (∑ z∈C,(w z)^2)*p.leaves := by
  classical
  let A:=(shore n true).filter (fun x => π x∈C)
  let W (x : Word n):=w (π x)
  let d (z : I):=∑ i : Fin n,if step i z∈C then w (step i z) else 0
  have hw:=weightedEnergy p W (fun x => wpos (π x)) A (shore n false) (by
    intro x hx y hy
    obtain ⟨ax,sel⟩:=Finset.mem_filter.mp hx
    exact ok x (Finset.mem_filter.mp ax).2 sel y (Finset.mem_filter.mp hy).2)
  have same (y : Word n) (hy : y∈shore n false) : wDegree W A y=d (π y) := by
    have ey:par y=false := (Finset.mem_filter.mp hy).2
    simp [wDegree,d,W,A,shore,par_flip,ey,flipStep]
  have left : (∑ y∈shore n false,(wDegree W A y)^2)=c*∑ z : I,(d z)^2 := by
    calc
      _ = ∑ y∈shore n false,(d (π y))^2 := Finset.sum_congr rfl (fun y hy => congrArg (fun t : Nat => t^2) (same y hy))
      _ = _ := fiberSum π (shore n false) (fun z => (d z)^2) c (uniform false)
  have right : sqMass W A=c*∑ z∈C,(w z)^2 := by
    unfold sqMass;dsimp only [A,W]
    rw [Finset.sum_filter]
    have h:=fiberSum π (shore n true) (fun z => if z∈C then (w z)^2 else 0) c (uniform true)
    simpa using h
  rw [left,right,Nat.mul_assoc] at hw
  exact Nat.le_of_mul_le_mul_left hw pos
end ParityTree

namespace ParityTree
private theorem shoreCard (m : ℕ) (s : Bool) : (shore (m+1) s).card = 2^m := by
  let i : Fin (m+1) := 0
  have cross (b : Bool) : (shore (m+1) b).card ≤ (shore (m+1) (!b)).card := by
    apply Finset.card_le_card_of_injOn (fun x => flip x i)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [par_flip,(Finset.mem_filter.mp hx).2]⟩
    · intro x hx y hy h
      simpa only [flip_twice] using congrArg (fun u => flip u i) h
  have eq : (shore (m+1) false).card = (shore (m+1) true).card := Nat.le_antisymm (cross false) (cross true)
  have total := splitCard (Finset.univ : Finset (Word (m+1))) par
  change (shore (m+1) false).card + (shore (m+1) true).card = Finset.univ.card at total
  have width : (Finset.univ : Finset (Word (m+1))).card = 2^(m+1) := by simp [Word,Fintype.card_pi_const]
  rw [width,pow_succ] at total
  cases s <;> omega

end ParityTree
namespace ParityTree.LabelMinor
abbrev Boards (m n : Nat) := Word m × Word n
abbrev Tree (m n : Nat) := Prot (Boards m n) (Boards m n) (Sum (Fin m) (Fin n))
def bit (x : Boards m n) : Sum (Fin m) (Fin n) → Bool := Sum.elim x.1 x.2
def wires (E : (Fin m ⊕ Fin n) ≃ Fin k) (x : Boards m n) : Word k := fun a => bit x (E.symm a)
def firstQuery (E : (Fin m ⊕ Fin n) ≃ Fin k) (x : Word k) : Bool := par (fun i => x (E (.inl i)))
private def pop (x : Word n) := ((Finset.univ : Finset (Fin n)).filter (fun i => x i=true)).card
private theorem popSum (x : Word n) : pop x=∑ i,if x i=true then 1 else 0 := by simp [pop,Finset.sum_boole]
private theorem packPop (E : (Fin m ⊕ Fin n) ≃ Fin k) (x : Boards m n) :
    pop (wires E x)=pop x.1+pop x.2 := by
  simp only [popSum]
  rw [←Equiv.sum_comp E (fun a => if wires E x a=true then (1:Nat) else 0)]
  simp only [wires,Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type]
  rfl
private theorem packPar (E : (Fin m ⊕ Fin n) ≃ Fin k) (x : Boards m n) :
    par (wires E x)=decide (par x.1≠par x.2) := by
  change decide (pop (wires E x)%2=1)=decide (decide (pop x.1%2=1)≠decide (pop x.2%2=1))
  rw [packPop]
  by_cases a:pop x.1%2=1 <;> by_cases b:pop x.2%2=1 <;> simp_all <;> omega
end ParityTree.LabelMinor
namespace ParityTree.LabelMinor
def loc (E : (Fin m ⊕ Fin n) ≃ Fin k) (x : Word k) : Word m := fun i => x (E (.inl i))
def extw (E : (Fin m ⊕ Fin n) ≃ Fin k) (x : Word k) : Word n := fun i => x (E (.inr i))
private theorem bothBack (E : (Fin m ⊕ Fin n) ≃ Fin k) (x : Word k) :
    wires E (loc E x,extw E x)=x := by
  funext j
  obtain ⟨a,rfl⟩:=E.surjective j
  cases a <;> simp [wires,bit,loc,extw]
private theorem uniformLoc (E : (Fin m ⊕ Fin (n+1)) ≃ Fin k) (b : Bool) (v : Word m) :
    ((shore k b).filter (fun x => loc E x=v)).card=2^n := by
  classical
  let phase := if b then !(par v) else par v
  have transfer : ∀ b a d : Bool, (decide (a≠d)=b ↔ d=(if b then !a else a)) := by decide
  have flipBack (w : Word (n+1)) : extw E (wires E (v,w))=w := by
    funext i;simp [extw,wires,bit]
  have same : (shore k b).filter (fun x => loc E x=v) =
      (shore (n+1) phase).image (fun w => wires E (v,w)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,lh⟩:=Finset.mem_filter.mp hx
      have ph:par x=b := (Finset.mem_filter.mp h).2
      have inv:wires E (v,extw E x)=x := lh ▸ bothBack E x
      refine Finset.mem_image.mpr ⟨extw E x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,inv⟩
      apply (transfer b (par v) _).1
      rw [←inv] at ph;simpa only [packPar] using ph
    · intro hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      have ph:= (transfer b (par v) (par w)).2 (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · simpa only [packPar] using ph
      · funext i;simp [loc,wires,bit]
  have inj : Set.InjOn (fun w => wires E (v,w)) (shore (n+1) phase : Set _) := by
    intro a _ u _ eq
    simpa only [flipBack] using congrArg (extw E) eq
  rw [same,Finset.card_image_of_injOn inj,shoreCard]

private def localStep (E : (Fin m ⊕ Fin n) ≃ Fin k) (i : Fin k) (v : Word m) :=
  match E.symm i with | .inl j => flip v j | .inr _ => v

private theorem stepLoc (E : (Fin m ⊕ Fin n) ≃ Fin k) (y : Word k) (i : Fin k) :
    loc E (flip y i)=localStep E i (loc E y) := by
  obtain ⟨t,rfl⟩:=E.surjective i
  funext j
  cases t <;> simp [loc,localStep,flip]

/-- Physical conditional cost of one opening branch depending on m chosen
coordinates. All omitted coordinates remain available to later queries. -/
theorem coordinatePrice (E : (Fin m ⊕ Fin (n+1)) ≃ Fin k) (C : Finset (Word m))
    (w : Word m → Nat) (wp : ∀ i,0<w i) (p : Prot (Word k) (Word k) (Fin k))
    (ok : ∀ x,par x=true → loc E x∈C → ∀ y,par y=false → x (p.run x y)≠y (p.run x y)) :
    (∑ v : Word m, ((n+1)*(if v∈C then w v else 0)+
      ∑ i : Fin m, if flip v i∈C then w (flip v i) else 0)^2) ≤ (∑ v∈C,(w v)^2)*p.leaves := by
  have h:=quotientPrice (loc E) (localStep E) C w wp (2^n) (by positivity) (uniformLoc E) (stepLoc E) p ok
  have inner (v : Word m) : (∑ i : Fin k, if localStep E i v∈C then w (localStep E i v) else 0)=
      (n+1)*(if v∈C then w v else 0)+(∑ i : Fin m,if flip v i∈C then w (flip v i) else 0) := by
    rw [←Equiv.sum_comp E (fun i => if localStep E i v∈C then w (localStep E i v) else 0),Fintype.sum_sum_type]
    simp [localStep,Nat.nsmul_eq_mul,add_comm]
  simpa only [inner] using h
end ParityTree.LabelMinor

namespace ParityTree
open scoped BigOperators

private abbrev Dir (k : ℕ) := Fin k × Bool
private def edges {k : ℕ} (A B : Finset (Word k)) (g : Dir k) :=
  A.filter (fun x => x g.1 = g.2 ∧ flip x g.1 ∈ B)
private def bagSum (s : List ℕ) := s.sum
private def area (s : List ℕ) := (s.map fun e => e^2).sum
private def bagLeaves {G : Type} [Fintype G] (v : G → List ℕ) := ∑ i, (v i).length
private def GA {G : Type} [Fintype G] (v : G → List ℕ) := ∑ i, area (v i)

private theorem splitEdges {k : ℕ} (A B : Finset (Word k)) (g : Dir k)
    (q : Word k → Bool) :
    (edges (A.filter (fun x => q x = false)) B g).card +
       (edges (A.filter (fun x => q x = true)) B g).card = (edges A B g).card ∧
    (edges A (B.filter (fun x => q x = false)) g).card +
       (edges A (B.filter (fun x => q x = true)) g).card = (edges A B g).card := by
  classical
  have hl (c : Bool) : edges (A.filter (fun x => q x = c)) B g =
      (edges A B g).filter (fun x => q x = c) := by
    ext x
    simp [edges, and_assoc, and_comm, and_left_comm]
  have hr (c : Bool) : edges A (B.filter (fun x => q x = c)) g =
      (edges A B g).filter (fun x => q (flip x g.1) = c) := by
    ext x
    simp [edges, and_assoc, and_comm, and_left_comm]
  constructor
  · simpa only [hl] using (splitCard (edges A B g) q)
  · simpa only [hr] using (splitCard (edges A B g) (fun x => q (flip x g.1)))

private theorem mergeBags {G : Type} [Fintype G] (u v : G → List ℕ) :
    bagLeaves (fun g => u g ++ v g) = bagLeaves u + bagLeaves v ∧
    GA (fun g => u g ++ v g) = GA u + GA v := by
  simp [bagLeaves, GA, area, List.map_append, List.sum_append, Finset.sum_add_distrib]

private theorem leafBags {k : ℕ} (A B : Finset (Word k)) (o : Fin k)
    (answer : ∀ x∈A, ∀ y∈B, x o ≠ y o) :
    ∃ bins : Dir k → List ℕ, bagLeaves bins ≤ 1 ∧ GA bins ≤ A.card*B.card ∧
      ∀ g, (bins g).sum = (edges A B g).card := by
  classical
  by_cases ex : ∃ g, (edges A B g).Nonempty
  · obtain ⟨h, z, hz⟩ := ex
    have only (g : Dir k) (x : Word k) (hx : x∈edges A B g) : g.1=o := by
      obtain ⟨ha, _, hb⟩ := Finset.mem_filter.mp hx
      by_contra ne
      exact (answer x ha _ hb) (by simp [flip, Ne.symm ne])
    have unique (g : Dir k) (hg : (edges A B g).Nonempty) : g=h := by
      obtain ⟨x, hx⟩ := hg
      have e₁ := only g x hx
      have e₂ := only h z hz
      obtain ⟨ha, xb, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, zb, hb⟩ := Finset.mem_filter.mp hz
      have same := answer x ha _ hb
      have hz' : (flip z h.1) o = !(z o) := by simp [flip,e₂]
      rw [hz'] at same
      apply Prod.ext (e₁.trans e₂.symm)
      rw [←xb, ←zb, e₁, e₂]
      cases p : x o <;> cases q : z o <;> simp [p,q] at same ⊢
    let bins : Dir k → List ℕ := fun g => if g=h then [(edges A B h).card] else []
    refine ⟨bins, ?_, ?_, ?_⟩
    · unfold bagLeaves
      calc
        _ = ∑ g : Dir k, if g=h then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro g _
          by_cases eq : g=h <;> simp [bins,eq]
        _ ≤ 1 := by simp
    · have l : (edges A B h).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
      have r : (edges A B h).card ≤ B.card := by
        apply Finset.card_le_card_of_injOn (fun x => flip x h.1)
        · exact fun _ hx => (Finset.mem_filter.mp hx).2.2
        · intro x _ y _ eq
          simpa only [flip_twice] using congrArg (fun v => flip v h.1) eq
      have ar : GA bins = (edges A B h).card^2 := by
        classical
        unfold GA
        calc
          _ = ∑ g : Dir k, if g=h then (edges A B h).card^2 else 0 := by
            apply Finset.sum_congr rfl
            intro g _
            by_cases eq : g=h <;> simp [bins,area,eq]
          _ = _ := by simp
      rw [ar,pow_two]
      exact Nat.mul_le_mul l r
    · intro g
      by_cases eq : g=h
      · simp [bins,eq]
      · have emp : edges A B g = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hg => eq (unique g hg))
        simp [bins,eq,emp]
  · refine ⟨fun _ => [], ?_, ?_, ?_⟩
    · simp [bagLeaves]
    · simp [GA,area]
    · intro g
      have emp : edges A B g = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hg => ex ⟨g,hg⟩)
      simp [emp]

private def walk (p : Prot X Y O) (x : X) (y : Y) : List Bool :=
  match p with
  | .leaf _ => []
  | .alice q a b => q x :: (if q x then walk b x y else walk a x y)
  | .bob q a b => q y :: (if q y then walk b x y else walk a x y)

/-- A transcript defines a rectangle, with a single output throughout. -/
private theorem splice (p : Prot X Y O) (x u : X) (y v : Y)
    (same : walk p x y = walk p u v) :
    walk p x v = walk p x y ∧ p.run x v = p.run x y := by
  induction p with
  | leaf o => exact ⟨rfl,rfl⟩
  | alice q a b ha hb =>
    cases h : q x <;> cases h' : q u <;> simp [walk,h,h'] at same
    · simpa [walk,Prot.run,h] using ha same
    · simpa [walk,Prot.run,h] using hb same
  | bob q a b ha hb =>
    cases h : q y <;> cases h' : q v <;> simp [walk,h,h'] at same
    · simpa [walk,Prot.run,h,h'] using ha same
    · simpa [walk,Prot.run,h,h'] using hb same

private def pathAt {k : ℕ} (p : Prot (Word k) (Word k) (Fin k)) (g : Dir k) (x : Word k) :=
  walk p x (flip x g.1)

private def separates {k : ℕ} (p : Prot (Word k) (Word k) (Fin k))
    (A B : Finset (Word k)) (bins : Dir k → List ℕ) := ∀ g, ∀ x ∈ edges A B g,
    ∀ y ∈ edges A B g, pathAt p g x ≠ pathAt p g y → 2 ≤ (bins g).length

private theorem reach_length (L : List ℕ) {a : ℕ} (h : L.sum=a) (ha : 0<a) : 1≤L.length := by
  cases L with
  | nil => simp at h; omega
  | cons _ _ => simp

private theorem merge_separation {T : Type} (E E₀ E₁ : Finset T) (q : T → Bool)
    (f₀ f₁ : T → List Bool) (a b : List ℕ)
    (h₀ : ∀ x ∈ E, q x=false → x∈E₀) (h₁ : ∀ x ∈ E, q x=true → x∈E₁)
    (sa : a.sum=E₀.card) (sb : b.sum=E₁.card)
    (ta : ∀ x∈E₀, ∀ y∈E₀, f₀ x ≠ f₀ y → 2≤a.length)
    (tb : ∀ x∈E₁, ∀ y∈E₁, f₁ x ≠ f₁ y → 2≤b.length)
    (x : T) (hx : x∈E) (y : T) (hy : y∈E)
    (diff : (q x :: (if q x then f₁ x else f₀ x)) ≠
            (q y :: (if q y then f₁ y else f₀ y))) : 2≤(a++b).length := by
  rw [List.length_append]
  cases ex : q x <;> cases ey : q y
  · have := ta x (h₀ x hx ex) y (h₀ y hy ey) (by simpa [ex,ey] using diff)
    omega
  · have := reach_length a sa (Finset.card_pos.mpr ⟨x,h₀ x hx ex⟩)
    have := reach_length b sb (Finset.card_pos.mpr ⟨y,h₁ y hy ey⟩)
    omega
  · have := reach_length a sa (Finset.card_pos.mpr ⟨y,h₀ y hy ey⟩)
    have := reach_length b sb (Finset.card_pos.mpr ⟨x,h₁ x hx ex⟩)
    omega
  · have := tb x (h₁ x hx ex) y (h₁ y hy ey) (by simpa [ex,ey] using diff)
    omega

private theorem separatedBags {k : ℕ} (P : Prot (Word k) (Word k) (Fin k))
    (A B : Finset (Word k)) (answer : ∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y)) :
    ∃ bins : Dir k → List ℕ, bagLeaves bins ≤ P.leaves ∧ GA bins ≤ A.card*B.card ∧
      (∀ g, (bins g).sum = (edges A B g).card) ∧ separates P A B bins := by
  classical
  induction P generalizing A B with
  | leaf o =>
    obtain ⟨bins, hl, ha, hs⟩ := leafBags A B o answer
    exact ⟨bins,hl,ha,hs,fun _ _ _ _ _ hn => (hn rfl).elim⟩

  | alice q t₀ t₁ ih₀ ih₁ =>
    let S := fun c : Bool => A.filter (fun z => q z = c)
    obtain ⟨u, ul, ua, us, ut⟩ := ih₀ (S false) (B) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hx).2] using answer x (Finset.mem_filter.mp hx).1 y hy)
    obtain ⟨v, vl, va, vs, vt⟩ := ih₁ (S true) (B) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hx).2] using answer x (Finset.mem_filter.mp hx).1 y hy)
    refine ⟨fun g => u g ++ v g, ?_, ?_, ?_, ?_⟩
    · rw [(mergeBags u v).1]
      exact Nat.add_le_add ul vl
    · rw [(mergeBags u v).2]
      calc
        _ ≤ (S false).card*B.card + (S true).card*B.card := Nat.add_le_add ua va
        _ = _ := by rw [← Nat.add_mul]; dsimp [S]; rw [splitCard]
    · intro g
      rw [List.sum_append, us, vs]
      exact (splitEdges A B g q).1
    · intro g x hx y hy hn
      exact merge_separation (edges A B g) _ _ q (pathAt t₀ g) (pathAt t₁ g) (u g) (v g)
        (fun z hz eq => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,eq⟩,(Finset.mem_filter.mp hz).2⟩)
        (fun z hz eq => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,eq⟩,(Finset.mem_filter.mp hz).2⟩)
        (us g) (vs g) (ut g) (vt g) x hx y hy hn

  | bob q t₀ t₁ ih₀ ih₁ =>
    let S := fun c : Bool => B.filter (fun z => q z = c)
    obtain ⟨u, ul, ua, us, ut⟩ := ih₀ (A) (S false) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hy).2] using answer x hx y (Finset.mem_filter.mp hy).1)
    obtain ⟨v, vl, va, vs, vt⟩ := ih₁ (A) (S true) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hy).2] using answer x hx y (Finset.mem_filter.mp hy).1)
    refine ⟨fun g => u g ++ v g, ?_, ?_, ?_, ?_⟩
    · rw [(mergeBags u v).1]
      exact Nat.add_le_add ul vl
    · rw [(mergeBags u v).2]
      calc
        _ ≤ A.card*(S false).card + A.card*(S true).card := Nat.add_le_add ua va
        _ = _ := by rw [← Nat.mul_add]; dsimp [S]; rw [splitCard]
    · intro g
      rw [List.sum_append, us, vs]
      exact (splitEdges A B g q).2
    · intro g x hx y hy hn
      exact merge_separation (edges A B g) _ _ (fun z => q (flip z g.1)) (pathAt t₀ g) (pathAt t₁ g) (u g) (v g)
        (fun z hz eq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2.2,eq⟩⟩)
        (fun z hz eq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2.2,eq⟩⟩)
        (us g) (vs g) (ut g) (vt g) x hx y hy hn


/-- A pair of forced leaf rectangles overlap if they share both a row and a column. -/
private def incompatible {k : ℕ} (A B : Finset (Word k)) (g h : Dir k) : Prop :=
  g.1 ≠ h.1 ∧ ∃ x u v, x∈edges A B g ∧ x∈edges A B h ∧
    u∈edges A B g ∧ v∈edges A B h ∧ flip u g.1=flip v h.1

private theorem edgeLabel (P : Prot (Word k) (Word k) (Fin k)) (A B : Finset (Word k))
    (answer : ∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y))
    (g : Dir k) (x : Word k) (hx : x∈edges A B g) : P.run x (flip x g.1)=g.1 := by
  obtain ⟨ha,_,hb⟩ := Finset.mem_filter.mp hx
  by_contra ne
  exact answer x ha _ hb (by simp [flip,ne])

/-- One physical family of edge counts satisfies both the area inequalities and
    the unsplit-class constraints, for every rectangle and every tree. -/
theorem conflict_bags (P : Prot (Word k) (Word k) (Fin k)) (A B : Finset (Word k))
    (answer : ∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y)) :
    ∃ bins : (Fin k × Bool) → List ℕ, (∑ g, (bins g).length) ≤ P.leaves ∧
      (∑ g, ((bins g).map fun e => e^2).sum) ≤ A.card*B.card ∧
      (∀ g, (bins g).sum = (edges A B g).card) ∧
      ∀ g h, incompatible A B g h → 2 ≤ (bins g).length ∨ 2 ≤ (bins h).length := by
  obtain ⟨bins,hl,ha,hs,ht⟩ := separatedBags P A B answer
  refine ⟨bins,hl,ha,hs,?_⟩
  intro g h ⟨ne,x,u,v,xg,xh,ug,vh,eq⟩
  by_contra! short
  have fg : pathAt P g x=pathAt P g u := by
    by_contra diff
    exact (Nat.not_le_of_lt short.1) (ht g x xg u ug diff)
  have fh : pathAt P h x=pathAt P h v := by
    by_contra diff
    exact (Nat.not_le_of_lt short.2) (ht h x xh v vh diff)
  have G := (splice P x u (flip x g.1) (flip u g.1) fg).2
  have H := (splice P x v (flip x h.1) (flip v h.1) fh).2
  rw [edgeLabel P A B answer g x xg,eq] at G
  rw [edgeLabel P A B answer h x xh] at H
  exact ne (G.symm.trans H)

end ParityTree


namespace ParityTree
private theorem areaSupport (s : List ℕ) (a : ℕ) :
    (2*a+1)*s.sum ≤ area s + (a*(a+1))*s.length := by
  induction s with
  | nil => simp [area]
  | cons v tail ih =>
    have line : (2*a+1)*v ≤ v^2 + a*(a+1) := by
      have calcZ : (2*(a:ℤ)+1)*v ≤ (v:ℤ)^2+(a:ℤ)*(a+1) := by
        rcases le_or_gt v a with h|h
        · have z := mul_nonneg (show (0:ℤ) ≤ (a:ℤ)-v by omega)
              (show (0:ℤ) ≤ (a:ℤ)+1-v by omega)
          nlinarith only [z]
        · have z := mul_nonneg (show (0:ℤ) ≤ (v:ℤ)-a by omega)
              (show (0:ℤ) ≤ (v:ℤ)-a-1 by omega)
          nlinarith only [z]
      exact_mod_cast calcZ
    change (2*a+1)*(v+tail.sum) ≤ v^2+area tail+(a*(a+1))*(tail.length+1)
    nlinarith only [line,ih]



end ParityTree

namespace ParityTree.LabelMinor
def joinThin (f : Prot X Y O → Prot X Y O → Prot X Y O) :
    Option (Prot X Y O) → Option (Prot X Y O) → Option (Prot X Y O)
 | some t, some u => some (f t u)
 | none, u => u
 | t, none => t

def thin (p : Prot X Y O) (A : U → X) (B : V → Y) (label : O → Option J) :
    Option (Prot U V J) :=
 match p with
 | .leaf o => (label o).map Prot.leaf
 | .alice q t u => joinThin (.alice (q ∘ A)) (thin t A B label) (thin u A B label)
 | .bob q t u => joinThin (.bob (q ∘ B)) (thin t A B label) (thin u A B label)

def count (p : Prot X Y O) (label : O → Option J) : Nat :=
 match p with
 | .leaf o => if (label o).isSome then 1 else 0
 | .alice _ t u | .bob _ t u => count t label + count u label

private def sizeO : Option (Prot X Y O) → Nat | none => 0 | some t => t.leaves
private theorem joinSize (f : Prot X Y O → Prot X Y O → Prot X Y O) (eq : ∀ t u,(f t u).leaves=t.leaves+u.leaves)
    (a b) : sizeO (joinThin f a b)=sizeO a+sizeO b := by
  cases a <;> cases b <;> simp [sizeO,joinThin,eq]

theorem thinSize (p : Prot X Y O) (A : U → X) (B : V → Y) (label : O → Option J) :
    sizeO (thin p A B label)=count p label := by
  induction p with
  | leaf o => cases h:label o <;> simp [thin,count,h,sizeO,Prot.leaves]
  | alice q t u it iu => simpa only [thin,count,←it,←iu] using
      (joinSize (.alice (q ∘ A)) (fun _ _ => rfl) (thin t A B label) (thin u A B label))
  | bob q t u it iu => simpa only [thin,count,←it,←iu] using
      (joinSize (.bob (q ∘ B)) (fun _ _ => rfl) (thin t A B label) (thin u A B label))

private theorem joinLeft (f : Prot U V J → Prot U V J → Prot U V J) (x : U) (y : V)
    (h : ∀ t u,(f t u).run x y=t.run x y) (t : Prot U V J) (w) :
    ∃ q,joinThin f (some t) w=some q ∧ q.run x y=t.run x y := by
  cases w with
  | none => exact ⟨_,rfl,rfl⟩
  | some u => exact ⟨_,rfl,h t u⟩
private theorem joinRight (f : Prot U V J → Prot U V J → Prot U V J) (x : U) (y : V)
    (h : ∀ t u,(f t u).run x y=u.run x y) (t : Prot U V J) (w) :
    ∃ q,joinThin f w (some t)=some q ∧ q.run x y=t.run x y := by
  cases w with
  | none => exact ⟨_,rfl,rfl⟩
  | some u => exact ⟨_,rfl,h u t⟩

theorem thinRun (p : Prot X Y O) (A : U → X) (B : V → Y) (label : O → Option J) (x : U) (y : V) (i : J)
    (hit : label (p.run (A x) (B y))=some i) : ∃ t,thin p A B label=some t ∧ t.run x y=i := by
  induction p with
  | leaf o =>
    change label o=some i at hit
    exact ⟨.leaf i,by simp [thin,hit],rfl⟩
  | alice q t u it iu =>
    cases eq:q (A x)
    · obtain ⟨w,hw,ev⟩:=it (by simpa [Prot.run,eq] using hit)
      obtain ⟨v,hv,run⟩:=joinLeft (.alice (q ∘ A)) x y (fun _ _ => by simp [Prot.run,eq]) w (thin u A B label)
      exact ⟨v,by simpa only [thin, hw] using hv,run.trans ev⟩
    · obtain ⟨w,hw,ev⟩:=iu (by simpa [Prot.run,eq] using hit)
      obtain ⟨v,hv,run⟩:=joinRight (.alice (q ∘ A)) x y (fun _ _ => by simp [Prot.run,eq]) w (thin t A B label)
      exact ⟨v,by simpa only [thin, hw] using hv,run.trans ev⟩
  | bob q t u it iu =>
    cases eq:q (B y)
    · obtain ⟨w,hw,ev⟩:=it (by simpa [Prot.run,eq] using hit)
      obtain ⟨v,hv,run⟩:=joinLeft (.bob (q ∘ B)) x y (fun _ _ => by simp [Prot.run,eq]) w (thin u A B label)
      exact ⟨v,by simpa only [thin, hw] using hv,run.trans ev⟩
    · obtain ⟨w,hw,ev⟩:=iu (by simpa [Prot.run,eq] using hit)
      obtain ⟨v,hv,run⟩:=joinRight (.bob (q ∘ B)) x y (fun _ _ => by simp [Prot.run,eq]) w (thin t A B label)
      exact ⟨v,by simpa only [thin, hw] using hv,run.trans ev⟩

private def zero (k : Nat) : Word k := fun _ => false
private theorem par0 (k : Nat) : par (zero k)=false := by simp [par,zero]

def hard (n lower : Nat) := ∀ p : Prot (Word n) (Word n) (Fin n), Solves p (KW par) → lower≤p.leaves

/-- Charge a parity minor only to leaves whose output survives its partial label map. -/
theorem price (p : Prot X Y O) (A : Word n → X) (B : Word n → Y) (label : O → Option (Fin n))
    (bound : hard n lower) (i₀ : Fin n)
    (lifted : ∀ x y,par x=true → par y=false →
        ∃ i,label (p.run (A x) (B y))=some i ∧ x i≠y i) :
    lower≤count p label := by
  obtain ⟨i,hi,_⟩:=lifted (flip (zero n) i₀) (zero n) (by simp [par_flip,par0]) (par0 n)
  obtain ⟨t,ht,_⟩:=thinRun p A B label _ _ _ hi
  have works : Solves t (KW par) := by
    intro x y top
    obtain ⟨j,hx,hy,_⟩:=top
    obtain ⟨o,chosen,diff⟩:=lifted x y hx hy
    obtain ⟨t',ht',correct⟩:=thinRun p A B label x y o chosen
    rw [ht] at ht'
    have e:=Option.some.inj ht'
    exact ⟨hx,hy,by simpa only [e,correct] using diff⟩
  have s:=thinSize p A B label
  rw [ht] at s
  exact (bound t works).trans_eq s

def leftL : Sum I J → Option I | .inl i => some i | .inr _ => none
def rightL : Sum I J → Option J | .inl _ => none | .inr j => some j
theorem twoPrices (p : Prot X Y (Sum I J)) : count p leftL+count p rightL=p.leaves := by
  induction p with
  | leaf o => cases o <;> rfl
  | alice _ _ _ a b | bob _ _ _ a b => simp only [count,Prot.leaves]; omega
end ParityTree.LabelMinor

namespace ParityTree.LabelMinor
private def convert (p : Prot (Word k) (Word k) (Fin k)) (E : (Fin m ⊕ Fin n) ≃ Fin k) : Tree m n :=
 match p with
 | .leaf o => .leaf (E.symm o)
 | .alice q a b => .alice (q ∘ wires E) (convert a E) (convert b E)
 | .bob q a b => .bob (q ∘ wires E) (convert a E) (convert b E)
private theorem convertRun (p : Prot (Word k) (Word k) (Fin k)) (E : (Fin m ⊕ Fin n) ≃ Fin k) (x y : Boards m n) :
    (convert p E).run x y = E.symm (p.run (wires E x) (wires E y)) := by
  induction p with
  | leaf => rfl
  | alice q t u ih jh => cases eq:q (wires E x) <;> simp [convert,Prot.run,eq,ih,jh]
  | bob q t u ih jh => cases eq:q (wires E y) <;> simp [convert,Prot.run,eq,ih,jh]
private theorem convertLeaves (p : Prot (Word k) (Word k) (Fin k)) (E : (Fin m ⊕ Fin n) ≃ Fin k) :
    (convert p E).leaves=p.leaves := by induction p <;> simp_all [convert,Prot.leaves]

end ParityTree.LabelMinor
namespace ParityTree
private def small5 := (shore 5 false).erase (fun _ => false)
private theorem priceOn (P : Prot (Word 5) (Word 5) (Fin 5))
    (ok : ∀ x∈small5,∀ y∈shore 5 true,x (P.run x y)≠y (P.run x y)) : 25≤P.leaves := by
  obtain ⟨bins,leaves,cost,sizes,_⟩:=conflict_bags P small5 (shore 5 true) ok
  let fee (g : Fin 5 × Bool) : Nat := if g.2 then 52 else 45
  have d : ∀ g : Fin 5 × Bool,(edges small5 (shore 5 true) g).card=(if g.2 then 8 else 7) := by decide +kernel
  have each (g : Fin 5 × Bool) : fee g≤area (bins g)+10*(bins g).length := by
    have a:=areaSupport (bins g) 2
    have b:=areaSupport (bins g) 3
    rw [sizes g,d g] at a b
    cases eq:g.2 <;> simp only [fee,eq,if_true,if_false,Bool.false_eq_true] at * <;> omega
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun g _ => each g)
  have ft : (∑ g,fee g)=485 := by decide +kernel
  have a : small5.card=15 := by decide +kernel
  have b : (shore 5 true).card=16 := by decide +kernel
  rw [ft,Finset.sum_add_distrib,←Finset.mul_sum] at sum
  rw [a,b] at cost
  unfold area at sum
  omega
private theorem fourCost (P : Prot (Word 4) (Word 4) (Fin 4))
    (ok : ∀ x∈shore 4 true,∀ y∈shore 4 false,x (P.run x y)≠y (P.run x y)) : 16≤P.leaves := by
  have h:=weightedEnergy P (fun _ => 1) (by simp) _ _ ok
  have a : sqMass (fun _ => 1) (shore 4 true)=8 := by decide +kernel
  have b : (∑ y∈shore 4 false,(wDegree (fun _ => 1) (shore 4 true) y)^2)=128 := by decide +kernel
  rw [a,b] at h;omega
end ParityTree
namespace ParityTree.LabelMinor
private theorem rowsPrice (D F : Finset (Word n)) (A B : Word n → X) (L : O → Option (Fin n))
    (P : Prot X X O) (dn : D.Nonempty) (fnn : F.Nonempty)
    (charge : ∀ t : Prot (Word n) (Word n) (Fin n), (∀ x∈D,∀ y∈F,x (t.run x y)≠y (t.run x y)) → K≤t.leaves)
    (ok : ∀ x∈D,∀ y∈F,∃ i,L (P.run (A x) (B y))=some i ∧ x i≠y i) : K≤count P L := by
  obtain ⟨x,ax⟩:=dn;obtain ⟨y,byy⟩:=fnn
  obtain ⟨i,hit,_⟩:=ok _ ax _ byy
  obtain ⟨t,ht,_⟩:=thinRun P A B L _ _ _ hit
  have valid : ∀ x∈D,∀ y∈F,x (t.run x y)≠y (t.run x y) := by
    intro u du v fv
    obtain ⟨j,h,ne⟩:=ok _ du _ fv
    obtain ⟨t',ht',rep⟩:=thinRun P A B L _ _ _ h
    rw [ht] at ht'
    have eq:=Option.some.inj ht'
    simpa only [eq,rep] using ne
  have sz:=thinSize P A B L
  rw [ht] at sz
  exact (charge _ valid).trans_eq sz

private theorem smallPrice (P : Tree 5 4)
    (ok : ∀ x y : Boards 5 4,x.1∈small5 → par x.1≠par x.2 → par y.1=par y.2 →
        bit x (P.run x y)≠bit y (P.run x y)) : 41≤P.leaves := by
  let A (x : Word 5) : Boards 5 4 := (x,fun i => decide (i=0))
  have rightOdd : par (fun i : Fin 4 => decide (i=0))=true := by decide
  have first : 25≤count P leftL := by
    apply rowsPrice small5 (shore 5 true) A A leftL P (by decide +kernel) (by decide +kernel) priceOn
    intro x ax y byy
    have px : par x=false := (Finset.mem_filter.mp (Finset.mem_erase.mp ax).2).2
    have py : par y=true := (Finset.mem_filter.mp byy).2
    have h:=ok (A x) (A y) ax (by simp [A,px,rightOdd]) (by simp [A,py,rightOdd])
    cases e:P.run (A x) (A y) with
    | inl i => exact ⟨i,rfl,by simpa only [e,bit,Sum.elim_inl,A] using h⟩
    | inr i => simp [e,bit,A] at h
  let v : Word 5 := fun i => decide (i=0 ∨ i=1)
  have mem : v∈small5 := by decide +kernel
  have pv : par v=false := by decide
  let B (x : Word 4) : Boards 5 4 := (v,x)
  have second : 16≤count P rightL := by
    apply rowsPrice (shore 4 true) (shore 4 false) B B rightL P (by decide +kernel) (by decide +kernel) fourCost
    intro x hx y hy
    have px := (Finset.mem_filter.mp hx).2
    have py := (Finset.mem_filter.mp hy).2
    have h:=ok (B x) (B y) mem (by simp [B,pv,px]) (by simp [B,pv,py])
    cases e:P.run (B x) (B y) with
    | inl i => simp [e,bit,B] at h
    | inr i => exact ⟨i,rfl,by simpa only [e,bit,Sum.elim_inr,B] using h⟩
  have e:=twoPrices P;omega
private def big5 := Finset.univ \ small5
private def orbitW (x : Word 5) : Nat :=
  match (Finset.univ.filter (fun i => x i=true)).card with
  | 0 => 3241 | 1 => 2401 | 3 => 1729 | 5 => 1681 | _ => 1
theorem largePrice (E : (Fin 5 ⊕ Fin 4) ≃ Fin 9) (P : Prot (Word 9) (Word 9) (Fin 9))
    (ok : ∀ x,par x=true → loc E x∈big5 → ∀ y,par y=false → x (P.run x y)≠y (P.run x y)) :
    47≤P.leaves := by
  have h:=coordinatePrice (n:=3) E big5 orbitW (by decide +kernel) P ok
  have num : (∑ v : Word 5,(4*(if v∈big5 then orbitW v else 0)+
        ∑ i : Fin 5, if flip v i∈big5 then orbitW (flip v i) else 0)^2)=3339287077 := by decide +kernel
  have den : (∑ v∈big5,(orbitW v)^2)=72048257 := by decide +kernel
  change (∑ v : Word 5,(4*(if v∈big5 then orbitW v else 0)+
        ∑ i : Fin 5, if flip v i∈big5 then orbitW (flip v i) else 0)^2) ≤ _ at h
  rw [num,den] at h;omega
end ParityTree.LabelMinor
namespace ParityTree.LabelMinor
/-- Flipping the all-zero local answer in five-bit parity still costs 88 leaves
on the nine-bit physical board, for every ordering of the chosen coordinates. -/
theorem oneChangedFive (E : (Fin 5 ⊕ Fin 4) ≃ Fin 9)
    (p t : Prot (Word 9) (Word 9) (Fin 9))
    (ok : Solves (.alice (fun x => decide (loc E x∈big5)) p t) (KW par)) :
    88≤(Prot.alice (fun x => decide (loc E x∈big5)) p t).leaves := by
  let q (x : Word 9) := decide (loc E x∈big5)
  have physical (x y : Word 9) (ox : par x=true) (ey : par y=false) :
      x ((Prot.alice q p t).run x y) ≠ y ((Prot.alice q p t).run x y) := by
    apply (ok x y ?_).2.2
    by_contra! no
    have eq:x=y := by funext i;by_contra diff;exact no i ⟨ox,ey,diff⟩
    simp_all
  have big:=largePrice E t (by
    intro x ox h y ey
    have act:q x=true := by simp [q,h]
    simpa only [Prot.run,act,if_true] using physical x y ox ey)
  have little:=smallPrice (convert p E) (by
    intro x y mem hx hy
    have ox: par (wires E x)=true := by simp [packPar,hx]
    have ey: par (wires E y)=false := by simp [packPar,hy]
    have left : loc E (wires E x)=x.1 := by funext i;simp [loc,wires,bit]
    have act : q (wires E x)=false := by simp [q,left,big5,mem]
    have res:=physical _ _ ox ey
    change bit x (E.symm ((Prot.alice q p t).run _ _)) ≠ bit y (E.symm ((Prot.alice q p t).run _ _)) at res
    simpa only [Prot.run,act,Bool.false_eq_true,if_false,convertRun] using res)
  rw [convertLeaves] at little
  change 88≤p.leaves+t.leaves
  omega
end ParityTree.LabelMinor
