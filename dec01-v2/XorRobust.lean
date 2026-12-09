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
private def shore (k : ℕ) (s : Bool) := (Finset.univ : Finset (Word k)).filter (fun x => par x = s)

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
private def phase (b : Bool) (i : Fin n) (x : Word n) : Word n :=
    if b then x else flip x i
private theorem phasePar (b : Bool) (i : Fin n) (x : Word n) :
    par (phase b i x) = if b then par x else !(par x) := by cases b <;> simp [phase,par_flip]
private theorem phaseNe (b : Bool) (i : Fin n) (x y : Word n) (j : Fin n) :
    phase b i x j≠phase b i y j → x j≠y j := by
  intro no eq
  apply no
  cases b with
  | true => exact eq
  | false =>
    by_cases h:j=i
    · subst j; simp [phase,flip,eq]
    · simpa only [phase,Bool.false_eq_true,if_false,flip,if_neg h] using eq
private def pin (b : Bool) (i : Fin n) : Word n := if b then flip (zero n) i else zero n
private theorem pinPar (b : Bool) (i : Fin n) : par (pin b i)=b := by cases b <;> simp [pin,par_flip,par0]
abbrev Boards (m n : Nat) := Word m × Word n
abbrev Tree (m n : Nat) := Prot (Boards m n) (Boards m n) (Sum (Fin m) (Fin n))
def bit (x : Boards m n) : Sum (Fin m) (Fin n) → Bool := Sum.elim x.1 x.2
def branchOK (b : Bool) (p : Tree m n) :=
  ∀ x y : Boards m n, par x.1=b → par x.2=(!b) → par y.1=par y.2 →
    bit x (p.run x y) ≠ bit y (p.run x y)

/-- A subtree reached after transmitting one block parity pays for a full
parity protocol on each block, even with unrestricted subsequent questions. -/
theorem xorBranch (p : Tree m n) (b : Bool) (i : Fin m) (j : Fin n)
    (hm : hard m K) (hn : hard n L) (ok : branchOK b p) : K+L ≤ p.leaves := by
  let A (x : Word m) : Boards m n := (phase b i x,pin (!b) j)
  have mprice : K≤count p leftL := by
    apply price p A A leftL hm i
    intro x y xo ye
    have a:=ok (A x) (A y) (by cases b <;> simp [A,phasePar,xo]) (pinPar _ _)
      (by cases b <;> simp [A,phasePar,pinPar,ye])
    cases e:p.run (A x) (A y) with
    | inl u => exact ⟨u,rfl,phaseNe b i x y u (by simpa only [e,bit,Sum.elim_inl,A] using a)⟩
    | inr v => simp [e,bit,A] at a
  let B (x : Word n) : Boards m n := (pin b i,phase (!b) j x)
  have nprice : L≤count p rightL := by
    apply price p B B rightL hn j
    intro x y xo ye
    have a:=ok (B x) (B y) (pinPar _ _) (by cases b <;> simp [B,phasePar,xo])
      (by cases b <;> simp [B,phasePar,pinPar,ye])
    cases e:p.run (B x) (B y) with
    | inl v => simp [e,bit,B] at a
    | inr u => exact ⟨u,rfl,phaseNe (!b) j x y u (by simpa only [e,bit,Sum.elim_inr,B] using a)⟩
  exact (Nat.add_le_add mprice nprice).trans_eq (twoPrices p)

/-- An XOR opening on a nonempty two-block input forces two disjoint
copies of both parity minima in the physical binary protocol. -/
theorem xorOpening (p q : Tree m n) (i : Fin m) (j : Fin n) (hm : hard m K) (hn : hard n L)
    (ok : ∀ x y : Boards m n,par x.1≠par x.2 → par y.1=par y.2 →
       bit x ((Prot.alice (fun z : Boards m n => par z.1) p q).run x y)≠
       bit y ((Prot.alice (fun z : Boards m n => par z.1) p q).run x y)) :
    2*(K+L) ≤ (Prot.alice (fun z : Boards m n => par z.1) p q).leaves := by
  have a:=xorBranch p false i j hm hn (by
    intro x y l r e
    have z:=ok x y (by simp_all) e
    simpa [Prot.run,l] using z)
  have b:=xorBranch q true i j hm hn (by
    intro x y l r e
    have z:=ok x y (by simp_all) e
    simpa [Prot.run,l] using z)
  change 2*(K+L)≤p.leaves+q.leaves
  omega
end ParityTree.LabelMinor
namespace ParityTree.LabelMinor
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

/-- E enumerates both blocks of the arbitrary coordinate partition. -/
theorem physicalXorOpening (E : (Fin m ⊕ Fin n) ≃ Fin k)
    (p q : Prot (Word k) (Word k) (Fin k)) (i : Fin m) (j : Fin n)
    (hm : hard m K) (hn : hard n L)
    (ok : Solves (.alice (firstQuery E) p q) (KW par)) :
    2*(K+L)≤(Prot.alice (firstQuery E) p q).leaves := by
  have query (x : Boards m n) : firstQuery E (wires E x)=par x.1 := by
    unfold firstQuery
    apply congrArg par
    funext a
    simp [wires,bit]
  have z:=xorOpening (convert p E) (convert q E) i j hm hn (by
    intro x y hx hy
    have ax : par (wires E x)=true := by simp [packPar,hx]
    have byy : par (wires E y)=false := by simp [packPar,hy]
    have ex : ∃ t, KW par (wires E x) (wires E y) t := by
      by_contra! no
      have eq : wires E x=wires E y := by
        funext t; by_contra differ; exact no t ⟨ax,byy,differ⟩
      simp_all
    have res:=(ok _ _ ex).2.2
    change bit x (E.symm ((Prot.alice _ p q).run _ _)) ≠ bit y (E.symm ((Prot.alice _ p q).run _ _)) at res
    cases e:par x.1 <;> simpa [Prot.run,query,e,convertRun] using res)
  simpa only [Prot.leaves,convertLeaves] using z
end ParityTree.LabelMinor
namespace ParityTree.LabelMinor
def edits (q : Boards m n → Bool) := Finset.univ.filter (fun x => par x.1≠par x.2 ∧ q x≠par x.1)
private theorem missingValue (T : Finset X) (D : Finset Y) (f : X → Y) [DecidableEq Y]
    (gap : T.card<D.card) : ∃ y∈D,y∉T.image f := by
  by_contra! no
  have sub : D ⊆ T.image f := fun y hy => no y hy
  exact (Nat.not_le_of_gt gap) ((Finset.card_le_card sub).trans Finset.card_image_le)
theorem cleanBranch (p : Tree m n) (q : Boards m n → Bool) (b : Bool) (i : Fin m) (j : Fin n)
    (hm : hard m K) (hn : hard n L) (v : Word m) (w : Word n)
    (pv : par v=b) (pw : par w=(!b))
    (onM : ∀ x:Word m,par x=b → q (x,w)=b)
    (onN : ∀ x:Word n,par x=(!b) → q (v,x)=b)
    (ok : ∀ x y : Boards m n,q x=b → par x.1≠par x.2 → par y.1=par y.2 →
        bit x (p.run x y)≠bit y (p.run x y)) : K+L ≤ p.leaves := by
  let A (x : Word m) : Boards m n := (phase b i x,w)
  have mprice : K≤count p leftL := by
    apply price p A A leftL hm i
    intro x y xo ye
    have ph : par (phase b i x)=b := by cases b <;> simp [phasePar,xo]
    have a:=ok (A x) (A y) (onM _ ph) (by change par (phase b i x)≠par w;rw [ph,pw];cases b <;> decide)
      (by change par (phase b i y)=par w;rw [pw];cases b <;> simp [phasePar,ye])
    cases e:p.run (A x) (A y) with
    | inl u => exact ⟨u,rfl,phaseNe b i x y u (by simpa only [e,bit,Sum.elim_inl,A] using a)⟩
    | inr v => simp [e,bit,A] at a
  let B (x : Word n) : Boards m n := (v,phase (!b) j x)
  have nprice : L≤count p rightL := by
    apply price p B B rightL hn j
    intro x y xo ye
    have ph : par (phase (!b) j x)=(!b) := by cases b <;> simp [phasePar,xo]
    have a:=ok (B x) (B y) (onN _ ph) (by change par v≠par (phase (!b) j x);rw [pv,ph];cases b <;> decide)
      (by change par v=par (phase (!b) j y);rw [pv];cases b <;> simp [phasePar,ye])
    cases e:p.run (B x) (B y) with
    | inl v => simp [e,bit,B] at a
    | inr u => exact ⟨u,rfl,phaseNe (!b) j x y u (by simpa only [e,bit,Sum.elim_inr,B] using a)⟩
  exact (Nat.add_le_add mprice nprice).trans_eq (twoPrices p)

/-- Errors on the odd shore cannot destroy either disjoint parity minor unless they
exhaust a complete parity class of fixed assignments in the opposite block. -/
theorem nearbyOpening (q : Boards (m+1) (n+1) → Bool) (p t : Tree (m+1) (n+1))
    (hm : hard (m+1) K) (hn : hard (n+1) L)
    (cm : (edits q).card<2^m) (cn : (edits q).card<2^n)
    (ok : ∀ x y : Boards (m+1) (n+1),par x.1≠par x.2 → par y.1=par y.2 →
       bit x ((Prot.alice q p t).run x y)≠bit y ((Prot.alice q p t).run x y)) :
    2*(K+L)≤(Prot.alice q p t).leaves := by
  classical
  have branch (b : Bool) (P : Tree (m+1) (n+1)) (good : ∀ x y : Boards (m+1) (n+1),
      q x=b → par x.1≠par x.2 → par y.1=par y.2 → bit x (P.run x y)≠bit y (P.run x y)) :
      K+L≤P.leaves := by
    obtain ⟨v,vs,notv⟩:=missingValue (edits q) (shore (m+1) b) Prod.fst (by simpa only [shoreCard] using cm)
    obtain ⟨w,ws,notw⟩:=missingValue (edits q) (shore (n+1) (!b)) Prod.snd (by simpa only [shoreCard] using cn)
    have pv : par v=b := (Finset.mem_filter.mp vs).2
    have pw : par w=(!b) := (Finset.mem_filter.mp ws).2
    apply cleanBranch P q b 0 0 hm hn v w pv pw _ _ good
    · intro x hx;by_contra bad
      apply notw
      exact Finset.mem_image.mpr ⟨(x,w),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change par x≠par w;rw [hx,pw];cases b <;> decide,
        by change q (x,w)≠par x;simpa only [hx] using bad⟩,rfl⟩
    · intro y hy;by_contra bad
      apply notv
      exact Finset.mem_image.mpr ⟨(v,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change par v≠par y;rw [pv,hy];cases b <;> decide,
        by change q (v,y)≠par v;simpa only [pv] using bad⟩,rfl⟩
  have pl:=branch false p (fun x y h hx hy => by simpa [Prot.run,h] using ok x y hx hy)
  have pr:=branch true t (fun x y h hx hy => by simpa [Prot.run,h] using ok x y hx hy)
  change 2*(K+L)≤p.leaves+t.leaves
  omega
end ParityTree.LabelMinor
