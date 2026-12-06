import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26063_aux

structure Network (I V : Type) where
  size : I → Nat
  var : (i : I) → Fin (size i) → V
  neg : (i : I) → Fin (size i) → Bool

abbrev Port {I V} (B : Network I V) := (i : I) × Fin (B.size i)

def NAE {P : Type} (b : P → Bool) := ∃ p q, b p ≠ b q

def works {I V} (B : Network I V) (A : V → Bool) (i : I) :=
  NAE (fun p => xor (A (B.var i p)) (B.neg i p))

def Bad {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ¬ ∃ A, ∀ i, sat A i

def Minimal {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ∀ i, ∃ A, ∀ j, j≠i → sat A j

abbrev Layer (k : Nat) := Fin (k+1)
abbrev X {I V} (B : Network I V) (k : Nat) := V ⊕ (Port B × Layer k)
abbrev E {I V} (B : Network I V) (k : Nat) := I ⊕ (Port B × Layer k)

def orig {I V} (B : Network I V) {k} : X B k → V
  | .inl v => v
  | .inr (p,_) => B.var p.1 p.2

def before {I V} (B : Network I V) {k : Nat} (p : Port B) (j : Layer k) : X B k :=
  if h : j.val=0 then .inl (B.var p.1 p.2) else .inr (p,⟨j.val-1,by omega⟩)

def stretched {I V} (B : Network I V) (k : Nat) (A : X B k → Bool) : E B k → Prop
  | .inl i => NAE (fun p => xor (A (.inr (⟨i,p⟩,Fin.last k))) (B.neg i p))
  | .inr (p,j) => A (.inr (p,j))=A (before B p j)

theorem orig_before {I V} (B : Network I V) {k} (p : Port B) (j : Layer k) :
    orig B (before B p j) = B.var p.1 p.2 := by
  unfold before
  split <;> rfl

theorem propagate {I V} (B : Network I V) {k} (A : X B k → Bool)
    (h : ∀ p j, A (.inr (p,j))=A (before B p j)) (p : Port B) (j : Layer k) :
    A (.inr (p,j))=A (.inl (B.var p.1 p.2)) := by
  have aux (t : Nat) (ht : t<k+1) : A (.inr (p,⟨t,ht⟩))=A (.inl (B.var p.1 p.2)) := by
    induction t with
    | zero => simpa [before] using h p ⟨0,ht⟩
    | succ t ih =>
      rw [h p ⟨t+1,ht⟩]
      simpa [before] using ih (by omega)
  exact aux j.val j.isLt

theorem stretchBad {I V} (B : Network I V) (k : Nat) (bad : Bad (works B)) :
    Bad (stretched B k) := by
  rintro ⟨A,ha⟩
  apply bad
  refine ⟨fun v => A (.inl v),fun i => ?_⟩
  obtain ⟨p,q,h⟩ := ha (.inl i)
  have prop := propagate B A (fun p j => ha (.inr (p,j)))
  exact ⟨p,q,by simpa only [prop] using h⟩

def past {I V} [DecidableEq I] (B : Network I V) {k} (p : Port B) (cut : Layer k) : X B k → Bool
  | .inl _ => false
  | .inr (q,j) => decide (q=p ∧ cut.val≤j.val)

theorem past_tie {I V} [DecidableEq I] (B : Network I V) {k} (p q : Port B)
    (s j : Layer k) (hne : (q,j)≠(p,s)) :
    past B p s (.inr (q,j))=past B p s (before B q j) := by
  classical
  by_cases hq : q=p
  · subst q
    have hj : j.val≠s.val := fun e => hne (by rw [Fin.ext e])
    by_cases hz : j.val=0
    · simp [before,hz,past,show ¬s.val≤j.val by omega]
    · simp only [before,hz,dif_neg,not_false_eq_true,past,eq_self, true_and]
      congr 1
      omega
  · by_cases hz : j.val=0 <;> simp [past,before,hq,hz]

theorem stretchMin {I V} [DecidableEq I] (B : Network I V) (k : Nat)
    (two : ∀ i (p : Fin (B.size i)), ∃ q : Fin (B.size i), q≠p)
    (bad : Bad (works B)) (mini : Minimal (works B)) : Minimal (stretched B k) := by
  classical
  intro deleted
  cases deleted with
  | inl i =>
    obtain ⟨a,h⟩ := mini i
    refine ⟨fun w => a (orig B w),?_⟩
    intro j ne
    cases j with
    | inl j => exact h j (fun e => ne (congrArg Sum.inl e))
    | inr pj => exact congrArg a (orig_before B pj.1 pj.2).symm
  | inr ps =>
    obtain ⟨⟨i,p⟩,s⟩ := ps
    obtain ⟨a,h⟩ := mini i
    have fail : ¬ works B a i := fun ok => bad ⟨a,fun j => by
      by_cases e : j=i
      · simpa [e] using ok
      · exact h j e⟩
    let A (w : X B k) := xor (a (orig B w)) (past B ⟨i,p⟩ s w)
    refine ⟨A,?_⟩
    intro c non
    cases c with
    | inr qj =>
      obtain ⟨q,j⟩ := qj
      change xor (a (orig B (.inr (q,j)))) _ = xor (a (orig B (before B q j))) _
      rw [orig_before,←past_tie B ⟨i,p⟩ q s j (fun e => non (congrArg Sum.inr e))]
      rfl
    | inl j =>
      by_cases e : j=i
      · subst j
        obtain ⟨q,hqp⟩ := two i p
        have eq : xor (a (B.var i p)) (B.neg i p)=xor (a (B.var i q)) (B.neg i q) :=
          Classical.not_not.mp (fun ne => fail ⟨p,q,ne⟩)
        have pne : (⟨i,q⟩ : Port B)≠⟨i,p⟩ := by simpa using hqp
        have hs : s.val≤(Fin.last k).val := by exact Nat.le_of_lt_succ s.isLt
        refine ⟨p,q,?_⟩
        simp only [A,orig,past,pne,hs,eq_self,true_and,and_true,decide_true,
          false_and,decide_false] 
        cases x : a (B.var i p) <;> cases y : a (B.var i q) <;>
          cases i1 : B.neg i p <;> cases i2 : B.neg i q <;> simp_all [xor]
      · obtain ⟨p',q',hq⟩ := h j e
        have ene (t : Fin (B.size j)) : (⟨j,t⟩ : Port B)≠⟨i,p⟩ :=
          fun eq => e (congrArg Sigma.fst eq)
        exact ⟨p',q',by simpa [A,orig,past,ene] using hq⟩

end PEqualNP.Outside.L_lib_26063_aux
