import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_805_aux.TraceProof
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
variable {n : ℕ}
abbrev S (n : ℕ) := Finset (Fin n)
abbrev F (n : ℕ) := DMFormula n
def Trace : F n → S n → S n → Prop
  | .lit i true,p,q => p={i} ∧ q=∅
  | .lit i false,p,q => p=∅ ∧ q={i}
  | .and l r,p,q => ∃ a b c d, Trace l a b ∧ Trace r c d ∧ p=a∪c ∧ q=b∪d
  | .or l r,p,q => Trace l p q ∨ Trace r p q

def ev : F n → S n → S n → Bool
  | .lit i true,A,_ => decide (i∈A)
  | .lit i false,_,B => decide (i∈B)
  | .and l r,A,B => ev l A B && ev r A B
  | .or l r,A,B => ev l A B || ev r A B

theorem trace_iff (f : F n) (A B : S n) :
    ev f A B=true ↔ ∃ p q, Trace f p q ∧ p⊆A ∧ q⊆B := by
  induction f with
  | lit i sign => cases sign <;> simp [ev,Trace]
  | and l r il ir =>
    rw [ev,Bool.and_eq_true,il,ir]
    constructor
    · rintro ⟨⟨a,b,hl,ha,hb⟩,c,d,hr,hc,hd⟩
      exact ⟨a∪c,b∪d,⟨a,b,c,d,hl,hr,rfl,rfl⟩,Finset.union_subset ha hc,Finset.union_subset hb hd⟩
    · rintro ⟨p,q,⟨a,b,c,d,l,r,rfl,rfl⟩,h1,h2⟩
      exact ⟨⟨a,b,l,Finset.subset_union_left.trans h1,Finset.subset_union_left.trans h2⟩,
             ⟨c,d,r,Finset.subset_union_right.trans h1,Finset.subset_union_right.trans h2⟩⟩
  | or l r il ir =>
    rw [ev,Bool.or_eq_true,il,ir]
    constructor
    · rintro (⟨p,q,h,a,b⟩|⟨p,q,h,a,b⟩)
      · exact ⟨p,q,Or.inl h,a,b⟩
      · exact ⟨p,q,Or.inr h,a,b⟩
    · rintro ⟨p,q,(h|h),a,b⟩
      · exact Or.inl ⟨p,q,h,a,b⟩
      · exact Or.inr ⟨p,q,h,a,b⟩

def point (A : S n) (i : Fin n) := decide (i∈A)
theorem ordinary (f : F n) (A : S n) :
    f.eval (point A) = ev f A (Finset.univ \ A) := by
  induction f with
  | lit i sign => cases sign <;> simp [ev,DMFormula.eval,point]
  | and l r il ir => simp [DMFormula.eval,ev,il,ir]
  | or l r il ir => simp [DMFormula.eval,ev,il,ir]

def negs : F n → ℕ
  | .lit _ true => 0
  | .lit _ false => 1
  | .and l r | .or l r => negs l + negs r

theorem negCap (f : F n) {a b : S n} (h : Trace f a b) : b.card≤negs f := by
  induction f generalizing a b with
  | lit i sign => cases sign <;> obtain ⟨rfl,rfl⟩:=h <;> simp [negs]
  | and l r il ir =>
    obtain ⟨a,b,c,d,hl,hr,rfl,rfl⟩:=h
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (il hl) (ir hr))
  | or l r il ir =>
    rcases h with h|h
    · exact (il h).trans (Nat.le_add_right _ _)
    · exact (ir h).trans (Nat.le_add_left _ _)

abbrev O (n : ℕ) := Option (Formula n)
def mkAnd : O n → O n → O n
  | none,b => b
  | a,none => a
  | some a,some b => some (.node .and a b)
def mkOr : O n → O n → O n
  | some a,some b => some (.node .or a b)
  | _,_ => none
def erase : F n → O n
  | .lit i true => some (.leaf i)
  | .lit _ false => none
  | .and l r => mkAnd (erase l) (erase r)
  | .or l r => mkOr (erase l) (erase r)
def run : O n → (Fin n → Bool) → Bool
  | none,_ => true
  | some f,x => f.eval x
def size : O n → ℕ
  | none => 0
  | some f => f.leaves.length
theorem eraseEval (f : F n) (A : S n) : run (erase f) (point A) = ev f A Finset.univ := by
  induction f with
  | lit i sign => cases sign <;> simp [erase,run,ev,point,Formula.eval]
  | and l r il ir =>
    rw [ev,←il,←ir,erase]
    cases erase l <;> cases erase r <;> simp [mkAnd,run,Formula.eval]
  | or l r il ir =>
    rw [ev,←il,←ir,erase]
    cases erase l <;> cases erase r <;> simp [mkOr,run,Formula.eval]

theorem eraseSize (f : F n) : size (erase f) ≤ f.leaves := by
  induction f with
  | lit i sign => cases sign <;> simp [erase,size,Formula.leaves,DMFormula.leaves]
  | and l r il ir =>
    cases hl : erase l <;> cases hr : erase r <;>
      simp [hl,hr,erase,mkAnd,size,Formula.leaves,DMFormula.leaves] at * <;> omega
  | or l r il ir =>
    cases hl : erase l <;> cases hr : erase r <;>
      simp [hl,hr,erase,mkOr,size,Formula.leaves,DMFormula.leaves] at * <;> omega

end PEqualNP.Outside.L_clb_805_aux.TraceProof
