import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_805_aux.TraceBand
abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3
def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ))%3=0
def Good (A : S) : Prop := ∃ s : Pick, legal s ∧ word s ⊆ A
def input (A : S) (v : V) := decide (v∈A)

theorem encoding (A : S) : Good A ↔
    ∃ s : Fin 4 → Fin 3, (∑ b,(s b : ℕ))%3=0 ∧ ∀ b,input A (finProdFinEquiv (b,s b))=true := by
  simp [Good,legal,word,input,Finset.image_subset_iff]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem weights : ∀ s : Pick, (word s).card=4 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem separated : ∀ s t : Pick, (∑ b,(s b:ℕ))%3=0 → (∑ b,(t b:ℕ))%3=0 →
    3 ≤ ((word s) ∩ (word t)).card → word s = word t := by decide

theorem four {A : S} (ha : A.card=4) (g : Good A) :
    ∃ s, legal s ∧ word s=A := by
  obtain ⟨s,hs,h⟩:=g
  exact ⟨s,hs,Finset.eq_of_subset_of_card_le h (by rw [ha,weights])⟩

theorem near {A B : S} (ha : A.card=4) (hb : B.card=4) (hc : 3 ≤ (A∩B).card)
    (ga : Good A) (gb : Good B) : A=B := by
  obtain ⟨s,ls,rfl⟩:=four ha ga
  obtain ⟨t,lt,rfl⟩:=four hb gb
  exact separated s t ls lt hc

theorem enlarge {A U : S} (sub : A ⊆ U) {k : ℕ} (lo : A.card ≤ k) (hi : k ≤ U.card) :
    ∃ B, A ⊆ B ∧ B ⊆ U ∧ B.card=k := by
  have eq := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨E,he,ce⟩:=Finset.exists_subset_card_eq (show k-A.card ≤ (U \ A).card by omega)
  have dis : Disjoint A E := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp (he hb)).2 ha)
  exact ⟨A∪E,Finset.subset_union_left,Finset.union_subset sub (he.trans Finset.sdiff_subset),
    by rw [Finset.card_union_of_disjoint dis,ce];omega⟩

theorem smallEscape {A U : S} (sub : A⊆U) (ha : A.card≤3) (hu : 5≤U.card) :
    ∃ B, A⊆B ∧ B⊆U ∧ B.card=4 ∧ ¬Good B := by
  obtain ⟨T,at',tu,ct⟩:=enlarge sub ha (by omega : 3≤U.card)
  obtain ⟨X,tx,xu,cx⟩:=enlarge tu (by omega : T.card≤4) (by omega : 4≤U.card)
  obtain ⟨j,ju,jx⟩:=Finset.exists_mem_notMem_of_card_lt_card (show X.card<U.card by omega)
  have jt : j∉T:=fun h=> jx (tx h)
  let Y:=insert j T
  have cy : Y.card=4 := by simp [Y,jt,ct]
  by_cases gx : Good X
  · refine ⟨Y,at'.trans (Finset.subset_insert j T),Finset.insert_subset ju tu,cy,?_⟩
    intro gy
    have mid : T⊆X∩Y:=Finset.subset_inter tx (Finset.subset_insert j T)
    have eq:=near cx cy (by have h:=Finset.card_le_card mid;omega) gx gy
    apply jx
    rw [eq]
    exact Finset.mem_insert_self j T
  · exact ⟨X,at'.trans tx,xu,cx,gx⟩

theorem forcePositive {A N X : S} (an : Disjoint A N) (hn : N.card≤7)
    (sub : A⊆X) (hx : X.card≤6)
    (sound : ∀ B : S, A⊆B → Disjoint B N → 4≤B.card → B.card≤6 → Good B) :
    Good X := by
  have small : 4≤A.card := by
    by_contra! h
    let U : S := Finset.univ \ N
    have au : A⊆U := fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp an hi⟩
    have hu : 5≤U.card := by
      have hcard:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      have hf : (Finset.univ : S).card=12 := by decide
      change 5≤(Finset.univ \ N).card
      omega
    obtain ⟨B,ab,bu,cb,ng⟩:=smallEscape au (by omega) hu
    have bn : Disjoint B N:=Finset.disjoint_left.mpr (fun _ hi => (Finset.mem_sdiff.mp (bu hi)).2)
    exact ng (sound B ab bn (by omega) (by omega))
  obtain ⟨s,hs,sa⟩:=sound A (Finset.Subset.refl _) an small ((Finset.card_le_card sub).trans hx)
  exact ⟨s,hs,sa.trans sub⟩

end PEqualNP.Outside.L_clb_805_aux.TraceBand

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
namespace PEqualNP.Outside.L_clb_805_aux.TraceProof
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
open TraceBand

private theorem sumPoint (A : TraceBand.S) :
    (∑ i, ((point A i).toNat))=A.card := by
  have h (i : TraceBand.V) : (point A i).toNat = if i∈A then 1 else 0 := by
    by_cases h : i∈A <;> simp [point,h]
  simp [h,Finset.sum_boole]

def Fits (f : F 12) := ∀ x : Fin (4*3) → Bool, (∑ i,(x i).toNat)∈Finset.Icc 4 6 →
  (f.eval x=true ↔ ∃ s : Fin 4 → Fin 3, (∑ b,(s b:ℕ))%3=0 ∧ ∀ b,x (finProdFinEquiv (b,s b))=true)
def FitsPos (f : Formula 12) := ∀ x : Fin (4*3) → Bool, (∑ i,(x i).toNat)∈Finset.Icc 4 6 →
  (f.eval x=true ↔ ∃ s : Fin 4 → Fin 3, (∑ b,(s b:ℕ))%3=0 ∧ ∀ b,x (finProdFinEquiv (b,s b))=true)

private theorem bandEval {f : F 12} (hf : Fits f) (A : TraceBand.S) (ha : 4≤A.card) (hb : A.card≤6) :
    ev f A (Finset.univ \ A)=true ↔ Good A := by
  rw [←ordinary]
  have h:=hf (point A) (by rw [sumPoint];exact Finset.mem_Icc.mpr ⟨ha,hb⟩)
  exact h.trans (encoding A).symm

private theorem lifted {f : F 12} (hf : Fits f)
    (reg : ∀ p q, Trace f p q → Disjoint p q ∧ q.card≤7) (A : TraceBand.S)
    (lo : 4≤A.card) (hi : A.card≤6) : run (erase f) (point A)=true ↔ Good A := by
  rw [eraseEval,trace_iff]
  constructor
  · rintro ⟨p,q,h,pA,_⟩
    obtain ⟨dis,qc⟩:=reg p q h
    apply forcePositive dis qc pA hi
    intro B pB bn lb ub
    apply (bandEval hf B lb ub).mp
    exact (trace_iff _ _ _).mpr ⟨p,q,h,pB,fun i hq=>Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun hi=>Finset.disjoint_left.mp bn hi hq⟩⟩
  · intro g
    obtain ⟨p,q,h,pA,_⟩:=(trace_iff _ _ _).mp ((bandEval hf A lo hi).mpr g)
    exact ⟨p,q,h,pA,Finset.subset_univ _⟩

private def failset : TraceBand.S := {0,1,2,3}
private theorem badCard : failset.card=4 := by decide
private theorem badBoard : ¬Good failset := by
  unfold Good legal word
  decide

theorem closes {f : F 12} (hf : Fits f)
    (reg : ∀ p q, Trace f p q → Disjoint p q ∧ q.card≤7) :
    ∃ g : Formula 12, FitsPos g ∧ g.leaves.length≤f.leaves := by
  cases he : erase f with
  | none =>
    have bb:=lifted hf reg failset (by rw [badCard]) (by rw [badCard];decide)
    rw [he] at bb
    exact (badBoard (bb.mp rfl)).elim
  | some g =>
    refine ⟨g,?_,by simpa [he,size] using eraseSize f⟩
    intro x hx
    let A := Finset.univ.filter (fun i => x i=true)
    have ha : point A=x := by
      funext i
      cases h : x i <;> simp [point,A,h]
    have wt:=sumPoint A
    rw [ha] at wt
    rw [wt] at hx
    obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hx
    have bb:=lifted hf reg A lo hi
    rw [he,ha] at bb
    have enc:=encoding A
    change Good A ↔ ∃ s : Fin 4 → Fin 3, (∑ b,(s b:ℕ))%3=0 ∧ ∀ b,point A (finProdFinEquiv (b,s b))=true at enc
    rw [ha] at enc
    exact bb.trans enc

theorem obstruction {f : F 12} (hf : Fits f)
    (cheap : ∀ g : Formula 12, FitsPos g → f.leaves<g.leaves.length) :
    ∃ p q, Trace f p q ∧ (¬Disjoint p q ∨ 8≤q.card) := by
  classical
  by_contra! h
  obtain ⟨g,good,le⟩:=closes hf (by
    intro p q tr
    have hr:=h p q tr
    exact ⟨hr.1,by omega⟩)
  exact (Nat.not_lt_of_ge le) (cheap g good)

end PEqualNP.Outside.L_clb_805_aux.TraceProof
