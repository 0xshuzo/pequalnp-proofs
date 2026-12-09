import Mathlib

namespace Choice805.Orbit
abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3
def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ)) % 3 = 0
def zeroWord : S := {0,3,6,9}
def move (e : V ≃ V) (x : S) : S := x.image e
def mask (s : S) : Nat := ∑ i ∈ s, 2^i.val
def legalWords : Finset S := {
  ({0,3,6,9} : S),
  ({0,3,7,11} : S),
  ({0,3,8,10} : S),
  ({0,4,6,11} : S),
  ({0,4,7,10} : S),
  ({0,4,8,9} : S),
  ({0,5,6,10} : S),
  ({0,5,7,9} : S),
  ({0,5,8,11} : S),
  ({1,3,6,11} : S),
  ({1,3,7,10} : S),
  ({1,3,8,9} : S),
  ({1,4,6,10} : S),
  ({1,4,7,9} : S),
  ({1,4,8,11} : S),
  ({1,5,6,9} : S),
  ({1,5,7,11} : S),
  ({1,5,8,10} : S),
  ({2,3,6,10} : S),
  ({2,3,7,9} : S),
  ({2,3,8,11} : S),
  ({2,4,6,9} : S),
  ({2,4,7,11} : S),
  ({2,4,8,10} : S),
  ({2,5,6,11} : S),
  ({2,5,7,10} : S),
  ({2,5,8,9} : S)}
def representatives : Finset S := {
  ({0,1,2,3,4,5,6,7} : S),
  ({0,1,2,3,4,5,7,8} : S),
  ({0,1,2,3,4,5,6,9} : S),
  ({0,1,2,3,4,5,7,9} : S),
  ({0,1,2,3,4,6,7,9} : S),
  ({0,1,2,3,5,6,7,9} : S),
  ({0,1,2,4,5,6,7,9} : S),
  ({0,1,2,4,5,7,8,9} : S),
  ({0,1,2,3,4,5,7,10} : S),
  ({0,1,2,3,4,6,7,10} : S),
  ({0,1,2,3,5,6,7,10} : S),
  ({0,1,2,4,5,6,7,10} : S),
  ({0,1,2,3,4,5,8,10} : S),
  ({0,1,2,3,5,6,8,10} : S),
  ({0,1,2,4,5,6,8,10} : S),
  ({0,1,2,4,5,7,8,10} : S),
  ({0,1,3,4,6,7,9,10} : S),
  ({0,2,3,4,6,7,9,10} : S),
  ({1,2,3,4,6,7,9,10} : S),
  ({0,2,3,5,6,7,9,10} : S),
  ({1,2,3,5,6,7,9,10} : S),
  ({1,2,4,5,6,7,9,10} : S),
  ({1,2,4,5,6,8,9,10} : S),
  ({1,2,4,5,7,8,9,10} : S),
  ({1,2,4,5,7,8,10,11} : S)}
theorem move_card (f : V ≃ V) (x : S) : (move f x).card = x.card :=
  Finset.card_image_of_injective _ f.injective


end Choice805.Orbit

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

end PEqualNP.MetaComplexity
namespace PEqualNP.ReadOnceFormula

/-- The operation of an inner node: AND or OR. -/
inductive Op where
  | and
  | or
  deriving DecidableEq, Repr

/-- A monotone formula on `n` variables: a leaf reads variable `i`; a node applies AND or OR to
two subformulas. No constants. -/
inductive Formula (n : ℕ) where
  | leaf (i : Fin n)
  | node (o : Op) (l r : Formula n)
  deriving DecidableEq, Repr

namespace Formula

variable {n : ℕ}

/-- The value of `φ` at the point `y`. -/
def eval : Formula n → (Fin n → Bool) → Bool
  | leaf i, y => y i
  | node Op.and l r, y => l.eval y && r.eval y
  | node Op.or l r, y => l.eval y || r.eval y

/-- The variables of the leaves of `φ`, left to right, with repetitions. -/
def leaves : Formula n → List (Fin n)
  | leaf i => [i]
  | node _ l r => l.leaves ++ r.leaves

end Formula
end PEqualNP.ReadOnceFormula

namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
abbrev D := DMFormula 12
abbrev M := Formula 12
def input (x : S) (i : V) := decide (i ∈ x)
def band (x : S) := 4 ≤ x.card ∧ x.card ≤ 6
def good (x : S) := ∃ w ∈ legalWords, w ⊆ x

theorem moved_mem (f : V ≃ V) (x : S) (i : V) :
    f i ∈ move f x ↔ i ∈ x := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact f.injective eq ▸ hj
  · exact fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem undo (f : V ≃ V) (x : S) : move f.symm (move f x) = x := by
  simp [move, Finset.image_image, Function.comp_def]

theorem move_surj (f : V ≃ V) (y : S) : ∃ x, move f x = y :=
  ⟨move f.symm y, undo f.symm y⟩

theorem moved_band (f : V ≃ V) (x : S) : band (move f x) ↔ band x := by
  simp [band, move_card]

theorem moved_compl (f : V ≃ V) (x : S) :
    move f (Finset.univ \ x) = Finset.univ \ move f x := by
  ext j
  obtain ⟨i,rfl⟩ := f.surjective j
  simp only [moved_mem, Finset.mem_sdiff, Finset.mem_univ, true_and]

theorem moved_erase (f : V ≃ V) (x : S) (i : V) :
    move f (x.erase i) = (move f x).erase (f i) := by
  ext j
  obtain ⟨k,rfl⟩ := f.surjective j
  simp [moved_mem, Finset.mem_erase]

def Hom (f : V ≃ V) := ∀ w ∈ legalWords, move f w ∈ legalWords

theorem move_good (f : V ≃ V) (h : Hom f) {x : S} (hx : good x) : good (move f x) := by
  obtain ⟨w,hw,sub⟩ := hx
  exact ⟨move f w,h w hw,Finset.image_subset_image sub⟩

def dmMap (f : V ≃ V) : D → D
  | .lit i s => .lit (f i) s
  | .and a b => .and (dmMap f a) (dmMap f b)
  | .or a b => .or (dmMap f a) (dmMap f b)

def mMap (f : V ≃ V) : M → M
  | .leaf i => .leaf (f i)
  | .node op a b => .node op (mMap f a) (mMap f b)

theorem dm_size (f : V ≃ V) (t : D) : (dmMap f t).leaves = t.leaves := by
  induction t <;> simp_all [dmMap, DMFormula.leaves]

theorem m_size (f : V ≃ V) (t : M) : (mMap f t).leaves.length = t.leaves.length := by
  induction t <;> simp_all [mMap, Formula.leaves]

theorem dm_undo (f : V ≃ V) (t : D) : dmMap f.symm (dmMap f t) = t := by
  induction t <;> simp_all [dmMap]

theorem dm_eval (f : V ≃ V) (t : D) (x : S) :
    (dmMap f t).eval (input (move f x)) = t.eval (input x) := by
  induction t <;> simp_all [dmMap, DMFormula.eval, input, moved_mem]

theorem m_eval (f : V ≃ V) (t : M) (x : S) :
    (mMap f t).eval (input (move f x)) = t.eval (input x) := by
  induction t with
  | leaf i => simp [mMap, Formula.eval, input, moved_mem]
  | node op a b ha hb => cases op <;> simp [mMap, Formula.eval, ha, hb]

def pool (s : Bool) : D → S
  | .lit i b => if b=s then {i} else ∅
  | .and a b | .or a b => pool s a ∪ pool s b

theorem pool_map (f : V ≃ V) (s : Bool) (t : D) :
    pool s (dmMap f t) = move f (pool s t) := by
  induction t with
  | lit i b => by_cases h : b=s <;> simp [pool, dmMap, move, h]
  | and a b ha hb => simp [pool, dmMap, ha, hb, move, Finset.image_union]
  | or a b ha hb => simp [pool, dmMap, ha, hb, move, Finset.image_union]

def splitEval : D → S → S → Bool
  | .lit i true, p, _ => decide (i ∈ p)
  | .lit i false, _, n => decide (i ∈ n)
  | .and a b, p, n => splitEval a p n && splitEval b p n
  | .or a b, p, n => splitEval a p n || splitEval b p n

theorem split_map (f : V ≃ V) (t : D) (p n : S) :
    splitEval (dmMap f t) (move f p) (move f n) = splitEval t p n := by
  induction t with
  | lit i b => cases b <;> simp [dmMap, splitEval, moved_mem]
  | and a b ha hb => simp [dmMap, splitEval, ha, hb]
  | or a b ha hb => simp [dmMap, splitEval, ha, hb]

def Sound (t : D) := ∀ x, band x → t.eval (input x) = true → good x
def HasFive (t : D) := ∃ x : S, x.card = 5 ∧ t.eval (input x) = true
def Covers (t : D) (r : M) := ∀ x, band x →
  (t.eval (input x) = true → r.eval (input x) = true) ∧
  (r.eval (input x) = true → good x)

def ExceptionalAt (t : D) (e : S) :=
  ∃ i ∈ e, splitEval t (e.erase i) (Finset.univ \ e) = true

structure Branch (e u : S) (t : D) : Prop where
  size : t.leaves = 16
  positives : pool true t = u
  negatives : pool false t = Finset.univ \ e
  sound : Sound t
  five : HasFive t
  exceptional : ExceptionalAt t e

def LocalCase (e u : S) (k : ℕ) := ∀ t : D, Branch e u t →
  ∃ r : M, Covers t r ∧ r.leaves.length ≤ k

theorem branch_map (f : V ≃ V) (h : Hom f) {e u : S} {t : D} (ht : Branch e u t) :
    Branch (move f e) (move f u) (dmMap f t) := by
  constructor
  · exact (dm_size f t).trans ht.size
  · rw [pool_map, ht.positives]
  · rw [pool_map, ht.negatives, moved_compl]
  · intro y hy why
    obtain ⟨x,rfl⟩ := move_surj f y
    have ok := ht.sound x ((moved_band f x).mp hy) (by simpa only [dm_eval] using why)
    exact move_good f h ok
  · obtain ⟨x,cx,ok⟩ := ht.five
    exact ⟨move f x,(move_card f x).trans cx,(dm_eval f t x).trans ok⟩
  · obtain ⟨i, hi, hit⟩ := ht.exceptional
    refine ⟨f i,(moved_mem f e i).mpr hi,?_⟩
    rw [← moved_erase, ← moved_compl, split_map]
    exact hit

theorem cover_map (f : V ≃ V) (h : Hom f) {t : D} {r : M} (hc : Covers t r) :
    Covers (dmMap f t) (mMap f r) := by
  intro y hy
  obtain ⟨x,rfl⟩ := move_surj f y
  obtain ⟨yes,no⟩ := hc x ((moved_band f x).mp hy)
  rw [dm_eval, m_eval]
  exact ⟨yes,fun hr => move_good f h (no hr)⟩

theorem transfer (f : V ≃ V) (hf : Hom f) (hb : Hom f.symm)
    (e u : S) (k : ℕ) (h : LocalCase (move f e) (move f u) k) :
    LocalCase e u k := by
  intro t ht
  obtain ⟨r,hc,sz⟩ := h (dmMap f t) (branch_map f hf ht)
  refine ⟨mMap f.symm r,?_,(m_size f.symm r).le.trans sz⟩
  simpa only [dm_undo] using cover_map f.symm hb hc

end Choice805.Orbit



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
namespace PEqualNP.Outside.L_clb_805_aux.TraceBand

def inhabited (p q : S) := ∃ X : S, p⊆X ∧ Disjoint X q ∧ 4≤X.card ∧ X.card≤6
def implicant (p q : S) := ∀ X : S, p⊆X → Disjoint X q → 4≤X.card → X.card≤6 → Good X

theorem classify {p q : S} (real : inhabited p q) :
  implicant p q ↔ Good p ∨ ((Finset.univ \ q).card=4 ∧ Good (Finset.univ \ q)) := by
  obtain ⟨X,px,xq,x4,x6⟩:=real
  have pq : Disjoint p q := xq.mono_left px
  have xu : X⊆Finset.univ \ q := fun i hi => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,Finset.disjoint_left.mp xq hi⟩
  constructor
  · intro h
    by_cases hp : 4≤p.card
    · exact Or.inl (h p (Finset.Subset.refl _) pq hp ((Finset.card_le_card px).trans x6))
    · have hn : 8≤q.card := by
        by_contra! small
        have force:=forcePositive (X:=p) pq (by omega) (Finset.Subset.refl p)
          (by omega) h
        obtain ⟨s,_,sub⟩:=force
        have lb:=Finset.card_le_card sub
        rw [weights] at lb
        omega
      have c:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ q)
      have hf : (Finset.univ : S).card=12 := by decide
      have le:=Finset.card_le_card xu
      have eq : X=Finset.univ \ q := Finset.eq_of_subset_of_card_le xu (by omega)
      exact Or.inr ⟨by omega,eq ▸ h X px xq x4 x6⟩
  · intro h Y py yq y4 y6
    rcases h with ⟨s,hs,sp⟩|⟨c,g⟩
    · exact ⟨s,hs,sp.trans py⟩
    · have yu : Y⊆Finset.univ \ q := fun i hi => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,Finset.disjoint_left.mp yq hi⟩
      have eq := Finset.eq_of_subset_of_card_le yu (by omega)
      rw [eq]
      exact g

end PEqualNP.Outside.L_clb_805_aux.TraceBand

namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
def SupportCover (e u : S) (r : M) : Prop :=
  r.leaves.length ≤ 15 ∧ r.eval (input e)=true ∧
  (∀ w ∈ legalWords, w⊆u → r.eval (input w)=true) ∧
  (∀ x : S, r.eval (input x)=true → good x)


def Trace : D → S → S → Prop
  | .lit i true,p,q => p={i} ∧ q=∅
  | .lit i false,p,q => p=∅ ∧ q={i}
  | .and l r,p,q => ∃ a b c d, Trace l a b ∧ Trace r c d ∧ p=a∪c ∧ q=b∪d
  | .or l r,p,q => Trace l p q ∨ Trace r p q

theorem trace_iff (f : D) (A B : S) :
    splitEval f A B=true ↔ ∃ p q, Trace f p q ∧ p⊆A ∧ q⊆B := by
  induction f with
  | lit i sign => cases sign <;> simp [splitEval,Trace]
  | and l r il ir =>
    rw [splitEval,Bool.and_eq_true,il,ir]
    constructor
    · rintro ⟨⟨a,b,hl,ha,hb⟩,c,d,hr,hc,hd⟩
      exact ⟨a∪c,b∪d,⟨a,b,c,d,hl,hr,rfl,rfl⟩,Finset.union_subset ha hc,Finset.union_subset hb hd⟩
    · rintro ⟨p,q,⟨a,b,c,d,l,r,rfl,rfl⟩,h1,h2⟩
      exact ⟨⟨a,b,l,Finset.subset_union_left.trans h1,Finset.subset_union_left.trans h2⟩,
             ⟨c,d,r,Finset.subset_union_right.trans h1,Finset.subset_union_right.trans h2⟩⟩
  | or l r il ir =>
    rw [splitEval,Bool.or_eq_true,il,ir]
    constructor
    · rintro (⟨p,q,h,a,b⟩|⟨p,q,h,a,b⟩)
      · exact ⟨p,q,Or.inl h,a,b⟩
      · exact ⟨p,q,Or.inr h,a,b⟩
    · rintro ⟨p,q,(h|h),a,b⟩
      · exact Or.inl ⟨p,q,h,a,b⟩
      · exact Or.inr ⟨p,q,h,a,b⟩


private theorem ordinary_eval (t : D) (x : S) :
    t.eval (input x) = splitEval t x (Finset.univ \ x) := by
  induction t with
  | lit i b => cases b <;> simp [DMFormula.eval,splitEval,input]
  | and a b ha hb => simp [DMFormula.eval,splitEval,ha,hb]
  | or a b ha hb => simp [DMFormula.eval,splitEval,ha,hb]


end Choice805.Orbit
namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula


private theorem words_image : (Finset.univ.filter (fun s : Fin 4 → Fin 3 => (∑ b, (s b : ℕ))%3=0)).image
    PEqualNP.Outside.L_clb_805_aux.TraceBand.word = legalWords := by
  set_option maxRecDepth 20000 in decide +kernel

theorem true_good (x : S) : good x ↔ PEqualNP.Outside.L_clb_805_aux.TraceBand.Good x := by
  unfold good PEqualNP.Outside.L_clb_805_aux.TraceBand.Good PEqualNP.Outside.L_clb_805_aux.TraceBand.legal
  rw [← words_image]
  constructor
  · rintro ⟨w,hw,sub⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨s,(Finset.mem_filter.mp hs).2,sub⟩
  · rintro ⟨s,hs,sub⟩
    exact ⟨PEqualNP.Outside.L_clb_805_aux.TraceBand.word s,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩,sub⟩

private theorem tracePools {t : D} {p n : S} (tr : Trace t p n) : p⊆pool true t ∧ n⊆pool false t := by
  induction t generalizing p n with
  | lit i b => cases b <;> simp_all [Trace,pool]
  | and a b ha hb =>
    obtain ⟨p1,n1,p2,n2,l,r,rfl,rfl⟩ := tr
    exact ⟨Finset.union_subset_union (ha l).1 (hb r).1,Finset.union_subset_union (ha l).2 (hb r).2⟩
  | or a b ha hb =>
    rcases tr with h | h
    · exact ⟨(ha h).1.trans Finset.subset_union_left,(ha h).2.trans Finset.subset_union_left⟩
    · exact ⟨(hb h).1.trans Finset.subset_union_right,(hb h).2.trans Finset.subset_union_right⟩

private theorem from_dis {a n : S} (h : Disjoint a n) : n ⊆ Finset.univ \ a := by
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h' => Finset.disjoint_left.mp h h' hi⟩

theorem physical_projection {t : D} {e u x : S} (he : e.card=4) (ht : Branch e u t)
    (hx : band x) (yes : t.eval (input x)=true) :
    x = e ∨ (band (x∩u) ∧ good (x∩u) ∧ t.eval (input (x∩u))=true) := by
  rw [ordinary_eval] at yes
  obtain ⟨p,n,tr,hp,hn⟩ := (trace_iff t x _).mp yes
  have pools := tracePools tr
  rw [ht.positives,ht.negatives] at pools
  have xn : Disjoint x n := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (hn h)).2 hi)
  have inhabited : PEqualNP.Outside.L_clb_805_aux.TraceBand.inhabited p n := ⟨x,hp,xn,hx.1,hx.2⟩
  have imp : PEqualNP.Outside.L_clb_805_aux.TraceBand.implicant p n := by
    intro y py dy lo hi
    apply (true_good _).mp
    apply ht.sound y ⟨lo,hi⟩
    rw [ordinary_eval]
    exact (trace_iff t y _).mpr ⟨p,n,tr,py,from_dis dy⟩
  rcases (PEqualNP.Outside.L_clb_805_aux.TraceBand.classify inhabited).mp imp with norm | ex
  · right
    have pst := Finset.subset_inter hp pools.1
    have gg := (true_good p).mpr norm
    obtain ⟨s,_,sw⟩ := norm
    have lo := Finset.card_le_card (sw.trans pst)
    rw [PEqualNP.Outside.L_clb_805_aux.TraceBand.weights] at lo
    obtain ⟨w,hw,wp⟩ := gg
    refine ⟨⟨lo,(Finset.card_le_card Finset.inter_subset_left).trans hx.2⟩,⟨w,hw,wp.trans pst⟩,?_⟩
    rw [ordinary_eval]
    apply (trace_iff t _ _).mpr
    exact ⟨p,n,tr,pst,from_dis (xn.mono_left Finset.inter_subset_left)⟩
  · left
    have eSub : e ⊆ Finset.univ \ n := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun iN => (Finset.mem_sdiff.mp (pools.2 iN)).2 hi⟩
    have xSub := from_dis xn.symm
    have eqE := Finset.eq_of_subset_of_card_le eSub (by rw [he,ex.1])
    have eqX := Finset.eq_of_subset_of_card_le xSub (ex.1 ▸ hx.1)
    exact eqX.trans eqE.symm

theorem positive_up (r : M) {x y : S} (sub : x ⊆ y) (h : r.eval (input x)=true) :
    r.eval (input y)=true := by
  induction r with
  | leaf i => simpa [Formula.eval,input] using sub (show i ∈ x by simpa [Formula.eval,input] using h)
  | node op a b ha hb =>
    cases op with
    | and =>
      obtain ⟨ah,bh⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ha ah,hb bh⟩
    | or =>
      rcases Bool.or_eq_true_iff.mp h with ah | bh
      · exact Bool.or_eq_true_iff.mpr (Or.inl (ha ah))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (hb bh))

theorem support_cover_implies_case {u : S} {r : M} (H : SupportCover zeroWord u r) :
    LocalCase zeroWord u 15 := by
  intro t ht
  obtain ⟨price,zero,all,sound⟩ := H
  refine ⟨r,?_,price⟩
  intro x hx
  refine ⟨?_,sound x⟩
  intro yes
  rcases physical_projection (by decide : zeroWord.card=4) ht hx yes with rfl | ⟨_,⟨w,hw,sub⟩,_⟩
  · exact zero
  · exact positive_up r (sub.trans Finset.inter_subset_left) (all w hw (sub.trans Finset.inter_subset_right))

end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.ReadOnceFormula
private def wordList : List S := [
  ({0,3,6,9} : S),
  ({0,3,7,11} : S),
  ({0,3,8,10} : S),
  ({0,4,6,11} : S),
  ({0,4,7,10} : S),
  ({0,4,8,9} : S),
  ({0,5,6,10} : S),
  ({0,5,7,9} : S),
  ({0,5,8,11} : S),
  ({1,3,6,11} : S),
  ({1,3,7,10} : S),
  ({1,3,8,9} : S),
  ({1,4,6,10} : S),
  ({1,4,7,9} : S),
  ({1,4,8,11} : S),
  ({1,5,6,9} : S),
  ({1,5,7,11} : S),
  ({1,5,8,10} : S),
  ({2,3,6,10} : S),
  ({2,3,7,9} : S),
  ({2,3,8,11} : S),
  ({2,4,6,9} : S),
  ({2,4,7,11} : S),
  ({2,4,8,10} : S),
  ({2,5,6,11} : S),
  ({2,5,7,10} : S),
  ({2,5,8,9} : S)]
private theorem list_word (w : S) : w ∈ wordList ↔ w ∈ legalWords := by
  have h : wordList.toFinset = legalWords := by decide +kernel
  rw [← h]; simp
/-- The expansion into minimal requirements is used only for checking a
small concrete positive formula. It permits redundant terms. -/
def clauses : M → List S
  | .leaf i => [{i}]
  | .node .or a b => clauses a ++ clauses b
  | .node .and a b => (clauses a).flatMap (fun x => (clauses b).map (fun y => x∪y))

theorem clause_iff (r : M) (x : S) :
    r.eval (input x)=true ↔ ∃ w ∈ clauses r, w ⊆ x := by
  induction r with
  | leaf i => simp [Formula.eval,input,clauses]
  | node op a b ha hb =>
    cases op with
    | or =>
      simp only [Formula.eval,Bool.or_eq_true,ha,hb,clauses,List.mem_append]
      constructor
      · rintro (⟨w,hw,h⟩|⟨w,hw,h⟩)
        · exact ⟨w,Or.inl hw,h⟩
        · exact ⟨w,Or.inr hw,h⟩
      · rintro ⟨w,(hw|hw),h⟩
        · exact Or.inl ⟨w,hw,h⟩
        · exact Or.inr ⟨w,hw,h⟩
    | and =>
      simp only [Formula.eval,Bool.and_eq_true,ha,hb,clauses,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨⟨w,hw,h⟩,v,hv,k⟩
        exact ⟨w∪v,⟨w,hw,v,hv,rfl⟩,Finset.union_subset h k⟩
      · rintro ⟨_,⟨w,hw,v,hv,rfl⟩,h⟩
        exact ⟨⟨w,hw,Finset.subset_union_left.trans h⟩,v,hv,Finset.subset_union_right.trans h⟩

private def certify (u : S) (r : M) : Bool :=
  decide (r.leaves.length ≤ 15) && r.eval (input zeroWord) &&
  wordList.all (fun w => !(decide (w⊆u)) || r.eval (input w)) &&
  (clauses r).all (fun c => wordList.any (fun w => decide (w⊆c)))

private theorem certify_ok (u : S) (r : M) (h : certify u r=true) : SupportCover zeroWord u r := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨size,zero⟩,all⟩,sound⟩ := h
  refine ⟨size,zero,?_,?_⟩
  · intro w hw sub
    have a := all w ((list_word _).mpr hw)
    simpa [sub] using a
  · intro x hx
    obtain ⟨c,hc,sub⟩ := (clause_iff _ _).mp hx
    obtain ⟨w,hw,goodw⟩ := List.any_eq_true.mp (sound c hc)
    exact ⟨w,(list_word _).mp hw,(of_decide_eq_true goodw).trans sub⟩

def easyTable : List (S × M) := [
  ({0,1,2,3,4,5,6,7}, (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9))),
  ({0,1,2,3,4,5,7,8}, (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9))),
  ({0,1,2,3,4,5,6,9}, (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
  ({0,1,2,3,4,5,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))))),
  ({0,1,2,3,4,6,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4))))))),
  ({0,1,2,3,5,6,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5))))))),
  ({0,1,2,4,5,6,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5))))))),
  ({0,1,2,4,5,7,8,9}, (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))))),
  ({0,1,2,3,4,5,7,10}, (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5))))))),
  ({0,1,2,3,4,6,7,10}, (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))))),
  ({0,1,2,3,5,6,7,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7))) (.node .and (.leaf 3) (.leaf 10))))),
  ({0,1,2,4,5,6,7,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7))) (.node .and (.leaf 4) (.leaf 10))))),
  ({0,1,2,3,4,5,8,10}, (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10))))),
  ({0,1,2,3,5,6,8,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5))) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5))) (.node .and (.leaf 6) (.leaf 10))))),
  ({0,1,2,4,5,6,8,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8))) (.node .and (.leaf 4) (.leaf 10))))),
  ({0,1,2,4,5,7,8,10}, (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))))))]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem easy_ok : easyTable.all (fun z => certify z.1 z.2) = true := by decide +kernel

theorem easy_covers {u : S} (h : u ∈ easyTable.map Prod.fst) :
    ∃ r : M, SupportCover zeroWord u r := by
  obtain ⟨⟨s,r⟩,mem,eqn⟩ := List.mem_map.mp h
  subst u
  exact ⟨r,certify_ok s r (List.all_eq_true.mp easy_ok (s,r) mem)⟩
end Choice805.Orbit

namespace Choice805.Orbit
theorem sixteen_cases {u : S} (h : u ∈ easyTable.map Prod.fst) : LocalCase zeroWord u 15 := by
  obtain ⟨r,hr⟩ := easy_covers h
  exact support_cover_implies_case hr

theorem count_sixteen : (easyTable.map Prod.fst).toFinset.card=16 := by decide +kernel
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity
def board (m : Nat) : S := Finset.univ.filter (fun i => m.testBit i.val=true)
def Dom (u n x y : S) := (∀ i ∈ u, i ∈ x → i ∈ y) ∧ (∀ i ∈ n, i ∉ x → i ∉ y)

private theorem signed_up (t : D) {x y : S}
    (h : Dom (pool true t) (pool false t) x y) (a : t.eval (input x) = true) :
    t.eval (input y)=true := by
  induction t with
  | lit i b =>
    cases b with
    | false =>
      have z : i ∉ x := by simpa [DMFormula.eval,input] using a
      have k := h.2 i (by simp [pool]) z
      simpa [DMFormula.eval,input] using k
    | true =>
      have z : i ∈ x := by simpa [DMFormula.eval,input] using a
      have k := h.1 i (by simp [pool]) z
      simpa [DMFormula.eval,input] using k
  | and l r il ir =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr
      ⟨il ⟨fun i hi => h.1 i (Finset.mem_union_left _ hi),fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩ a,
       ir ⟨fun i hi => h.1 i (Finset.mem_union_right _ hi),fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩ b⟩
  | or l r il ir =>
    rcases Bool.or_eq_true_iff.mp a with a | b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (il
         ⟨fun i hi => h.1 i (Finset.mem_union_left _ hi),fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩ a))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (ir
         ⟨fun i hi => h.1 i (Finset.mem_union_right _ hi),fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩ b))


end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.ReadOnceFormula PEqualNP.MetaComplexity
def used1758 : S := board 1758
def raw : Fin 27 → Nat := ![604, 606, 724, 1620, 1748, 1166, 1178, 1182, 1738, 668, 716, 718, 1676, 1692, 662, 730, 1682, 1686, 1110, 1234, 1238, 1626, 1116, 1228, 1244, 1612, 1614]
private def rowsU : List S := (([1,2,3,4,6,7,9,10] : List V).sublists).map List.toFinset
private theorem rowsU_complete : rowsU.toFinset=used1758.powerset := by
  set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in decide +kernel

private def knownGood (x : S) := wordList.any (fun w => decide (w⊆x))
private theorem knownGood_iff (x : S) : knownGood x=true ↔ good x := by
  simp only [knownGood, List.any_eq_true, decide_eq_true_eq, list_word, good]

private def domB (x y:S) : Bool :=
  decide (x∩used1758 ⊆ y) && decide (y∩(Finset.univ \ zeroWord) ⊆ x)
private theorem getDom {x y:S} (h : domB x y=true) : Dom used1758 (Finset.univ \ zeroWord) x y := by
  simp only [domB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i iu ix => h.1 (Finset.mem_inter.mpr ⟨ix,iu⟩),
         fun i off nx iy => nx (h.2 (Finset.mem_inter.mpr ⟨iy,off⟩))⟩

private def bandB (x:S) := decide (4≤x.card ∧ x.card≤6)
private theorem bandB_ok {x:S} : bandB x=true ↔ band x := by simp [bandB,band]

private def checkedCover {m : Nat} (r:M) (g : Fin m → Fin 27) :=
  decide (r.leaves.length ≤ 15) && r.eval (input zeroWord) &&
  (clauses r).all knownGood && rowsU.all (fun y =>
      !(bandB y && knownGood y && !(r.eval (input y))) ||
      (List.finRange m).any (fun a => domB y (board (raw (g a)))))

private theorem escape {m : Nat} (r:M) (g : Fin m → Fin 27) (h : checkedCover r g=true)
    (t : D) (ht : Branch zeroWord used1758 t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤15) :
    ∃ a : Fin m, t.eval (input (board (raw (g a))))=true := by
  simp only [checkedCover,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨price,zero⟩,sound⟩,all⟩ := h
  have miss : ∃ x : S, band x ∧ t.eval (input x)=true ∧ r.eval (input x)≠true := by
    by_contra! noMiss
    apply no
    refine ⟨r,?_,price⟩
    intro x hx
    refine ⟨noMiss x hx,?_⟩
    intro hit
    obtain ⟨c,hc,sub⟩ := (clause_iff r _).mp hit
    obtain ⟨w,hw,sw⟩ := (knownGood_iff _).mp (sound c hc)
    exact ⟨w,hw,sw.trans sub⟩
  obtain ⟨x,hx,hit,lost⟩ := miss
  rcases physical_projection (by decide : zeroWord.card=4) ht hx hit with rfl | ⟨b,goodY,yes⟩
  · exact False.elim (lost zero)
  let y := x∩used1758
  have present : y∈rowsU.toFinset := by
    rw [rowsU_complete,Finset.mem_powerset]
    exact Finset.inter_subset_right
  have neg : r.eval (input y)=false := by
    cases h : r.eval (input y)
    · rfl
    · exact False.elim (lost (positive_up r Finset.inter_subset_left h))
  have hitall := all y (List.mem_toFinset.mp present)
  have vb : bandB y=true := bandB_ok.mpr b
  have vg : knownGood y=true := (knownGood_iff _).mpr goodY
  simp only [vb,vg,neg,Bool.not_false,Bool.and_self,Bool.not_true,Bool.false_or] at hitall
  obtain ⟨j,_,sel⟩ := List.any_eq_true.mp hitall
  have dom : Dom (pool true t) (pool false t) y (board (raw (g j))) := by
    rw [ht.positives,ht.negatives]
    exact getDom sel
  exact ⟨j,signed_up t dom yes⟩

def g0 : Fin 5 → Fin 27 := ![0, 1, 2, 3, 4]
private def cover0 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4))) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))) (.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 10)))))
private theorem certify0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g1 : Fin 4 → Fin 27 := ![5, 6, 7, 8]
private def cover1 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4))) (.node .and (.leaf 6) (.leaf 9))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4))) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))
private theorem certify1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g2 : Fin 5 → Fin 27 := ![9, 10, 11, 12, 13]
private def cover2 : M := (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7))) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))
private theorem certify2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g3 : Fin 4 → Fin 27 := ![14, 15, 16, 17]
private def cover3 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 2) (.leaf 10))) (.node .and (.leaf 3) (.leaf 6))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10))) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))
private theorem certify3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g4 : Fin 4 → Fin 27 := ![18, 19, 20, 21]
private def cover4 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7))) (.node .and (.leaf 3) (.leaf 9))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7))) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))
private theorem certify4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g5 : Fin 5 → Fin 27 := ![22, 23, 24, 25, 26]
private def cover5 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10))) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))
private theorem certify5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel


def ChoiceRows (v0 : Fin 5) (v1 : Fin 4) (v2 : Fin 5) (v3 : Fin 4) (v4 : Fin 4) (v5 : Fin 5) : List (Fin 27) := [g0 v0, g1 v1, g2 v2, g3 v3, g4 v4, g5 v5]

theorem six_escape (t : D) (ht : Branch zeroWord used1758 t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤15) :
    ∃ v0 : Fin 5, ∃ v1 : Fin 4, ∃ v2 : Fin 5, ∃ v3 : Fin 4, ∃ v4 : Fin 4, ∃ v5 : Fin 5, ∀ k ∈ ChoiceRows v0 v1 v2 v3 v4 v5, t.eval (input (board (raw k)))=true := by
  obtain ⟨v0,h0⟩ := escape _ _ certify0 t ht no
  obtain ⟨v1,h1⟩ := escape _ _ certify1 t ht no
  obtain ⟨v2,h2⟩ := escape _ _ certify2 t ht no
  obtain ⟨v3,h3⟩ := escape _ _ certify3 t ht no
  obtain ⟨v4,h4⟩ := escape _ _ certify4 t ht no
  obtain ⟨v5,h5⟩ := escape _ _ certify5 t ht no
  refine ⟨v0,v1,v2,v3,v4,v5,?_⟩
  intro k hk
  simp only [ChoiceRows,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h <;> subst k <;> assumption
end Choice805.Orbit
