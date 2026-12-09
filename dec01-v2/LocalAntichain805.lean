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
namespace Choice805.Orbit
open PEqualNP.MetaComplexity

def slots : D → List (V × Bool)
  | .lit i b => [(i,b)]
  | .and a b | .or a b => slots a ++ slots b

end Choice805.Orbit
namespace Choice805.Orbit
open PEqualNP.MetaComplexity

abbrev Atom := V × Bool
abbrev Rows := Finset S
abbrev Bank := Finset Atom
abbrev Tables := Rows → Rows → Finset Bank
def HasSupport (table : Tables) (pos neg : Rows) (bank : Bank) :=
  ∃ a ∈ table pos neg, a ⊆ bank

def Columns (pos neg : Rows) (t : D) := (∀ x ∈ pos, t.eval (input x) = true) ∧
  (∀ x ∈ neg, t.eval (input x) = false)

/-- Entries may be supersets of the exact minimal-support family. A
successful table entry only has to lie inside each newly generated support. -/
structure TableClosed (allow : Bank) (P₀ N₀ : Rows) (table : Tables) : Prop where
  atom : ∀ (pos neg : Rows) (i : V) (b : Bool), (i,b) ∈ allow → pos ⊆ P₀ → neg ⊆ N₀ → pos.Nonempty → neg.Nonempty →
    Columns pos neg (.lit i b) → HasSupport table pos neg {(i,b)}
  posSplit : ∀ (l r n : Rows) (a b : Bank), l∪r ⊆ P₀ → n ⊆ N₀ → l.Nonempty → r.Nonempty → n.Nonempty →
    Disjoint l r → a ∈ table l n → b ∈ table r n → Disjoint a b →
    HasSupport table (l∪r) n (a∪b)
  negSplit : ∀ (p l r : Rows) (a b : Bank), p ⊆ P₀ → l∪r ⊆ N₀ → p.Nonempty → l.Nonempty → r.Nonempty →
    Disjoint l r → a ∈ table p l → b ∈ table p r → Disjoint a b →
    HasSupport table p (l∪r) (a∪b)

private theorem has_weaken {table : Tables} {p n : Rows} {a b : Bank}
    (h : HasSupport table p n a) (ab : a ⊆ b) : HasSupport table p n b := by
  obtain ⟨w,hw,sub⟩ := h
  exact ⟨w,hw,sub.trans ab⟩

private theorem append_info (a b : D) (h : (slots a ++ slots b).Nodup) :
    (slots a).Nodup ∧ (slots b).Nodup ∧ Disjoint (slots a).toFinset (slots b).toFinset := by
  obtain ⟨l,r,dis⟩ := List.nodup_append.mp h
  refine ⟨l,r,Finset.disjoint_left.mpr ?_⟩
  intro atom hl hr
  exact dis atom (List.mem_toFinset.mp hl) atom (List.mem_toFinset.mp hr) rfl

private theorem parts {α : Type} [DecidableEq α] (s : Finset α) (flag : α → Bool) :
    s.filter (fun i => flag i=true) ∪ s.filter (fun i => flag i=false) = s ∧
    Disjoint (s.filter (fun i => flag i=true)) (s.filter (fun i => flag i=false)) := by
  constructor
  · ext x
    cases h : flag x <;> simp [h]
  · apply Finset.disjoint_left.mpr
    intro i hl hr
    have hl' := (Finset.mem_filter.mp hl).2
    have hr' := (Finset.mem_filter.mp hr).2
    simp [hl'] at hr'

private theorem unsplit {table : Tables} {p n : Rows} {a b : Bank}
    (t : HasSupport table p n a) : HasSupport table p n (a∪b) :=
  has_weaken t Finset.subset_union_left

theorem table_bound {allow : Bank} {P₀ N₀ : Rows} (table : Tables) (closed : TableClosed allow P₀ N₀ table)
    (t : D) (nd : (slots t).Nodup) (p n : Rows) (hp : p.Nonempty) (hn : n.Nonempty)
    (can : (slots t).toFinset ⊆ allow) (onP : p ⊆ P₀) (onN : n ⊆ N₀) (col : Columns p n t) : HasSupport table p n (slots t).toFinset := by
  induction t generalizing p n with
  | lit i b => simpa [slots] using closed.atom p n i b (can (by simp [slots])) onP onN hp hn col
  | and l r il ir =>
    obtain ⟨nl,nr,dd⟩ := append_info l r nd
    have cl : (slots l).toFinset ⊆ allow := by
      intro i hi
      apply can
      simpa [slots] using (Or.inl (List.mem_toFinset.mp hi) : i ∈ slots l ∨ i ∈ slots r)
    have cr : (slots r).toFinset ⊆ allow := by
      intro i hi
      apply can
      simpa [slots] using (Or.inr (List.mem_toFinset.mp hi) : i ∈ slots l ∨ i ∈ slots r)
    let a := n.filter (fun x => l.eval (input x) = false)
    let b := n.filter (fun x => l.eval (input x) = true)
    have ⟨union,dis⟩ := parts n (fun x => l.eval (input x))
    have all : a∪b=n := by simpa [a,b,Finset.union_comm] using union
    have dx : Disjoint a b := dis.symm
    have hl : Columns p a l := by
      refine ⟨fun x hx => ?_,fun x h => (Finset.mem_filter.mp h).2⟩
      have v := col.1 x hx
      simp only [DMFormula.eval, Bool.and_eq_true] at v
      exact v.1
    have hr : Columns p b r := by
      constructor
      · intro x hx
        have v := col.1 x hx
        simp only [DMFormula.eval,Bool.and_eq_true] at v
        exact v.2
      · intro x hx
        obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hx
        simpa [DMFormula.eval,yes] using col.2 x mem
    change HasSupport table p n (slots l ++ slots r).toFinset
    rw [List.toFinset_append]
    by_cases ha : a.Nonempty
    · by_cases hb : b.Nonempty
      · obtain ⟨aa,ma,sa⟩ := il nl p a hp ha cl onP ((Finset.filter_subset _ _).trans onN) hl
        obtain ⟨bb,mb,sb⟩ := ir nr p b hp hb cr onP ((Finset.filter_subset _ _).trans onN) hr
        have d := dd.mono sa sb
        rw [← all]
        exact has_weaken (closed.negSplit p a b aa bb onP (by rw [all]; exact onN) hp ha hb dx ma mb d) (Finset.union_subset_union sa sb)
      · have eq := Finset.not_nonempty_iff_eq_empty.mp hb
        have q : a=n := by simpa [eq] using all
        rw [← q]
        exact has_weaken (il nl p a hp ha cl onP ((Finset.filter_subset _ _).trans onN) hl) Finset.subset_union_left
    · have eq := Finset.not_nonempty_iff_eq_empty.mp ha
      have q : b=n := by simpa [eq] using all
      rw [← q]
      exact has_weaken (ir nr p b hp (q.symm ▸ hn) cr onP ((Finset.filter_subset _ _).trans onN) hr) Finset.subset_union_right
  | or l r il ir =>
    obtain ⟨nl,nr,dd⟩ := append_info l r nd
    have cl : (slots l).toFinset ⊆ allow := by
      intro i hi
      apply can
      simpa [slots] using (Or.inl (List.mem_toFinset.mp hi) : i ∈ slots l ∨ i ∈ slots r)
    have cr : (slots r).toFinset ⊆ allow := by
      intro i hi
      apply can
      simpa [slots] using (Or.inr (List.mem_toFinset.mp hi) : i ∈ slots l ∨ i ∈ slots r)
    let a := p.filter (fun x => l.eval (input x) = true)
    let b := p.filter (fun x => l.eval (input x) = false)
    have ⟨union,dis⟩ := parts p (fun x => l.eval (input x))
    have all : a∪b=p := union
    have dx : Disjoint a b := dis
    have hl : Columns a n l := by
      refine ⟨fun x h => (Finset.mem_filter.mp h).2,fun x hx => ?_⟩
      have v := col.2 x hx
      cases h : l.eval (input x)
      · rfl
      · simp [DMFormula.eval,h] at v
    have hr : Columns b n r := by
      constructor
      · intro x hx
        obtain ⟨mem,no⟩ := Finset.mem_filter.mp hx
        simpa [DMFormula.eval,no] using col.1 x mem
      · intro x hx
        have v := col.2 x hx
        cases h : r.eval (input x)
        · rfl
        · simp [DMFormula.eval,h] at v
    change HasSupport table p n (slots l ++ slots r).toFinset
    rw [List.toFinset_append]
    by_cases ha : a.Nonempty
    · by_cases hb : b.Nonempty
      · obtain ⟨aa,ma,sa⟩ := il nl a n ha hn cl ((Finset.filter_subset _ _).trans onP) onN hl
        obtain ⟨bb,mb,sb⟩ := ir nr b n hb hn cr ((Finset.filter_subset _ _).trans onP) onN hr
        rw [← all]
        exact has_weaken (closed.posSplit a b n aa bb (by rw [all]; exact onP) onN ha hb hn dx ma mb (dd.mono sa sb)) (Finset.union_subset_union sa sb)
      · have eq := Finset.not_nonempty_iff_eq_empty.mp hb
        have q : a=p := by simpa [eq] using all
        rw [← q]
        exact has_weaken (il nl a n ha hn cl ((Finset.filter_subset _ _).trans onP) onN hl) Finset.subset_union_left
    · have eq := Finset.not_nonempty_iff_eq_empty.mp ha
      have q : b=p := by simpa [eq] using all
      rw [← q]
      exact has_weaken (ir nr b n (q.symm ▸ hp) hn cr ((Finset.filter_subset _ _).trans onP) onN hr) Finset.subset_union_right

theorem empty_excludes {allow : Bank} {P₀ N₀ : Rows} (table : Tables) (closed : TableClosed allow P₀ N₀ table) (p n : Rows)
    (hp : p.Nonempty) (hn : n.Nonempty) (empty : table p n=∅) (t : D) (nd : (slots t).Nodup) (can : (slots t).toFinset ⊆ allow) (onP : p ⊆ P₀) (onN : n ⊆ N₀) :
    ¬ Columns p n t := by
  intro separates
  obtain ⟨s,mem,_⟩ := table_bound table closed t nd p n hp hn can onP onN separates
  simpa [empty] using mem
end Choice805.Orbit
