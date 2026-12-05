import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_163.CrossQuery
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def fails (s : V → Bool) (C : Clause V) := ∀ l ∈ C, s l.1 ≠ l.2

structure Book (V : Type) [DecidableEq V] (F : Set (Clause V)) where
  term : Nat → Clause V
  leaf : Set Nat
  pivot : Nat → V
  left : Nat → Nat
  right : Nat → Nat
  axiomAt : ∀ i ∈ leaf, term i ∈ F
  leftLt : ∀ i ∉ leaf, left i < i
  rightLt : ∀ i ∉ leaf, right i < i
  stepAt : ∀ i ∉ leaf, term i =
    (term (left i)).erase (pivot i,true) ∪ (term (right i)).erase (pivot i,false)

theorem leftFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = false) :
    fails s (B.term (B.left i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,true)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,mem⟩)

theorem rightFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = true) :
    fails s (B.term (B.right i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,false)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,mem⟩)

theorem probe (B : Book V F) (v : V) (s t : V → Bool)
    (diff : ∀ w, w ≠ v → s w = t w)
    (apart : ∀ A ∈ F, ¬ (fails s A ∧ fails t A)) (i : Nat)
    (hs : fails s (B.term i)) (ht : fails t (B.term i)) :
    ∃ j ≤ i, j ∉ B.leaf ∧ B.pivot j = v ∧ fails s (B.term j) ∧ fails t (B.term j) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases leaf : i ∈ B.leaf
    · exact False.elim (apart _ (B.axiomAt i leaf) ⟨hs,ht⟩)
    by_cases e : B.pivot i = v
    · exact ⟨i,le_rfl,leaf,e,hs,ht⟩
    have same := diff _ e
    cases sel : s (B.pivot i) with
    | false =>
      have lt := B.leftLt i leaf
      obtain ⟨j,hj,rest⟩ := ih _ lt (leftFails B leaf hs sel) (leftFails B leaf ht (same.symm.trans sel))
      exact ⟨j,Nat.le_trans hj (Nat.le_of_lt lt),rest⟩
    | true =>
      have lt := B.rightLt i leaf
      obtain ⟨j,hj,rest⟩ := ih _ lt (rightFails B leaf hs sel) (rightFails B leaf ht (same.symm.trans sel))
      exact ⟨j,Nat.le_trans hj (Nat.le_of_lt lt),rest⟩

def uniqueBefore (B : Book V F) (v : V) (last site : Nat) :=
  ∀ j ≤ last, j ∉ B.leaf → B.pivot j = v → j = site

theorem rightProbe (B : Book V F) (v : V) (s t : V → Bool)
    (diff : ∀ w, w ≠ v → s w = t w) (apart : ∀ A ∈ F, ¬ (fails s A ∧ fails t A))
    (last site : Nat) (u : uniqueBefore B v last site) (one : t v = true)
    (hs : fails s (B.term last)) (ht : fails t (B.term last)) :
    site ∉ B.leaf ∧ B.right site < site ∧ fails t (B.term (B.right site)) := by
  obtain ⟨j,hj,branch,val,_,bt⟩ := probe B v s t diff apart last hs ht
  obtain rfl := u _ hj branch val
  exact ⟨branch,B.rightLt _ branch,rightFails B branch bt (by simpa only [val] using one)⟩

end PEqualNP.Outside.L_pcx_163.CrossQuery
namespace PEqualNP.Outside.L_pcx_163.CrossQuery
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def amend (B : Book V F) (n : Nat) (tail : ∀ j ≥ n, j ∈ B.leaf)
    (C : Clause V) (ax : Bool) (v : V) (l r : Nat)
    (raw : ax=true → C∈F) (prior : ax=false → l<n ∧ r<n)
    (res : ax=false → C=(B.term l).erase (v,true) ∪ (B.term r).erase (v,false)) : Book V F where
  term := fun j => if j=n then C else B.term j
  leaf := {j | if j=n then ax=true else j∈B.leaf}
  pivot := fun j => if j=n then v else B.pivot j
  left := fun j => if j=n then l else B.left j
  right := fun j => if j=n then r else B.right j
  axiomAt := by
    intro j leaf
    change (if j=n then ax=true else j∈B.leaf) at leaf
    split <;> rename_i e
    · exact raw (by simpa [e] using leaf)
    · exact B.axiomAt _ (by simpa [e] using leaf)
  leftLt := by
    intro j branch
    change ¬ (if j=n then ax=true else j∈B.leaf) at branch
    by_cases e : j=n
    · subst j
      simp only [if_pos rfl] at branch ⊢
      exact (prior (by cases ax <;> simp_all)).1
    · simpa [e] using B.leftLt j (by simpa [e] using branch)
  rightLt := by
    intro j branch
    change ¬ (if j=n then ax=true else j∈B.leaf) at branch
    by_cases e : j=n
    · subst j
      simp only [if_pos rfl] at branch ⊢
      exact (prior (by cases ax <;> simp_all)).2
    · simpa [e] using B.rightLt j (by simpa [e] using branch)
  stepAt := by
    intro j branch
    change ¬ (if j=n then ax=true else j∈B.leaf) at branch
    by_cases e : j=n
    · subst j
      have br : ax=false := by cases ax <;> simp_all
      obtain ⟨lh,rh⟩ := prior br
      simpa [Nat.ne_of_lt lh,Nat.ne_of_lt rh] using res br
    · have orig : j∉B.leaf := by simpa [e] using branch
      have lt : j<n := by by_contra hn; exact orig (tail _ (by omega))
      have lh := Nat.ne_of_lt (Nat.lt_trans (B.leftLt j orig) lt)
      have rh := Nat.ne_of_lt (Nat.lt_trans (B.rightLt j orig) lt)
      simpa [e,lh,rh] using B.stepAt j orig

theorem extend (B : Book V F) (n : Nat) (tail : ∀j≥n,j∈B.leaf)
    (C : Clause V) (ax : Bool) (v : V) (l r : Nat)
    (raw : ax=true → C∈F) (prior : ax=false → l<n ∧ r<n)
    (res : ax=false → C=(B.term l).erase (v,true) ∪ (B.term r).erase (v,false)) :
    ∃ D : Book V F, (∀j≥n+1,j∈D.leaf) ∧
      (List.range (n+1)).map D.term=(List.range n).map B.term ++ [C] := by
  let D := amend B n tail C ax v l r raw prior res
  refine ⟨D,?_,?_⟩
  · intro j hj
    have ne : j ≠ n := by omega
    change (if j=n then ax=true else j∈B.leaf)
    simpa [ne] using tail j (by omega)
  · rw [List.range_succ, List.map_append]
    have prev : (List.range n).map D.term=(List.range n).map B.term := by
      apply List.map_congr_left
      intro j mem
      have ne := Nat.ne_of_lt (List.mem_range.mp mem)
      simp [D,amend,ne]
    rw [prev]
    simp [D,amend]

theorem physical [Inhabited V] (someRaw : ∃A,A∈F) {π : List (Clause V)} (d : IsDerivation F π) :
    ∃ B : Book V F, (∀j≥π.length,j∈B.leaf) ∧ (List.range π.length).map B.term=π.reverse := by
  induction d with
  | nil =>
    obtain ⟨A,hA⟩ := someRaw
    let B : Book V F := ⟨fun _=>A,Set.univ,fun _=>default,fun _=>0,fun _=>0,
      fun _ _=>hA,by simp,by simp,by simp⟩
    exact ⟨B,by simp [B],rfl⟩
  | @ax π C prev hc ih =>
    obtain ⟨B,tail,eq⟩ := ih
    obtain ⟨D,dt,rows⟩ := extend B π.length tail C true default 0 0 (fun _=>hc) (by simp) (by simp)
    exact ⟨D,dt,by simpa [eq] using rows⟩
  | @res π A E C prev ha he hr ih =>
    obtain ⟨B,tail,eq⟩ := ih
    have findOld (X : Clause V) (hx : X∈π) : ∃j<π.length,B.term j=X := by
      have hh : X∈(List.range π.length).map B.term := by simpa [eq] using hx
      obtain ⟨j,jin,jval⟩ := List.mem_map.mp hh
      exact ⟨j,List.mem_range.mp jin,jval⟩
    obtain ⟨l,lh,la⟩ := findOld A ha
    obtain ⟨r,rh,re⟩ := findOld E he
    obtain ⟨v,_,_,rule⟩ := hr
    obtain ⟨D,dt,rows⟩ := extend B π.length tail C false v l r (by simp) (fun _=>⟨lh,rh⟩)
      (fun _=>by simpa [la,re] using rule)
    exact ⟨D,dt,by simpa [eq] using rows⟩
end PEqualNP.Outside.L_pcx_163.CrossQuery

namespace PEqualNP.Outside.L_pcx_163.OwnerTrace
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_163.CrossQuery
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

inductive Path (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | stay (a : Nat) : Path edge a a
  | advance {a b c} : Path edge a b → edge b c → Path edge a c

theorem Path.trans {E : Nat → Nat → Prop} {a b c : Nat}
    (ab : Path E a b) (bc : Path E b c) : Path E a c := by
  induction bc with
  | stay => exact ab
  | advance _ h ih => exact .advance ih h

theorem Path.change {E G : Nat → Nat → Prop} {a b : Nat} (p : Path E a b)
    (h : ∀ i j, E i j → G i j) : Path G a b := by
  induction p with
  | stay => exact .stay _
  | advance _ e ih => exact .advance ih (h _ _ e)

theorem Path.last {E : Nat → Nat → Prop} {a b : Nat} (p : Path E a b) :
    a = b ∨ ∃ c, Path E a c ∧ E c b := by
  cases p with
  | stay => exact Or.inl rfl
  | advance path e => exact Or.inr ⟨_,path,e⟩

def Uses (B : Book V F) (j i : Nat) := j ∉ B.leaf ∧ (B.left j=i ∨ B.right j=i)
def Select (B : Book V F) (s : V → Bool) (j i : Nat) :=
  j ∉ B.leaf ∧ ((s (B.pivot j)=false ∧ B.left j=i) ∨ (s (B.pivot j)=true ∧ B.right j=i))
abbrev Alive (B : Book V F) (root i : Nat) := Path (Uses B) root i
def Reader (B : Book V F) (r i j : Nat) := Alive B r j ∧ Uses B j i
def Stop (B : Book V F) (r i : Nat) := ¬∃! j, Reader B r i j

theorem uses_lt {B : Book V F} {j i : Nat} (h : Uses B j i) : i<j := by
  rcases h with ⟨leaf,eq|eq⟩
  · exact eq ▸ B.leftLt j leaf
  · exact eq ▸ B.rightLt j leaf

theorem alive_le {B : Book V F} {r i : Nat} (h : Alive B r i) : i≤r := by
  induction h with
  | stay => exact le_rfl
  | advance _ e ih => exact (uses_lt e).le.trans ih

theorem select_uses {B : Book V F} {s : V → Bool} {i j : Nat}
    (h : Select B s i j) : Uses B i j := by
  rcases h with ⟨q,⟨_,left⟩|⟨_,right⟩⟩
  · exact ⟨q,Or.inl left⟩
  · exact ⟨q,Or.inr right⟩

theorem erase_select {B : Book V F} {s : V → Bool} {i j : Nat}
    (h : Path (Select B s) i j) : Alive B i j :=
  h.change (fun _ _ h => select_uses h)

theorem root_stop (B : Book V F) (r : Nat) : Stop B r r := by
  rintro ⟨j,mem,_⟩
  have h1 := alive_le mem.1
  have h2 := uses_lt mem.2
  omega

inductive Chain (B : Book V F) (root : Nat) : Nat → Nat → Prop where
  | endAt {i} : Stop B root i → Chain B root i i
  | next {i j o} : Reader B root i j → (∀ k, Reader B root i k → k=j) →
      Chain B root j o → Chain B root i o

theorem chain_end {B : Book V F} {r i o : Nat} (h : Chain B r i o) : Stop B r o := by
  induction h with
  | endAt e => exact e
  | next _ _ _ ih => exact ih

private theorem choose_aux (B : Book V F) (r k : Nat) : ∀ i, Alive B r i →
    r+1-i = k → ∃ o, Chain B r i o := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i alive sz
    by_cases next : ∃! j, Reader B r i j
    · obtain ⟨j,hj,un⟩ := next
      have hr := alive_le hj.1
      have hlt := uses_lt hj.2
      have dec : r+1-j < k := by omega
      obtain ⟨o,c⟩ := ih _ dec j hj.1 rfl
      exact ⟨o,.next hj un c⟩
    · exact ⟨i,.endAt next⟩

theorem choose_owner {B : Book V F} {r i : Nat} (a : Alive B r i) :
    ∃ o, Chain B r i o := choose_aux B r _ i a rfl

theorem dominates {B : Book V F} {r i o : Nat} (ch : Chain B r i o)
    (s : V → Bool) {v : Nat} (hv : Alive B r v) (stop : Stop B r v)
    (p : Path (Select B s) v i) : Path (Select B s) v o := by
  induction ch with
  | endAt => exact p
  | @next i j o hj only ch ih =>
    rcases p.last with eq|⟨k,pk,e⟩
    · subst v
      exact False.elim (stop ⟨j,hj,only⟩)
    · have live := hv.trans (erase_select pk)
      have eq := only k ⟨live,select_uses e⟩
      exact ih (eq ▸ pk)

theorem bad_path {B : Book V F} {s : V → Bool} {i j : Nat}
    (p : Path (Select B s) i j) (bad : fails s (B.term i)) : fails s (B.term j) := by
  induction p with
  | stay => exact bad
  | advance _ e ih =>
    rcases e with ⟨lt,⟨h,eq⟩|⟨h,eq⟩⟩
    · exact eq ▸ B.leftFails lt ih h
    · exact eq ▸ B.rightFails lt ih h

theorem finish (B : Book V F) (s : V → Bool) (i : Nat) :
    ∃ j, Path (Select B s) i j ∧ j ∈ B.leaf := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases leaf : i∈B.leaf
    · exact ⟨i,.stay i,leaf⟩
    · cases v : s (B.pivot i) with
      | false =>
        obtain ⟨j,p,m⟩ := ih _ (B.leftLt i leaf)
        exact ⟨j,(Path.advance (.stay i) (show Select B s i (B.left i) from
          ⟨leaf,Or.inl ⟨v,rfl⟩⟩)).trans p,m⟩
      | true =>
        obtain ⟨j,p,m⟩ := ih _ (B.rightLt i leaf)
        exact ⟨j,(Path.advance (.stay i) (show Select B s i (B.right i) from
          ⟨leaf,Or.inr ⟨v,rfl⟩⟩)).trans p,m⟩

def Private (B : Book V F) (r i : Nat) (s : V → Bool) :=
  ∀ j, Alive B r j → j∈B.leaf → fails s (B.term j) → j=i

theorem owner_path {B : Book V F} {r i o v : Nat} (ch : Chain B r i o)
    (s : V → Bool) (pr : Private B r i s) (live : Alive B r v)
    (stop : Stop B r v) (bad : fails s (B.term v)) : Path (Select B s) v o := by
  obtain ⟨j,p,leaf⟩ := finish B s v
  have eq := pr j (live.trans (erase_select p)) leaf (bad_path p bad)
  exact dominates ch s live stop (eq ▸ p)

theorem fresh_fails {B : Book V F} {r i o : Nat} (ch : Chain B r i o)
    (empty : B.term r = ∅) (s : V → Bool) (pr : Private B r i s) : fails s (B.term o) := by
  have rootBad : fails s (B.term r) := by simp [fails,empty]
  exact bad_path (owner_path ch s pr (.stay r) (root_stop B r) rootBad) rootBad

theorem mixed_earlier {B : Book V F} {r i o v : Nat} (ch : Chain B r i o)
    (empty : B.term r = ∅) (s t : V → Bool) (ps : Private B r i s) (pt : Private B r i t)
    (live : Alive B r v) (stop : Stop B r v)
    (bad : fails s (B.term v)) (good : ¬fails t (B.term v)) : o < v := by
  have le := alive_le (erase_select (owner_path ch s ps live stop bad))
  have neq : o ≠ v := by
    rintro rfl
    exact good (fresh_fails ch empty t pt)
  omega

end PEqualNP.Outside.L_pcx_163.OwnerTrace
