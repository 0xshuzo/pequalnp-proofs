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

theorem root_stop (B : Book V F) (r : Nat) : Stop B r r := by
  rintro ⟨j,mem,_⟩
  have h1 := alive_le mem.1
  have h2 := uses_lt mem.2
  omega

end PEqualNP.Outside.L_pcx_163.OwnerTrace
namespace PEqualNP.Outside.L_pcx_163.OwnerTrace
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_163.CrossQuery
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

noncomputable def liveSet (B : Book V F) (r : Nat) : Finset Nat := by
  classical
  exact (Finset.range (r+1)).filter (Alive B r)

@[simp] theorem mem_liveSet {B : Book V F} {r i : Nat} :
    i∈liveSet B r ↔ Alive B r i := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (alive_le h)),h⟩

private theorem has_reader {B : Book V F} {r i : Nat} (live : Alive B r i) (ne : i≠r) :
    ∃ j, Reader B r i j := by
  rcases live.last with e|⟨j,h,s⟩
  · exact (ne e.symm).elim
  · exact ⟨j,h,s⟩

private theorem unique_or_two {B : Book V F} {r i : Nat} (j : Nat)
    (h : Reader B r i j) (q : Stop B r i) : ∃ k, Reader B r i k ∧ k≠j := by
  classical
  by_contra! no
  exact q ⟨j,h,fun k hk => no k hk⟩

open scoped Classical in
theorem source_stop_price (B : Book V F) (r : Nat) :
    let L := liveSet B r
    2*(L.filter (·∈B.leaf)).card + (L.filter (Stop B r)).card ≤ L.card+2 := by
  classical
  let L := liveSet B r
  change 2*(L.filter (·∈B.leaf)).card + (L.filter (Stop B r)).card ≤ L.card+2
  let readers := fun i => L.filter (fun j => Uses B j i)
  have mr (i j : Nat) : j∈readers i ↔ Reader B r i j := by
    simp [readers,L,Reader]
  have lb (i : Nat) (hi : i∈L) :
      1+(if Stop B r i then 1 else 0) ≤ (readers i).card+(if i=r then 2 else 0) := by
    by_cases root : i=r
    · subst i
      simp [root_stop]
    have live : Alive B r i := mem_liveSet.mp hi
    obtain ⟨j,hj⟩ := has_reader live root
    have jmem := (mr i j).mpr hj
    by_cases st : Stop B r i
    · obtain ⟨k,hk,ne⟩ := unique_or_two j hj st
      have kmem := (mr i k).mpr hk
      have sub : {k,j} ⊆ readers i := by
        intro x hx
        rcases Finset.mem_insert.mp hx with same|m
        · simpa only [same] using kmem
        · have same := Finset.mem_singleton.mp m
          simpa only [same] using jmem
      have ct := Finset.card_le_card sub
      simpa [st,root,ne] using ct
    · have pos := Finset.card_pos.mpr ⟨j,jmem⟩
      simpa [st,root] using pos
  have rootIn : r∈L := mem_liveSet.mpr (.stay r)
  have low := Finset.sum_le_sum lb
  have low' : L.card+(L.filter (Stop B r)).card ≤ (∑ i∈L, (readers i).card)+2 := by
    rw [Finset.card_filter]
    simp only [Finset.sum_add_distrib] at low
    simpa [rootIn] using low
  have ub (j : Nat) (hj : j∈L) :
      (L.filter (Uses B j)).card ≤ if j∈B.leaf then 0 else 2 := by
    by_cases h : j∈B.leaf
    · simp [Uses,h]
    · have sub : L.filter (Uses B j) ⊆ {B.left j,B.right j} := by
        intro i m
        rcases (Finset.mem_filter.mp m).2.2 with e|e
        · simp [← e]
        · simp [← e]
      have ct := Finset.card_le_card sub
      by_cases eq : B.left j=B.right j <;> simp [h,eq] at ct ⊢ <;> omega
  have swap : (∑ i∈L, (readers i).card) = ∑ j∈L, (L.filter (Uses B j)).card := by
    simp only [readers,Finset.card_filter]
    rw [Finset.sum_comm]
  have up := Finset.sum_le_sum ub
  have add : (∑ j∈L, if j∈B.leaf then 0 else 2) + 2*(L.filter (·∈B.leaf)).card =
      2*L.card := by
    rw [Finset.card_filter,Finset.mul_sum,← Finset.sum_add_distrib]
    have each (i : Nat) : (if i∈B.leaf then 0 else 2)+2*(if i∈B.leaf then 1 else 0)=2 := by
      split <;> simp_all
    simp only [each]
    simp [Nat.mul_comm]
  omega

end PEqualNP.Outside.L_pcx_163.OwnerTrace
