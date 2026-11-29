import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.CrossQuery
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

end PEqualNP.Outside.L_pcx_166.CrossQuery
namespace PEqualNP.Outside.L_pcx_166.CrossQuery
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
end PEqualNP.Outside.L_pcx_166.CrossQuery
