import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.ComponentBalance
open PEqualNP.ProofComplexity

inductive Segment (V : Type) [DecidableEq V] : Clause V → Type where
  | input (C : Clause V) : Segment V C
  | res {C D R : Clause V} (left : Segment V C) (right : Segment V D)
      (h : IsResolvent C D R) : Segment V R

namespace Segment
variable {V : Type} [DecidableEq V]
def inputs {C : Clause V} : Segment V C → List (Clause V)
  | .input D => [D]
  | .res l r _ => l.inputs ++ r.inputs

theorem supplied {C : Clause V} (s : Segment V C) (t : Literal V) (ht : t ∈ C) :
    ∃ D ∈ s.inputs, t ∈ D := by
  induction s with
  | input C => exact ⟨C,by simp [inputs],ht⟩
  | @res C D R l r h il ir =>
    obtain ⟨v,_,_,rfl⟩ := h
    rcases Finset.mem_union.mp ht with left | right
    · obtain ⟨B,m,b⟩ := il (Finset.mem_of_mem_erase left)
      exact ⟨B,List.mem_append_left _ m,b⟩
    · obtain ⟨B,m,b⟩ := ir (Finset.mem_of_mem_erase right)
      exact ⟨B,List.mem_append_right _ m,b⟩

theorem unopposed {C : Clause V} (s : Segment V C) (v : V) (b : Bool)
    (pos : ∃ D ∈ s.inputs, (v,b) ∈ D) (no : ∀ D ∈ s.inputs, (v,!b) ∉ D) :
    (v,b) ∈ C := by
  induction s with
  | input C =>
    obtain ⟨D,m,lit⟩ := pos
    have e : D = C := by simpa [inputs] using m
    simpa only [e] using lit
  | @res C D R l r h il ir =>
    obtain ⟨z,p,n,rfl⟩ := h
    have nl : ∀ B ∈ l.inputs, (v,!b) ∉ B := fun B m => no B (List.mem_append_left _ m)
    have nr : ∀ B ∈ r.inputs, (v,!b) ∉ B := fun B m => no B (List.mem_append_right _ m)
    have different : v ≠ z := by
      intro eq
      subst z
      cases hb : b with
      | false =>
        obtain ⟨B,m,val⟩ := supplied l (v,true) p
        exact nl B m (by simpa [hb] using val)
      | true =>
        obtain ⟨B,m,val⟩ := supplied r (v,false) n
        exact nr B m (by simpa [hb] using val)
    obtain ⟨B,m,lit⟩ := pos
    rcases List.mem_append.mp m with left | right
    · have keep : (v,b) ≠ (z,true) := fun eq => different (congrArg Prod.fst eq)
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨keep,il ⟨B,left,lit⟩ nl⟩)
    · have keep : (v,b) ≠ (z,false) := fun eq => different (congrArg Prod.fst eq)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨keep,ir ⟨B,right,lit⟩ nr⟩)

theorem discharged {C : Clause V} (s : Segment V C) {v : V} {b : Bool}
    (pos : ∃ D ∈ s.inputs, (v,b) ∈ D) (missing : (v,b) ∉ C) :
    ∃ D ∈ s.inputs, (v,!b) ∈ D := by
  by_contra none
  exact missing (unopposed s v b pos (fun D m n => none ⟨D,m,n⟩))

theorem fromDerivation {F : Set (Clause V)} {π : List (Clause V)}
    (d : IsDerivation F π) {C : Clause V} (mem : C ∈ π) :
    ∃ s : Segment V C, ∀ B ∈ s.inputs, B ∈ F := by
  induction d generalizing C with
  | nil => simp at mem
  | @ax π A prev h ih =>
    rcases List.mem_cons.mp mem with eq | old
    · subst C
      exact ⟨.input A,by simpa [inputs] using h⟩
    · exact ih old
  | @res π A B R prev pa pb h ih =>
    rcases List.mem_cons.mp mem with eq | old
    · subst C
      obtain ⟨l,hl⟩ := ih pa
      obtain ⟨r,hr⟩ := ih pb
      refine ⟨.res l r h,?_⟩
      intro K m
      rcases List.mem_append.mp m with a | b
      · exact hl K a
      · exact hr K b
    · exact ih old



def failsAt (x:V→Bool) (C:Clause V) : Prop := ∀ l∈C,x l.1 ≠ l.2

theorem failedInput {C:Clause V} (s:Segment V C) (x:V→Bool) (bad:failsAt x C) :
    ∃D∈s.inputs,failsAt x D := by
  induction s with
  | input D => exact ⟨D,by simp [inputs],bad⟩
  | @res C D R l r rule il ir =>
    obtain ⟨v,p,n,rfl⟩ := rule
    cases h:x v with
    | false =>
      have lc : failsAt x C := by
        intro t ht
        by_cases e : t=(v,true)
        · subst t
          simpa [h]
        · exact bad t (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,ht⟩))
      obtain ⟨A,ma,ba⟩ := il lc
      exact ⟨A,List.mem_append_left _ ma,ba⟩
    | true =>
      have rc : failsAt x D := by
        intro t ht
        by_cases e : t=(v,false)
        · subst t
          simpa [h]
        · exact bad t (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,ht⟩))
      obtain ⟨A,ma,ba⟩ := ir rc
      exact ⟨A,List.mem_append_right _ ma,ba⟩

theorem ownerSource (C:Nat→Clause V) (fresh:Nat→Clause V→Prop) (n:Nat)
    (split:∀ i<n,∃ t:Segment V (C i),∀ A∈t.inputs,fresh i A ∨ ∃ j < i,C j=A)
    (x:V→Bool) (i:Nat) (hi:i<n) (bad:failsAt x (C i)) :
    ∃ j ≤ i,failsAt x (C j) ∧ ∃A,fresh j A ∧ failsAt x A := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨t,ht⟩ := split i hi
    obtain ⟨A,ma,ba⟩ := failedInput t x bad
    rcases ht A ma with f|⟨k,ki,eq⟩
    · exact ⟨i,le_rfl,bad,A,f,ba⟩
    · have bk : failsAt x (C k) := eq.symm ▸ ba
      obtain ⟨j,jk,act,claim⟩ := ih k ki (Nat.lt_trans ki hi) bk
      exact ⟨j,Nat.le_trans jk (Nat.le_of_lt ki),act,claim⟩

theorem rootAlternative (C:Nat→Clause V) (fresh:Nat→Clause V→Prop) (n:Nat)
    (split:∀ i<n,∃ t:Segment V (C i),∀ A∈t.inputs,fresh i A ∨ ∃ j < i,C j=A)
    {R:Clause V} (root:Segment V R) (terminal:Clause V→Prop)
    (ports:∀ A∈root.inputs, terminal A ∨ ∃ j < n,C j=A) (x:V→Bool) (bad:failsAt x R) :
    (∃ A,terminal A ∧ failsAt x A) ∨
      ∃ j < n,failsAt x (C j) ∧ ∃ A,fresh j A ∧ failsAt x A := by
  obtain ⟨A,ma,ba⟩ := failedInput root x bad
  rcases ports A ma with last|⟨i,hi,eq⟩
  · exact Or.inl ⟨A,last,ba⟩
  · obtain ⟨j,ji,bj,claim⟩ := ownerSource C fresh n split x i hi (eq.symm ▸ ba)
    exact Or.inr ⟨j,Nat.lt_of_le_of_lt ji hi,bj,claim⟩
end Segment
end PEqualNP.Outside.L_pcx_166.ComponentBalance
