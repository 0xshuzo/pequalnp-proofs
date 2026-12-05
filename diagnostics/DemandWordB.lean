import PEqualNP.Defs

namespace PHPDemand
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def need (A B : Clause V) (a : V → Bool) : Prop := ClauseSat a A ∧ ¬ ClauseSat a B
def replaceAt (a b : V → Bool) (x : V) : V → Bool := fun i => if i=x then b x else a i

private theorem falseReplace {a b : V → Bool} {C : Clause V}
    (u : ¬ClauseSat a C) (v : ¬ClauseSat b C) (x : V) : ¬ClauseSat (replaceAt a b x) C := by
  rintro ⟨⟨i,s⟩,mem,eq⟩
  by_cases h : i=x
  · subst i
    exact v ⟨_,mem,by simpa [replaceAt] using eq⟩
  · exact u ⟨_,mem,by simpa [replaceAt,h] using eq⟩

private theorem someReplace {a b : V → Bool} {A B : Clause V}
    (u : need A B a) (v : need A B b) (x : V) :
    need A B (replaceAt a b x) ∨ need A B (replaceAt b a x) := by
  obtain ⟨⟨⟨i,s⟩,hi,si⟩,ua⟩ := u
  obtain ⟨⟨⟨j,t⟩,hj,tj⟩,vb⟩ := v
  by_cases h : i=x
  · by_cases k : j=x
    · subst j
      exact Or.inl ⟨⟨_,hj,by simpa [replaceAt] using tj⟩,falseReplace ua vb x⟩
    · exact Or.inr ⟨⟨_,hj,by simpa [replaceAt,k] using tj⟩,falseReplace vb ua x⟩
  · exact Or.inl ⟨⟨_,hi,by simpa [replaceAt,h] using si⟩,falseReplace ua vb x⟩

private theorem flip {q : Finset V} {x : V} (mem : x∈q) {a b : V → Bool}
    (diff : a x ≠ b x) (s : Bool) (ok : LinEqSat a (q,s)) :
    ¬LinEqSat (replaceAt a b x) (q,s) := by
  intro both
  let S := (q.erase x).filter (fun j => a j = true)
  have rm : ((q.erase x).filter (fun j => replaceAt a b x j = true)) = S := by
    ext j
    by_cases h : j=x
    · subst j
      simp [S]
    · simp [S,replaceAt,h]
  have card (c : V → Bool) :
      (q.filter (fun j => c j=true)).card =
      ((q.erase x).filter (fun j => c j=true)).card + (if c x then 1 else 0) := by
    have id := Finset.insert_erase mem
    calc
      _ = ((insert x (q.erase x)).filter (fun j => c j=true)).card := by rw [id]
      _ = _ := by
        have missing : x ∉ (q.erase x).filter (fun j => c j=true) := by
          intro h
          exact (Finset.notMem_erase x q) (Finset.mem_filter.mp h).1
        by_cases yes : c x=true
        · rw [Finset.filter_insert,if_pos yes,Finset.card_insert_of_notMem missing]
          simp [yes]
        · rw [Finset.filter_insert,if_neg yes]
          simp [yes]
  change (Odd (q.filter (fun v => a v=true)).card ↔ s=true) at ok
  change (Odd (q.filter (fun v => replaceAt a b x v=true)).card ↔ s=true) at both
  have congr := ok.trans both.symm
  rw [card a,card (replaceAt a b x),rm] at congr
  have rx : replaceAt a b x x=b x := by simp [replaceAt]
  rw [rx] at congr
  change (Odd (S.card+(if a x then 1 else 0)) ↔ Odd (S.card+(if b x then 1 else 0))) at congr
  simp only [Nat.odd_iff] at congr
  cases ha : a x <;> cases hb : b x <;> simp [ha,hb] at diff congr <;> omega

theorem fixed {A B : Clause V} {q : Finset V} {s : Bool}
    (introRule : ∀ a, need A B a → LinEqSat a (q,s))
    {a b : V → Bool} (u : need A B a) (v : need A B b) :
    ∀ x∈q, a x=b x := by
  intro x mem
  by_contra diff
  rcases someReplace u v x with h|h
  · exact flip mem diff s (introRule _ u) (introRule _ h)
  · exact flip mem (Ne.symm diff) s (introRule _ v) (introRule _ h)

theorem opposite {A B C D : Clause V} {q : Finset V}
    (left : ∀ a, need A B a → LinEqSat a (q,false))
    (right : ∀ a, need C D a → LinEqSat a (q,true))
    {a b : V → Bool} (u : need A B a) (v : need C D b) :
    ∃ x∈q, ∃ s : Bool,
        (∀ y, ClauseSat y A → ClauseSat y B ∨ y x=s) ∧
        (∀ y, ClauseSat y C → ClauseSat y D ∨ y x=(!s)) := by
  classical
  have existsDiff : ∃ x∈q, a x≠b x := by
    by_contra! eq
    have same : q.filter (fun j => a j=true) = q.filter (fun j => b j=true) := by
      ext j
      by_cases mem : j∈q
      · simp [mem,eq j mem]
      · simp [mem]
    have no := left a u
    have yes := right b v
    change (Odd (q.filter (fun j => a j=true)).card ↔ false=true) at no
    change (Odd (q.filter (fun j => b j=true)).card ↔ true=true) at yes
    have bad : Odd (q.filter (fun j => a j=true)).card := by rw [same]; exact yes.mpr rfl
    exact Bool.noConfusion (no.mp bad)
  obtain ⟨x,mem,ne⟩ := existsDiff
  refine ⟨x,mem,a x,?_,?_⟩
  · intro y h
    by_cases ok : ClauseSat y B
    · exact Or.inl ok
    · exact Or.inr (fixed left ⟨h,ok⟩ u x mem)
  · intro y h
    by_cases ok : ClauseSat y D
    · exact Or.inl ok
    · have val := fixed right ⟨h,ok⟩ v x mem
      have rev : b x=(!a x) := by cases ha : a x <;> cases hb : b x <;> simp_all
      exact Or.inr (val.trans rev)

end PHPDemand
