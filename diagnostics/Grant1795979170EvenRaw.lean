import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_178.EvenRaw
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem pairWitness (u v : V) (f : Finset V) (hs : f.card≠1) :
    ∃ x : V→Bool, x u=true ∧ x v=true ∧ LinEqSat x (f,false) := by
  classical
  by_cases ho : Odd f.card
  · have large : 3 ≤ f.card := by
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨z,hz,zu,zv⟩ : ∃ z∈f, z≠u ∧ z≠v := by
      by_contra! no
      have sb : f ⊆ {u,v} := by
        intro i hi
        by_cases eq : i=u
        · simp [eq]
        · simp [no i hi eq]
      have hh := Finset.card_le_card sb
      have bound : ({u,v} : Finset V).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
      omega
    let x : V→Bool := fun i => decide (i≠z)
    have eq : f.filter (fun i=>x i=true)=f.erase z := by
      ext i
      simp [x,Finset.mem_erase,and_comm]
    have he : ¬ Odd (f.erase z).card := by
      rw [Finset.card_erase_of_mem hz,Nat.odd_iff]
      rw [Nat.odd_iff] at ho
      omega
    exact ⟨x,by simp [x,Ne.symm zu],by simp [x,Ne.symm zv],by simp [LinEqSat,eq,he]⟩
  · exact ⟨fun _=>true,rfl,rfl,by simpa [LinEqSat] using ho⟩

theorem rawFault {m n : Nat} {A : Clause (Fin m×Fin n)} (hA : A∈PHP m n)
    {f : Finset (Fin m×Fin n)} (hs : f.card≠1) :
    ∃x, ¬ClauseSat x A ∧ LinEqSat x (f,false) := by
  rcases hA with ⟨r,rfl⟩|⟨r,s,h,_,rfl⟩
  · refine ⟨fun _=>false,?_,by simp [LinEqSat]⟩
    rintro ⟨l,hl,bit⟩
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hl
    cases bit
  · obtain ⟨x,hr,hs',eq⟩ := pairWitness (r,h) (s,h) f hs
    refine ⟨x,?_,eq⟩
    rintro ⟨l,hl,bit⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · simp [hr] at bit
    · simp [hs'] at bit

theorem oriented {m n : Nat} {A : Clause (Fin m×Fin n)} (hA : A∈PHP m n)
    {D : LinClause (Fin m×Fin n)} (forces : ∀x,LinClauseSat x D → ClauseSat x A)
    {q : LinEq (Fin m×Fin n)} (hq : q∈D) (hs : q.1.card≠1) : q.2=true := by
  obtain ⟨f,b⟩ := q
  cases b with
  | true => rfl
  | false =>
    obtain ⟨x,bad,on⟩ := rawFault hA hs
    exact False.elim (bad (forces x ⟨_,hq,on⟩))
end PEqualNP.Outside.L_pcx_178.EvenRaw
