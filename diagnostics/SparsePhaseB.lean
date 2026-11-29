import PEqualNP.Defs
namespace Lpcx178SparsePhase
abbrev Code := Fin 2 × Fin 2

theorem triple : ∀ a b c : Code,
    a+(b+c)=0 ∨ a+(b+c)=a ∨ a+(b+c)=b ∨ a+(b+c)=c ∨
    a+(b+c)=a+b ∨ a+(b+c)=a+c ∨ a+(b+c)=b+c := by decide +kernel

theorem twoRepresentatives {V : Type} [DecidableEq V] (tag : V → Code) (S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧ T.card≤2 ∧ T.sum tag=S.sum tag := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,(fun _ h => h),by simp, rfl⟩
  | @insert a S ha ih =>
    obtain ⟨T,sub,sz,total⟩ := ih
    have at' : a∉T := fun h => ha (sub h)
    rw [Finset.sum_insert ha,←total]
    by_cases tiny : T.card≤1
    · exact ⟨insert a T,Finset.insert_subset_insert _ sub,by rw [Finset.card_insert_of_notMem at'];omega,
        Finset.sum_insert at'⟩
    have sz' : T.card=2 := by omega
    obtain ⟨b,c,bc,eq⟩ := Finset.card_eq_two.mp sz'
    subst T
    have bs : b∈S := sub (by simp)
    have cs : c∈S := sub (by simp)
    have ab : a≠b := by rintro rfl; exact ha bs
    have ac : a≠c := by rintro rfl; exact ha cs
    have bc' : b∉({c} : Finset V) := by simpa using bc
    simp only [Finset.sum_insert bc',Finset.sum_singleton]
    rcases triple (tag a) (tag b) (tag c) with h|h|h|h|h|h|h
    · exact ⟨∅,by simp,by simp,by simpa using h.symm⟩
    · exact ⟨{a},by simp,by simp,by simpa using h.symm⟩
    · exact ⟨{b},by simp [bs],by simp,by simpa using h.symm⟩
    · exact ⟨{c},by simp [cs],by simp,by simpa using h.symm⟩
    · exact ⟨{a,b},by simp [bs],by simp [ab],by simpa [ab] using h.symm⟩
    · exact ⟨{a,c},by simp [cs],by simp [ac],by simpa [ac] using h.symm⟩
    · exact ⟨{b,c},(fun _ hx => Finset.mem_insert_of_mem (sub hx)),by simp [bc],by simpa [bc] using h.symm⟩

theorem thinBoard {V : Type} [DecidableEq V] (tag : V → Code) {held board : Finset V}
    (inBoard : held ⊆ board) :
    ∃ small : Finset V, held ⊆ small ∧ small ⊆ board ∧
      small.card≤held.card+2 ∧ small.sum tag=board.sum tag := by
  classical
  obtain ⟨T,sub,size,eq⟩ := twoRepresentatives tag (board \ held)
  have apart : Disjoint held T := Finset.disjoint_left.mpr
    (fun _ h t => (Finset.mem_sdiff.mp (sub t)).2 h)
  refine ⟨held∪T,Finset.subset_union_left,
    Finset.union_subset inBoard (fun _ t => (Finset.mem_sdiff.mp (sub t)).1),?_,?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left size _)
  · rw [Finset.sum_union apart,eq,add_comm,Finset.sum_sdiff inBoard]
end Lpcx178SparsePhase
