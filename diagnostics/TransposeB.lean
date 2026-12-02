import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19144.Transpose
variable {α : Type} [DecidableEq α]
abbrev Bank (α : Type) := Finset (Finset α)

inductive Run : Bank α → Nat → Bank α → Prop
  | nil (B) : Run B 0 B
  | snoc {B C k} (t:Run B k C) (u v : Finset α) (hu:u∈C) (hv:v∈C) : Run B (k+1) (insert (u∪v) C)

theorem concatenate {B C D:Bank α} {k l} (one:Run B k C) (two:Run C l D) :
    Run B (k+l) D := by
  induction two with
  | nil => simp [one]
  | snoc _ u v hu hv ih =>
    simpa only [Nat.add_assoc] using Run.snoc ih u v hu hv

theorem enlarge (B:Bank α) (t:Bank α) (ne:t.Nonempty) (present:t⊆B) :
    ∃ C k, Run B k C ∧ B⊆C ∧ t.biUnion id∈C ∧ k+1≤t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at ne
  | @insert x s hx ih =>
    have xmem:x∈B:=present (Finset.mem_insert_self ..)
    by_cases emp:s=∅
    · subst s
      refine ⟨B,0,Run.nil B,Finset.Subset.rfl,?_,?_⟩ <;> simp [xmem]
    · obtain ⟨C,k,trace,old,last,size⟩:=ih (Finset.nonempty_iff_ne_empty.mpr emp)
        (fun i hi=>present (Finset.mem_insert_of_mem hi))
      let D:=insert (x∪s.biUnion id) C
      refine ⟨D,k+1,Run.snoc trace x (s.biUnion id) (old xmem) last,?_,?_,?_⟩
      · exact old.trans (Finset.subset_insert ..)
      · simp [D,Finset.biUnion_insert]
      · rw [Finset.card_insert_of_notMem hx];omega

theorem reverseBuild {N:ℕ} (B:Bank α) (value:Fin N→Finset α)
    (uses:Fin N→Bank α) (nonempty:∀i,(uses i).Nonempty)
    (equation:∀i,value i=(uses i).biUnion id)
    (ready:∀i,∀s∈uses i,s∈B ∨ ∃j:Fin N,i<j ∧ value j=s) :
    ∃ C k, Run B k C ∧ B⊆C ∧ (∀i,value i∈C) ∧
      k+N≤∑i,(uses i).card := by
  classical
  let active (t:ℕ) := Finset.univ.filter fun (i : Fin N) => N ≤ i.val + t
  have go(t:ℕ)(ht:t≤N) : ∃C k,Run B k C ∧ B⊆C ∧ (∀i∈active t,value i∈C) ∧
      k+t≤∑i∈active t,(uses i).card := by
    induction t with
    | zero =>
      have empty:active 0=∅ := by ext i;simp [active, Nat.not_le_of_lt i.isLt]
      exact ⟨B,0,Run.nil B,Finset.Subset.rfl,by simp [empty],by simp [empty]⟩
    | succ t ih =>
      obtain ⟨C,k,trace,old,stored,cost⟩:=ih (by omega)
      let i:Fin N:=⟨N-(t+1),by omega⟩
      have eq:active (t+1)=insert i (active t) := by
        ext j
        simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
        change N≤j.val+(t+1) ↔ j=i ∨ N≤j.val+t
        constructor
        · intro h
          by_cases greater:N≤j.val+t
          · exact Or.inr greater
          · left;apply Fin.ext;change j.val=N-(t+1);omega
        · rintro (rfl|h)
          · change N≤N-(t+1)+(t+1);omega
          · omega
      have outside:i∉active t := by
        simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
        change ¬N≤N-(t+1)+t
        omega
      have before:uses i⊆C := by
        intro s hs
        rcases ready i s hs with pre|⟨j,hj,rfl⟩
        · exact old pre
        · apply stored
          change j∈Finset.univ.filter _
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          change N≤j.val+t
          change N-(t+1)<j.val at hj
          omega
      obtain ⟨D,l,extra,more,done,bound⟩:=enlarge C (uses i) (nonempty i) before
      refine ⟨D,k+l,concatenate trace extra,old.trans more,?_,?_⟩
      · intro j hj
        rw [eq,Finset.mem_insert] at hj
        rcases hj with rfl|rest
        · rwa [equation]
        · exact more (stored _ rest)
      · rw [eq,Finset.sum_insert outside]
        omega
  obtain ⟨C,k,run,prev,mem,price⟩:=go N (le_refl N)
  have eq:active N=Finset.univ := by ext i;simp [active]
  rw [eq] at mem price
  exact ⟨C,k,run,prev,fun i=>mem i (Finset.mem_univ _),price⟩

theorem socketLimit {I G Q:ℕ} {σ:Type} [Fintype σ] [DecidableEq σ]
    (count:Fintype.card σ=2*G+Q) (source:σ→Fin (I+G)) (dest:σ→Finset α)
    (B:Bank α) (v:Fin (I+G)→Finset α) (uses:Fin (I+G)→Bank α)
    (valid:∀i,uses i=(Finset.univ.filter fun s=>source s=i).image dest)
    (ne:∀i,(uses i).Nonempty) (eq:∀i,v i=(uses i).biUnion id)
    (before:∀i,∀s∈uses i,s∈B ∨ ∃j,i<j ∧ v j=s) :
    ∃C k,Run B k C ∧ (∀i,v i∈C) ∧ k+I≤G+Q := by
  classical
  obtain ⟨C,k,run,_,all,cost⟩:=reverseBuild B v uses ne eq before
  have cap:(∑i,(uses i).card)≤∑i:Fin (I+G),(Finset.univ.filter fun s=>source s=i).card := by
    apply Finset.sum_le_sum
    intro i _
    rw [valid]
    exact Finset.card_image_le
  have fibers:(∑i:Fin (I+G),(Finset.univ.filter fun s=>source s=i).card)=Fintype.card σ := by
    simpa using (Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=Finset.univ) source)
  rw [fibers,count] at cap
  exact ⟨C,k,run,all,by omega⟩
end PEqualNP.Outside.L_meta_19144.Transpose
