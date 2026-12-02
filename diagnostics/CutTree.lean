import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_151.CutTree
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

inductive Tree (Q : Set (Clause V)) : Clause V → Nat → Prop where
  | leaf {A} (h : A ∈ Q) : Tree Q A 0
  | branch {A B i j} (v : V) (a : (v,true) ∈ A) (b : (v,false) ∈ B)
      (left : Tree Q A i) (right : Tree Q B j) :
      Tree Q (A.erase (v,true) ∪ B.erase (v,false)) (i+j+1)

inductive Query (Q : Set (Clause V)) : Clause V → Nat → Prop where
  | done {C A} (h : A ∈ Q) (sub : A ⊆ C) : Query Q C 0
  | split {C i j} (v : V) (l : Query Q (insert (v,true) C) i)
      (r : Query Q (insert (v,false) C) j) : Query Q C (i+j+1)

theorem queries {Q : Set (Clause V)} {C n} (t : Tree Q C n) :
    ∀ T : Clause V, C ⊆ T → Query Q T n := by
  induction t with
  | leaf h => intro T sub; exact .done h sub
  | @branch A B i j v a b l r il ir =>
    intro T sub
    apply Query.split v
    · apply il
      intro x hx
      by_cases h : x = (v,true)
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (.inr (sub (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h,hx⟩))))
    · apply ir
      intro x hx
      by_cases h : x = (v,false)
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (.inr (sub (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h,hx⟩))))

theorem realize {Q P : Set (Clause V)} {C n} (t : Query Q C n)
    (actual : ∀ A ∈ Q, ∃ B ∈ P, B ⊆ A) :
    ∃ D ⊆ C, ∃ m ≤ n, Tree P D m := by
  induction t with
  | done h sub =>
    obtain ⟨B,hB,s⟩ := actual _ h
    exact ⟨B,fun _ h => sub (s h),0,by omega,.leaf hB⟩
  | @split C i j v l r il ir =>
    obtain ⟨A,sa,m,hm,ta⟩ := il
    obtain ⟨B,sb,k,hk,tb⟩ := ir
    by_cases a : (v,true) ∈ A
    · by_cases b : (v,false) ∈ B
      · refine ⟨_,?_,m+k+1,by omega,.branch v a b ta tb⟩
        intro x hx
        rcases Finset.mem_union.mp hx with hl|hr
        · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hl
          exact (Finset.mem_insert.mp (sa mem)).resolve_left ne
        · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hr
          exact (Finset.mem_insert.mp (sb mem)).resolve_left ne
      · refine ⟨B,?_,k,by omega,tb⟩
        intro x hx
        exact (Finset.mem_insert.mp (sb hx)).resolve_left (fun eq => b (eq ▸ hx))
    · refine ⟨A,?_,m,by omega,ta⟩
      intro x hx
      exact (Finset.mem_insert.mp (sa hx)).resolve_left (fun eq => a (eq ▸ hx))

theorem append_tree {F Q : Set (Clause V)} {C n} (t : Tree Q C n) :
    ∀ (π : List (Clause V)), IsDerivation F π → (∀ A ∈ Q, A ∈ π) →
      ∃ ρ : List (Clause V), IsDerivation F ρ ∧ C ∈ ρ ∧
        (∀ D ∈ π, D ∈ ρ) ∧ ρ.length ≤ π.length+n := by
  induction t with
  | leaf h =>
    intro π der has
    exact ⟨π,der,has _ h,fun _ h => h,by omega⟩
  | @branch A B i j v a b l r il ir =>
    intro π der has
    obtain ⟨σ,ds,ha,inc,ls⟩ := il π der has
    obtain ⟨τ,dt,hb,step,lt⟩ := ir σ ds (fun K hk => inc _ (has K hk))
    let D := A.erase (v,true) ∪ B.erase (v,false)
    refine ⟨D::τ, .res dt (step _ ha) hb ⟨v,a,b,rfl⟩, List.Mem.head _, ?_, ?_⟩
    · exact fun K hk => List.Mem.tail _ (step _ (inc _ hk))
    · simp only [List.length_cons]; omega
end PEqualNP.Outside.L_pcx_151.CutTree
