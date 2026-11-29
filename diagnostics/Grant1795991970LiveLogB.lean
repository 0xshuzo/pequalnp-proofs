import PEqualNP.Outside.L_pcx_118
namespace PEqualNP.Outside.L_pcx_119_compile
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
inductive Log (F : Set (LinClause V)) :
    List (LinClause V × LinClause V) → List (LinClause V) → Prop where
| nil : Log F [] []
| ax {W π C} : Log F W π → C∈F → Log F W (C::π)
| res {W π C D R} : Log F W π → C∈π → D∈π → IsLinResolvent C D R → Log F W (R::π)
| weak {W π C D} : Log F W π → C∈π → (∀a,LinClauseSat a C → LinClauseSat a D) →
    Log F ((C,D)::W) (D::π)

end PEqualNP.Outside.L_pcx_119_compile
namespace PEqualNP.Outside.PhpLiveLog
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Graph PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

/-- Read precisely the live antecedents in their original chronological order.
Every emitted weakening records a different live unary entry. -/
theorem livePrefix {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (n : Nat) (nr : n ≤ r+1) :
    ∃ (W : List (LinClause V × LinClause V)) (L : List (LinClause V)) (charged : Finset Nat),
      Log F W L ∧ L.length ≤ n ∧ W.length = charged.card ∧
      (∀ j ∈ charged, j < n ∧ j ∈ WithArity P r 1) ∧
      ∀ j < n, j ∈ Live P r → C j ∈ L := by
  classical
  induction n with
  | zero => exact ⟨[],[],∅,.nil,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨W,L,S,log,len,paid,owned,haveLine⟩ := ih (by omega)
    have old (j : Nat) (hj : j ∈ S) : j<n+1 ∧ j ∈ WithArity P r 1 :=
      ⟨by have := (owned j hj).1; omega,(owned j hj).2⟩
    by_cases live : n ∈ Live P r
    · have out (j : Nat) (jn : j < n+1) (jl : j ∈ Live P r) : C j ∈ C n :: L := by
        by_cases eqn : j=n
        · simp [eqn]
        · exact List.mem_cons_of_mem _ (haveLine j (by omega) jl)
      have sz : (C n :: L).length ≤ n+1 := by simpa using Nat.succ_le_succ len
      rcases rules n (by omega) with ax | wk | res
      · exact ⟨W,C n::L,S,.ax log ax.2,sz,paid,old,out⟩
      · obtain ⟨j,jn,par,infer⟩ := wk
        have jlive := live_closed rules live (show Edge P n j by simp [Edge,par])
        have nj : n ∉ S := fun hm => (Nat.lt_irrefl n) (owned n hm).1
        have ownn : n ∈ WithArity P r 1 := Finset.mem_filter.mpr ⟨live,by simp [par]⟩
        refine ⟨(C j,C n)::W,C n::L,insert n S,.weak log (haveLine j jn jlive) infer,sz,?_,?_,out⟩
        · simp [nj,paid]
        · intro i hi
          rcases Finset.mem_insert.mp hi with eq | mem
          · subst i
            exact ⟨by omega,ownn⟩
          · exact old i mem
      · obtain ⟨j,jn,k,kn,par,infer⟩ := res
        have jl := live_closed rules live (show Edge P n j by simp [Edge,par])
        have kl := live_closed rules live (show Edge P n k by simp [Edge,par])
        exact ⟨W,C n::L,S,.res log (haveLine j jn jl) (haveLine k kn kl) infer,sz,paid,old,out⟩
    · refine ⟨W,L,S,log,by omega,paid,old,?_⟩
      intro j small jl
      have ne : j ≠ n := fun eq => live (eq ▸ jl)
      exact haveLine j (by omega) jl

theorem refutationLog {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (empty : C r = ∅) :
    ∃ W L, Log F W L ∧ (∅ : LinClause V) ∈ L ∧ L.length ≤ r+1 ∧ W.length ≤ (WithArity P r 1).card := by
  classical
  obtain ⟨W,L,S,log,len,paid,own,mem⟩ := livePrefix rules (r+1) le_rfl
  exact ⟨W,L,log,empty ▸ mem r (by omega) ((live_iff rules).2 .refl),len,
    paid.trans_le (Finset.card_le_card (fun i hi => (own i hi).2))⟩
end PEqualNP.Outside.PhpLiveLog
