import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_151.Restriction
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

inductive Query (Q : Set (Clause V)) : Clause V → Nat → Prop where
  | done {C A} (h : A ∈ Q) (sub : A ⊆ C) : Query Q C 0
  | split {C i j} (v : V) (l : Query Q (insert (v,true) C) i)
      (r : Query Q (insert (v,false) C) j) : Query Q C (i+j+1)


theorem discard {Q : Set (Clause V)} {H C n} (t : Query (insert H Q) C n)
    (v : V) (b : Bool) (hit : (v,b) ∈ H) (agree : (v,b) ∉ C) :
    ∃ m ≤ n, Query Q (insert (v,!b) C) m := by
  induction t with
  | @done C A h sub =>
    rcases h with h | h
    · subst A
      exact (agree (sub hit)).elim
    · exact ⟨0,by omega, .done h (fun _ hx => Finset.mem_insert_of_mem (sub hx))⟩
  | @split C i j u l r il ir =>
    by_cases same : u = v
    · subst u
      cases b with
      | false =>
        obtain ⟨m,hm,q⟩ := il (by simpa using agree)
        exact ⟨m,by omega,by simpa using q⟩
      | true =>
        obtain ⟨m,hm,q⟩ := ir (by simpa using agree)
        exact ⟨m,by omega,by simpa using q⟩
    · have h0 : (v,b) ∉ insert (u,true) C := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => same (congrArg Prod.fst h).symm, agree⟩
      have h1 : (v,b) ∉ insert (u,false) C := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => same (congrArg Prod.fst h).symm, agree⟩
      obtain ⟨m,hm,x⟩ := il h0
      obtain ⟨k,hk,y⟩ := ir h1
      refine ⟨m+k+1,by omega,Query.split u ?_ ?_⟩
      · simpa only [Finset.insert_comm (v,!b) (u,true)] using x
      · simpa only [Finset.insert_comm (v,!b) (u,false)] using y

theorem cost_bound {I : Type} [Fintype I] (weight fee keep : I → Nat) (flow : I → I → Nat)
    (rows : ∀ i, weight i ≤ fee i + ∑ j, flow i j * weight j)
    (cols : ∀ j, keep j + ∑ i, flow i j ≤ 1) :
    ∑ j, keep j * weight j ≤ ∑ i, fee i := by
  have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rows i)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => flow i j * weight j)] at r
  have bound : ∑ j, (keep j + ∑ i, flow i j) * weight j ≤ ∑ j, weight j := by
    apply Finset.sum_le_sum
    intro j _
    simpa using Nat.mul_le_mul_right (weight j) (cols j)
  simp only [Nat.add_mul, Finset.sum_mul, Finset.sum_add_distrib] at bound
  omega
end PEqualNP.Outside.L_pcx_151.Restriction
