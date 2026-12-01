import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_134_Flow
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
inductive Rule (F : Set (LinClause V)) (pi : List (LinClause V)) (i : Fin pi.length) : Type
  | ax (inFormula : pi.get i ∈ F)
  | res (j k : Fin pi.length) (hj : i < j) (hk : i < k)
      (valid : IsLinResolvent (pi.get j) (pi.get k) (pi.get i))
  | weak (j : Fin pi.length) (hj : i < j)
      (valid : ∀ a, LinClauseSat a (pi.get j) → LinClauseSat a (pi.get i))

def Rule.parents {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i : Fin pi.length} : Rule F pi i → List (Fin pi.length)
  | .ax _ => []
  | .res j k _ _ _ => [j, k]
  | .weak j _ _ => [j]

theorem Rule.lt_of_mem_parents {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i j : Fin pi.length} (r : Rule F pi i) (h : j ∈ r.parents) : i < j := by
  cases r with
  | ax _ => simp [parents] at h
  | res a b ha hb _ =>
    simp [parents] at h
    rcases h with rfl | rfl <;> assumption
  | weak a ha _ =>
    simp only [parents, List.mem_singleton] at h
    simpa [h] using ha

def Rule.cons {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i : Fin pi.length} (C : LinClause V) (r : Rule F pi i) :
    Rule F (C :: pi) i.succ := by
  cases r with
  | ax h => exact .ax (by simpa using h)
  | res j k hj hk h =>
    exact .res j.succ k.succ (by simpa using hj) (by simpa using hk) (by simpa using h)
  | weak j hj h =>
    exact .weak j.succ (by simpa using hj) (by simpa using h)

theorem line_rules {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) : ∀ i, Nonempty (Rule F pi i) := by
  classical
  induction deriv with
  | nil => intro i; exact Fin.elim0 i
  | @ax pi C deriv hC ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨.ax (by simpa using hC)⟩
    · exact ⟨(Classical.choice (ih j)).cons C⟩
  | @res pi C D R deriv hC hD hr ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hC
      obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hD
      let j' : Fin pi.length := ⟨j, hj⟩
      let k' : Fin pi.length := ⟨k, hk⟩
      refine ⟨.res j'.succ k'.succ (Fin.succ_pos _) (Fin.succ_pos _) ?_⟩
      change IsLinResolvent (pi.get j') (pi.get k') R
      rwa [show pi.get j' = C from ej, show pi.get k' = D from ek]
    · exact ⟨(Classical.choice (ih j)).cons R⟩
  | @weak pi C D deriv hC hw ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hC
      let j' : Fin pi.length := ⟨j, hj⟩
      refine ⟨.weak j'.succ (Fin.succ_pos _) ?_⟩
      change ∀ a, LinClauseSat a (pi.get j') → LinClauseSat a D
      rwa [show pi.get j' = C from ej]
    · exact ⟨(Classical.choice (ih j)).cons D⟩

noncomputable def choose_rules {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) (i : Fin pi.length) : Rule F pi i :=
  Classical.choice (line_rules deriv i)

def Tagged (bad : Finset V → Prop) (C : LinClause V) := ∃ e ∈ C, bad e.1

theorem inherited {bad : Finset V → Prop} {C D R : LinClause V}
    (h : IsLinResolvent C D R) (t : Tagged bad R) : Tagged bad C ∨ Tagged bad D := by
  obtain ⟨f,_,_,rfl⟩ := h
  obtain ⟨e,he,b⟩ := t
  rcases Finset.mem_union.mp he with l | r
  · exact Or.inl ⟨e, (Finset.mem_erase.mp l).2,b⟩
  · exact Or.inr ⟨e, (Finset.mem_erase.mp r).2,b⟩

noncomputable section
open Classical
variable {F : Set (LinClause V)} {pi : List (LinClause V)}
variable (rules : ∀ i, Rule F pi i) (bad : Finset V → Prop)
def token (i : Fin pi.length) : Nat := if Tagged bad pi[i.val] then 1 else 0
def incoming (i : Fin pi.length) := (((rules i).parents).map (token bad)).sum
def merger (i : Fin pi.length) := if incoming rules bad i=2 then 1 else 0
def born (i : Fin pi.length) := if incoming rules bad i=0 ∧ token bad i=1 then 1 else 0
def lost (i : Fin pi.length) := if 0 < incoming rules bad i ∧ token bad i=0 then 1 else 0
def uses (i : Fin pi.length) := ∑ j : Fin pi.length, ((rules j).parents).count i

theorem numeric {input output : Nat} (hi : input ≤ 2) (ho : output ≤ 1) :
    (if input=2 then 1 else 0) + (if 0 < input ∧ output=0 then 1 else 0) + output =
      input + (if input=0 ∧ output=1 then 1 else 0) := by
  interval_cases input <;> interval_cases output <;> decide

theorem atLine (i : Fin pi.length) :
    merger rules bad i + lost rules bad i + token bad i = incoming rules bad i + born rules bad i := by
  apply numeric
  · unfold incoming
    cases rules i <;> simp [Rule.parents,token] <;> split_ifs <;> omega
  · unfold token
    split <;> omega

theorem weighted_count {α : Type} [Fintype α] [DecidableEq α] (l : List α) (m : α → ℕ) :
    (l.map m).sum = ∑ v, l.count v * m v := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Nat.add_mul, Finset.sum_add_distrib, ih, ite_mul, Nat.add_comm]

theorem conservation :
    (∑ i,merger rules bad i) + (∑ i,lost rules bad i) + (∑ i,token (pi:=pi) bad i) =
      (∑ i,uses rules i * token bad i) + (∑ i,born rules bad i) := by
  have flow : (∑ i,incoming rules bad i) = ∑ i,uses rules i * token bad i := by
    simp only [incoming,weighted_count,uses,Finset.sum_mul]
    rw [Finset.sum_comm]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin pi.length))) rfl (fun i _ => atLine rules bad i)
  simpa only [Finset.sum_add_distrib,flow] using h

theorem onlyWeak (clean : ∀ C∈F, ¬Tagged bad C) (i : Fin pi.length) :
    born rules bad i ≤ (if ((rules i).parents).length=1 then 1 else 0) := by
  cases h : rules i with
  | ax hax =>
    have t : ¬Tagged bad pi[i.val] := clean _ hax
    simp [born,token,t,incoming,h,Rule.parents]
  | weak j _ _ =>
    simp [born,h,Rule.parents] <;> split_ifs <;> omega
  | res j k _ _ valid =>
    by_cases c : Tagged bad pi[i.val]
    · rcases inherited valid c with p | p
      · have pj : Tagged bad pi[j.val] := p
        simp [born,incoming,token,h,Rule.parents,c,pj]
      · have pk : Tagged bad pi[k.val] := p
        simp [born,incoming,token,h,Rule.parents,c,pk]
    · simp [born,token,c,h,Rule.parents]

theorem pivotCostsMerge {i j k : Fin pi.length} {f : Finset V}
    (shape : (rules i).parents=[j,k]) (fb : bad f)
    (l : (f,false)∈pi.get j) (r : (f,true)∈pi.get k) : merger rules bad i=1 := by
  have t : Tagged bad pi[j.val] := ⟨(f,false),l,fb⟩
  have u : Tagged bad pi[k.val] := ⟨(f,true),r,fb⟩
  simp [merger,incoming,shape,token,t,u]

theorem foreignBudget (clean : ∀ C∈F, ¬Tagged bad C) :
    (∑ i,merger rules bad i) + (∑ i,lost rules bad i) ≤
      (∑ i, if ((rules i).parents).length=1 then 1 else 0) +
      (∑ i,(uses rules i-1) * token bad i) := by
  have one (i : Fin pi.length) :
      uses rules i * token bad i ≤ token bad i + (uses rules i-1)*token bad i := by
    have le : uses rules i ≤ 1+(uses rules i-1) := by omega
    simpa [Nat.add_mul] using Nat.mul_le_mul_right (token bad i) le
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  rw [Finset.sum_add_distrib] at a
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => onlyWeak rules bad clean i)
  have c := conservation rules bad
  omega

end
end PEqualNP.Outside.L_pcx_134_Flow
