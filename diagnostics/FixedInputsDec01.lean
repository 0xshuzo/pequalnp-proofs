import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_fixed_inputs
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Clause := LinClause V

/-- Only binary resolutions and semantic weakenings follow the fixed block of axioms. -/
inductive After (A : List (LinClause V)) : List (LinClause V) → Prop
  | start : After A []
  | res {pi C D R} : After A pi → C∈pi++A → D∈pi++A →
      IsLinResolvent C D R → After A (R::pi)
  | weak {pi C D} : After A pi → C∈pi++A →
      (∀ a, LinClauseSat a C → LinClauseSat a D) → After A (D::pi)

def body (A pi : List (LinClause V)) : List (LinClause V) :=
  pi.filter (fun C => decide (C∉A))

theorem available (A : List (LinClause V)) {pi : List (LinClause V)} {c} (m : c∈pi) :
    c∈body A pi++A := by
  by_cases h : c∈A
  · exact List.mem_append.mpr (Or.inr h)
  · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨m,by simpa using h⟩))

theorem normalize {F : Set (LinClause V)} {A pi : List (LinClause V)}
    (cover : ∀ c∈F, c∈A) (d : IsLinDerivation F pi) : After A (body A pi) := by
  induction d with
  | nil => exact .start
  | ax prev h ih => simpa [body,cover _ h] using ih
  | @weak pi C D prev m w ih =>
    by_cases h : D∈A
    · simpa [body,h] using ih
    · simpa [body,h] using After.weak ih (available A m) w
  | @res pi C D R prev l r hr ih =>
    by_cases h : R∈A
    · simpa [body,h] using ih
    · simpa [body,h] using After.res ih (available A l) (available A r) hr

theorem to_deriv {F : Set (LinClause V)} {A pi : List (LinClause V)}
    (base : IsLinDerivation F A) (d : After A pi) : IsLinDerivation F (pi++A) := by
  induction d with
  | start => exact base
  | res _ l r h ih => exact .res ih l r h
  | weak _ m w ih => exact .weak ih m w

theorem partition_length (A pi : List (LinClause V)) :
    (body A pi).length+(pi.filter (fun c => decide (c∈A))).length=pi.length := by
  induction pi with
  | nil => rfl
  | cons c pi ih =>
    by_cases hc : c∈A <;> simp [body,hc] at ih ⊢ <;> omega

theorem card_le_length (xs : List (LinClause V)) : xs.toFinset.card ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.toFinset_cons,List.length_cons]
    exact (Finset.card_insert_le c cs.toFinset).trans (by omega)

theorem normalized_length (A pi : List (LinClause V)) (nd : A.Nodup)
    (mandatory : ∀ c∈A, c∈pi) : (body A pi).length+A.length≤pi.length := by
  let used := pi.filter (fun c => decide (c∈A))
  have sub : A.toFinset⊆used.toFinset := by
    intro c mc
    have ca := List.mem_toFinset.mp mc
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mandatory c ca,by simpa using ca⟩)
  have size := (Finset.card_le_card sub).trans (card_le_length used)
  rw [List.toFinset_card_of_nodup nd] at size
  have eq := partition_length A pi
  dsimp [used] at size
  omega

theorem stop {A pi : List (LinClause V)} (d : After A pi) :
    (∅ : LinClause V)∈pi → ∃ t, After A ((∅ : LinClause V)::t) ∧ t.length+1≤pi.length := by
  induction d with
  | start => simp
  | @weak pi C D prev m w ih =>
    intro head
    rcases List.mem_cons.mp head with same | tail
    · subst D;exact ⟨pi,.weak prev m w,by simp⟩
    · obtain ⟨t,h,l⟩ := ih tail
      exact ⟨t,h,by simp only [List.length_cons];omega⟩
  | @res pi C D R prev l r hr ih =>
    intro head
    rcases List.mem_cons.mp head with same | tail
    · subst R;exact ⟨pi,.res prev l r hr,by simp⟩
    · obtain ⟨t,h,b⟩ := ih tail
      exact ⟨t,h,by simp only [List.length_cons];omega⟩

theorem fill {A t : List (LinClause V)} (d : After A ((∅ : LinClause V)::t)) (k : ℕ) :
    ∃ tail, After A ((∅ : LinClause V)::tail) ∧ tail.length=t.length+k := by
  induction k with
  | zero => exact ⟨t,d,by omega⟩
  | succ k ih =>
    obtain ⟨tail,prev,eq⟩ := ih
    refine ⟨∅::tail,.weak prev (List.mem_append.mpr (Or.inl List.mem_cons_self)) (fun _ h => h),?_⟩
    simp only [List.length_cons];omega

/-- Every length-capped refutation with mandatory inputs gives a precisely sized search witness. -/
theorem fixed_search_witness {F : Set (LinClause V)} {A pi : List (LinClause V)} {limit : ℕ}
    (nd : A.Nodup) (cover : ∀ c∈F, c∈A) (mandatory : ∀ c∈A, c∈pi)
    (rawNonempty : (∅ : LinClause V)∉A) (d : IsLinDerivation F pi)
    (root : (∅ : LinClause V)∈pi) (cap : pi.length≤A.length+limit) :
    ∃ tail, After A ((∅ : LinClause V)::tail) ∧ tail.length+1=limit := by
  have inBody : (∅ : LinClause V)∈body A pi :=
    List.mem_filter.mpr ⟨root,by simpa using rawNonempty⟩
  obtain ⟨t,ds,h⟩ := stop (normalize cover d) inBody
  have n := normalized_length A pi nd mandatory
  obtain ⟨u,du,len⟩ := fill ds (limit-(t.length+1))
  exact ⟨u,du,by omega⟩
end PEqualNP.Outside.L_pcx_134_fixed_inputs
