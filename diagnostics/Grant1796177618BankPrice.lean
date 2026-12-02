import Mathlib

namespace Grant1796177618BankPrice

variable {m : Nat}
abbrev Bank (m : Nat) := Nat → Finset (Fin m)
def Count (F : Bank m) (z : Nat) : Prop :=
  ∀ W : Finset Nat, (W.biUnion F).card ≤ z+W.card
def put (F : Bank m) (r : Nat) (s : Finset (Fin m)) : Bank m := fun i => if i=r then s else F i

theorem initial {F : Bank m} (small : ∀ i,(F i).card≤1) : Count F 0 := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add,Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun i _ => small i)

theorem advance {F : Bank m} {z : Nat} (old : Count F z) (r : Nat) (s : Finset (Fin m))
    (d : Nat) (why : s.card≤1 ∨ ∃ P : Finset Nat, P.card≤d+1 ∧ s⊆P.biUnion F) :
    Count (put F r s) (z+d) := by
  intro W
  by_cases hr : r∈W
  · have nz : 1≤W.card := Finset.card_pos.mpr ⟨r,hr⟩
    have reduce : (W.erase r).card = W.card-1 := Finset.card_erase_of_mem hr
    rcases why with small|⟨P,np,sub⟩
    · have h : W.biUnion (put F r s) ⊆ (W.erase r).biUnion F ∪ s := by
        intro x hx
        obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
        by_cases eq : j=r
        · subst j
          exact Finset.mem_union.mpr (Or.inr (by simpa [put] using hx))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
            ⟨j,Finset.mem_erase.mpr ⟨eq,hj⟩,by simpa [put,eq] using hx⟩))
      have hu := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
      have := old (W.erase r)
      omega
    · have h : W.biUnion (put F r s) ⊆ (W.erase r ∪ P).biUnion F := by
        intro x hx
        obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
        by_cases eq : j=r
        · subst j
          obtain ⟨t,ht,xt⟩ := Finset.mem_biUnion.mp (sub (by simpa [put] using hx))
          exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_union_right _ ht,xt⟩
        · exact Finset.mem_biUnion.mpr
            ⟨j,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hj⟩),by simpa [put,eq] using hx⟩
      have := (Finset.card_le_card h).trans (old _)
      have := Finset.card_union_le (W.erase r) P
      omega
  · have eq : W.biUnion (put F r s)=W.biUnion F := by
      apply Finset.biUnion_congr rfl
      intro i hi
      have ne : i≠r := fun e => hr (e ▸ hi)
      simp [put,ne]
    rw [eq]
    have := old W
    omega

/-- Each observation gives the set of positive singleton wires and the output on one
negative board. An AND can pass its support through one cold operand at zero cost. -/
abbrev Obs (m : Nat) := Bool × Finset (Fin m)
def cold (v : Obs m) : Finset (Fin m) := if v.1 then ∅ else v.2
def combine (o : Bool) (x y : Obs m) : Obs m :=
  if o then (x.1 || y.1,x.2∪y.2) else (x.1 && y.1,x.2∩y.2)
def price (o : Bool) (v : Obs m) : Nat := if o=true ∧ v.1=false ∧ 2≤v.2.card then 1 else 0

theorem localStep (o : Bool) (F : Nat → Obs m) (a b : Nat) :
    let w := combine o (F a) (F b)
    (cold w).card≤1 ∨ ∃ P : Finset Nat, P.card≤price o w+1 ∧ cold w ⊆ P.biUnion (fun i => cold (F i)) := by
  dsimp only
  by_cases small : (cold (combine o (F a) (F b))).card≤1
  · exact Or.inl small
  right
  have cc : (combine o (F a) (F b)).1=false := by
    cases h : (combine o (F a) (F b)).1
    · rfl
    · simp [cold,h] at small
  have nb : 2≤(combine o (F a) (F b)).2.card := by
    simp [cold,cc] at small
    omega
  cases o with
  | false =>
    by_cases ca : (F a).1=true
    · have cb : (F b).1=false := by simpa [combine,ca] using cc
      refine ⟨{b},by simp [price],?_⟩
      simpa [combine,cold,ca,cb] using (Finset.inter_subset_right : (F a).2∩(F b).2 ⊆ (F b).2)
    · have ca' : (F a).1=false := by cases h : (F a).1 <;> simp_all
      refine ⟨{a},by simp [price],?_⟩
      simpa [combine,cold,ca'] using (Finset.inter_subset_left : (F a).2∩(F b).2 ⊆ (F a).2)
  | true =>
    have bits : (F a).1=false ∧ (F b).1=false := by simpa [combine] using cc
    have two : ({a,b} : Finset Nat).card ≤ 2 := by
      simpa using (Finset.card_insert_le (a:=a) (s:=({b} : Finset Nat)))
    refine ⟨{a,b},by simpa [price,cc,nb] using two,?_⟩
    simp [combine,cold,bits.1,bits.2]

theorem gatePrice (o : Bool) (F : Nat → Obs m) (r a b z : Nat)
    (prior : Count (fun i => cold (F i)) z) :
    let w := combine o (F a) (F b)
    Count (put (fun i => cold (F i)) r (cold w)) (z+price o w) :=
  advance prior r _ _ (localStep o F a b)

/-- A wide cold singleton support belongs to at most one coatom row in a square-free matrix. -/
theorem oneRow {R : Type*} [DecidableEq R] (N : R → Finset (Fin m))
    (sq : ∀ r s, r≠s → (N r ∩ N s).card≤1) (S : Finset (Fin m)) (wide : 2≤S.card)
    (rows : Finset R) (valid : ∀ r∈rows, S⊆N r) : rows.card≤1 := by
  apply Finset.card_le_one.mpr
  intro r hr s hs
  by_contra diff
  have sub : S⊆N r ∩ N s := fun x hx => Finset.mem_inter.mpr ⟨valid r hr hx,valid s hs hx⟩
  have := (Finset.card_le_card sub).trans (sq r s diff)
  omega

end Grant1796177618BankPrice
