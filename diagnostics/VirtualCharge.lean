import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121.VirtualCharge
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Clause (V : Type) := LinClause V

def virtual (i : V) (C : Clause V) : Prop :=
  ∃ q ∈ C, decide (q.1 = {i}) = q.2

theorem virtual_res {C D R : Clause V} (step : IsLinResolvent C D R)
    {i : V} (hc : virtual i C) (hd : virtual i D) : virtual i R := by
  obtain ⟨f,_,_,rfl⟩ := step
  obtain ⟨q,hq,sq⟩ := hc
  obtain ⟨t,ht,st⟩ := hd
  by_cases a : q=(f,false)
  · by_cases b : t=(f,true)
    · subst q; subst t
      have no : false=true := sq.symm.trans st
      contradiction
    · exact ⟨t,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨b,ht⟩),st⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨a,hq⟩),sq⟩

theorem real_res {C D R : Clause V} {x : V → Bool} (step : IsLinResolvent C D R)
    (hc : LinClauseSat x C) (hd : LinClauseSat x D) : LinClauseSat x R := by
  obtain ⟨f,_,_,rfl⟩ := step
  obtain ⟨q,hq,sq⟩ := hc
  obtain ⟨t,ht,st⟩ := hd
  by_cases a : q=(f,false)
  · by_cases b : t=(f,true)
    · subst q; subst t
      have no : false=true := sq.mp (st.mpr rfl)
      contradiction
    · exact ⟨t,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨b,ht⟩),st⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨a,hq⟩),sq⟩

theorem sound {F : Set (Clause V)} {x : V → Bool} {t : List (Clause V)}
    (ax : ∀ c ∈ F,LinClauseSat x c) (d : IsLinDerivation F t) :
    ∀ c ∈ t, LinClauseSat x c := by
  induction d with
  | nil => simp
  | ax old hc ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|e
    · exact ax _ hc
    · exact ih _ e
  | weak old parent w ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|e
    · exact w x (ih _ parent)
    · exact ih _ e
  | res old a b step ih =>
    intro c h; rcases List.mem_cons.mp h with rfl|e
    · exact real_res step (ih _ a) (ih _ b)
    · exact ih _ e

noncomputable def bad (c : Clause V) : Finset V := by
  classical
  exact Finset.univ.filter fun i => ¬virtual i c

theorem small {c : Clause V} (z : LinClauseSat (fun _ => false) c) : (bad c).card ≤ 1 := by
  classical
  obtain ⟨q,hq,sq⟩ := z
  have neg : q.2=false := by
    rcases q with ⟨f,b⟩
    cases b
    · rfl
    · exfalso
      have ho := sq.mpr rfl
      simpa using ho
  have must (i : V) (hi : i ∈ bad c) : q.1={i} := by
    have no : ¬virtual i c := (Finset.mem_filter.mp hi).2
    by_contra h
    exact no ⟨q,hq,by simp [h,neg]⟩
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact Finset.singleton_inj.mp ((must i hi).symm.trans (must j hj))

noncomputable def failed : List (Clause V) → Finset V
  | [] => ∅
  | c::t => bad c ∪ failed t

theorem failed_iff (i : V) (t : List (Clause V)) :
    i∈failed t ↔ ∃ c ∈ t, ¬virtual i c := by
  classical
  induction t with
  | nil => simp [failed]
  | cons c t ih => simp [failed,bad,ih]

def forcedWeak (F : Set (Clause V)) (c : Clause V) (t : List (Clause V)) : Prop :=
  c∉F ∧ ¬∃ a ∈ t,∃ b ∈ t, IsLinResolvent a b c

noncomputable def fee (F : Set (Clause V)) (c : Clause V) (t : List (Clause V)) : Nat := by
  classical
  exact if forcedWeak F c t then 1 else 0

noncomputable def forcedCount (F : Set (Clause V)) : List (Clause V) → Nat
  | [] => 0
  | c::t => fee F c t + forcedCount F t

theorem charge {F : Set (Clause V)} (ok : ∀ c∈F,∀ i,virtual i c)
    {t : List (Clause V)} (zero : ∀ c∈t,LinClauseSat (fun _ => false) c) :
    (failed t).card ≤ forcedCount F t := by
  classical
  induction t with
  | nil => simp [failed,forcedCount]
  | cons c t ih =>
    have prev := ih (fun a ha => zero a (List.mem_cons_of_mem _ ha))
    rw [failed,forcedCount]
    by_cases sub : bad c ⊆ failed t
    · rw [Finset.union_eq_right.mpr sub]
      omega
    · obtain ⟨i,hi,early⟩ := Finset.not_subset.mp sub
      have no : ¬virtual i c := (Finset.mem_filter.mp hi).2
      have earlier (a : Clause V) (ha : a∈t) : virtual i a := by
        by_contra v
        exact early ((failed_iff i t).2 ⟨a,ha,v⟩)
      have force : forcedWeak F c t := by
        refine ⟨fun h => no (ok _ h i),?_⟩
        rintro ⟨a,ha,b,hb,h⟩
        exact no (virtual_res h (earlier _ ha) (earlier _ hb))
      simp only [fee,if_pos force]
      have one := small (zero c (List.mem_cons_self ..))
      have total := Finset.card_union_le (bad c) (failed t)
      omega

abbrev Cell := Fin 4 × Fin 3
def total (h : Fin 3) : Finset Cell := {(0,h),(1,h),(2,h),(3,h)}
def guard (u : Cell) : Clause Cell := {({u},false),(total u.2,true)}
def collisions : Set (Clause Cell) :=
  {c | ∃ i j : Fin 4, ∃ h : Fin 3, i≠j ∧ c={({(i,h)},false),({(j,h)},false)}}

theorem collision_ok (c : Clause Cell) (hc : c∈collisions) (u : Cell) : virtual u c := by
  rcases hc with ⟨i,j,h,ne,rfl⟩
  by_cases k : (i,h)=u
  · have off : (j,h)≠u := by intro e; exact ne (congrArg Prod.fst (k.trans e.symm))
    exact ⟨({(j,h)},false),by simp,by simp [off]⟩
  · exact ⟨({(i,h)},false),by simp,by simp [k]⟩

theorem collision_zero (c : Clause Cell) (hc : c∈collisions) : LinClauseSat (fun _ => false) c := by
  rcases hc with ⟨i,j,h,ne,rfl⟩
  exact ⟨({(i,h)},false),by simp,by simp [LinEqSat]⟩

theorem not_guard (u : Cell) : ¬virtual u (guard u) := by
  have n : total u.2≠{u} := by
    have yes : ∀ v : Cell, total v.2≠{v} := by decide
    exact yes u
  simp [virtual,guard,n]

/-- Every distinct occupancy guard produced using only collision axioms forces its own
physical weakening. Arbitrary twelve-input parity forms and shared ancestors are allowed. -/
theorem guards_force {t : List (Clause Cell)} (proof : IsLinDerivation collisions t)
    (S : Finset Cell) (contains : ∀ i∈S,guard i∈t) : S.card ≤ forcedCount collisions t := by
  have inc : S ⊆ failed t := by
    intro i hi
    exact (failed_iff i t).mpr ⟨guard i,contains _ hi,not_guard i⟩
  exact (Finset.card_le_card inc).trans (charge collision_ok (sound collision_zero proof))

end PEqualNP.Outside.L_pcx_121.VirtualCharge
