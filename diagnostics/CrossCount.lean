import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.CrossCount
open PEqualNP.ProofComplexity
variable {V J : Type} [DecidableEq V] [DecidableEq J]
abbrev X (V : Type) := V → Bool
def par (a : X V) (f : Finset V) := decide (Odd (f.filter (fun v => a v=true)).card)
def zero : X V := fun _ => false
@[simp] theorem par_zero (f : Finset V) : par zero f=false := by simp [par,zero]
abbrev Tickets (J V : Type) := Finset (J × Finset V)
def Good (A : J → LinClause V) (T : Tickets J V) (D : LinClause V) (g : X V → J) :=
  (∀ x, ¬LinClauseSat x D → ¬LinClauseSat x (A (g x))) ∧
  ∀ x, g x≠g zero → ∃ f, (g x,f)∈T ∧ par x f=true
def Ready (A : J → LinClause V) (T : Tickets J V) (pi : List (LinClause V)) :=
  ∀ D∈pi, ∃ g, Good A T D g
noncomputable def charge (A : J → LinClause V) (pi : List (LinClause V)) : Nat := by
  classical exact (pi.filter (fun D => decide (D ∉ Set.range A))).length

theorem good_input (A : J → LinClause V) (T : Tickets J V) (j : J) :
    Good A T (A j) (fun _ => j) := ⟨fun _ h => h, fun _ h => (h rfl).elim⟩
theorem cons_ready {A : J → LinClause V} {T : Tickets J V} {pi : List (LinClause V)} {D : LinClause V}
    (old : Ready A T pi) {g : X V → J} (fresh : Good A T D g) : Ready A T (D::pi) := by
  intro R h; rcases List.mem_cons.mp h with rfl | h
  · exact ⟨g,fresh⟩
  · exact old _ h
theorem old_input {A : J → LinClause V} {pi : List (LinClause V)} {D : LinClause V} (hD : D ∈ Set.range A)
    (ih : ∃ T, T.card≤charge A pi ∧ Ready A T pi) :
    ∃ T, T.card≤charge A (D::pi) ∧ Ready A T (D::pi) := by
  classical
  obtain ⟨T,small,ready⟩:=ih
  obtain ⟨j,rfl⟩:=hD
  exact ⟨T,by simpa [charge] using small,cons_ready ready (good_input _ _ _)⟩

theorem res_side {C D R : LinClause V} (hr : IsLinResolvent C D R) (x : X V) (bad : ¬LinClauseSat x R) :
    if par x (Classical.choose hr) then ¬LinClauseSat x C else ¬LinClauseSat x D := by
  let f:=Classical.choose hr
  obtain ⟨_,_,he⟩:=Classical.choose_spec hr
  change if par x f then ¬LinClauseSat x C else ¬LinClauseSat x D
  by_cases odd : Odd (f.filter (fun v=>x v=true)).card
  · simp [par,odd]
    rintro ⟨q,hq,hs⟩
    apply bad; refine ⟨q,?_,hs⟩; rw [he]
    apply Finset.mem_union_left _; apply Finset.mem_erase.mpr
    refine ⟨?_,hq⟩; rintro rfl; exact Bool.noConfusion (hs.1 odd)
  · simp [par,odd]
    rintro ⟨q,hq,hs⟩
    apply bad; refine ⟨q,?_,hs⟩; rw [he]
    apply Finset.mem_union_right _; apply Finset.mem_erase.mpr
    refine ⟨?_,hq⟩; rintro rfl; exact odd (hs.2 rfl)

theorem encode (A : J → LinClause V) {pi : List (LinClause V)} (h : IsLinDerivation (Set.range A) pi) :
    ∃ T : Tickets J V, T.card≤charge A pi ∧ Ready A T pi := by
  classical
  induction h with
  | nil => exact ⟨∅,by simp,by simp [Ready]⟩
  | ax _ hD ih => exact old_input hD ih
  | @weak pi C D _ hC hw ih =>
    by_cases isAx : D ∈Set.range A
    · exact old_input isAx ih
    obtain ⟨T,hT,rd⟩:=ih
    obtain ⟨g,hg,gt⟩:=rd C hC
    refine ⟨T,?_,cons_ready rd (g:=g) ⟨fun x b => hg x (fun yes => b (hw x yes)),gt⟩⟩
    simpa [charge,isAx] using (Nat.le_succ_of_le hT)
  | @res pi C D R _ hC hD hr ih =>
    by_cases isAx : R ∈Set.range A
    · exact old_input isAx ih
    obtain ⟨T,hT,rd⟩:=ih
    obtain ⟨left,correctL,crossL⟩:=rd C hC
    obtain ⟨right,correctR,crossR⟩:=rd D hD
    let f:=Classical.choose hr
    let g (x : X V) := if par x f then left x else right x
    let U:=insert (left zero,f) T
    have sub : T⊆U := Finset.subset_insert _ _
    have base : g zero=right zero := by simp [g]
    have older : Ready A U pi := by
      intro B hB; obtain ⟨old,c,t⟩:=rd B hB
      refine ⟨old,c,?_⟩
      intro x d; obtain ⟨k,hk,hv⟩:=t x d
      exact ⟨k,sub hk,hv⟩
    refine ⟨U,?_,cons_ready older (g:=g) ⟨?_,?_⟩⟩
    · have cap:=Finset.card_insert_le (left zero,f) T
      have nxt : charge A (R::pi) = charge A pi + 1 := by simp [charge,isAx]
      dsimp [U]; omega
    · intro x b; have side:=res_side hr x b
      change (if par x f then ¬LinClauseSat x C else ¬LinClauseSat x D) at side
      cases hv : par x f with
      | false => exact (by simpa [g,hv] using correctR x (by simpa [hv] using side))
      | true => exact (by simpa [g,hv] using correctL x (by simpa [hv] using side))
    · intro x different
      cases hv : par x f with
      | false =>
        have neq : right x≠right zero := by simpa [g,hv] using different
        obtain ⟨k,hk,v⟩:=crossR _ neq
        exact ⟨k,by simpa [g,hv] using sub hk,v⟩
      | true =>
        by_cases eq : left x=left zero
        · exact ⟨f,by simp [U,g,hv,eq],hv⟩
        · obtain ⟨k,hk,v⟩:=crossL _ eq
          exact ⟨k,by simpa [g,hv] using sub hk,v⟩

theorem count (A : J → LinClause V) [Fintype J] [Nonempty J] (w : J → Fin 3 → X V)
    (forces : ∀ c r j, ¬LinClauseSat (w c r) (A j) → j=c)
    (even : ∀ c (f : Finset V), ∃ r, par (w c r) f=false)
    {pi : List (LinClause V)} (proof : IsLinRefutation (Set.range A) pi) :
    2 * (Fintype.card J - 1) ≤ charge A pi := by
  classical
  obtain ⟨der,mem⟩:=proof
  obtain ⟨T,small,rd⟩:=encode A der
  obtain ⟨g,cor,cross⟩:=rd ∅ mem
  have val (c : J) (r : Fin 3) : g (w c r)=c :=
    forces c r _ (cor _ (by simp [LinClauseSat]))
  let K := (Finset.univ : Finset J).erase (g zero)
  let B (c : J) := T.filter (fun t=>t.1=c)
  have fibers (c : J) (hc : c∈K) : 2≤(B c).card := by
    have ne := (Finset.mem_erase.mp hc).1
    have enter (r : Fin 3) : ∃ f, (c,f)∈T ∧ par (w c r) f=true := by
      simpa only [val] using cross (w c r) (by rw [val]; exact ne)
    obtain ⟨f,hf,_⟩:=enter 0
    obtain ⟨r,off⟩:=even c f
    obtain ⟨k,hk,on⟩:=enter r
    have neq : f≠k := by rintro rfl; rw [off] at on; contradiction
    have sub : ({(c,f),(c,k)} : Finset (J × Finset V)) ⊆ B c := by
      intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨hf,rfl⟩
      · exact Finset.mem_filter.mpr ⟨hk,rfl⟩
    simpa [neq] using Finset.card_le_card sub
  have all : (∑ c : J,(B c).card) = T.card :=
    (Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=T) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have low := Finset.sum_le_sum fibers
  have more : (∑ c∈K,(B c).card) ≤ ∑ c : J,(B c).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have ksize : K.card=Fintype.card J-1 := by simp [K]
  have twice : 2*K.card ≤ ∑ c∈K,(B c).card := by simpa [Nat.mul_comm] using low
  omega
end PEqualNP.Outside.L_pcx_134_aux.CrossCount
