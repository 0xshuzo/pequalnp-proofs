import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17685
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev J := Fin 3
def point (t : I) (i : J) : I := t + ![0,1,4] i
def line (t : I) (j : J) : I := t + ![1,4,0] j
def diagonal (t : I) (i : J) : I × I := (point t i,line t i)
def val (C : Circuit) (a : Nat) (p l : I) : Bool :=
  PEqualNP.LowMerge.wireVal C (incidenceInput {p} {l}) a
def leaks (C : Circuit) (a : Nat) : Finset (I × I) :=
  Finset.univ.filter fun r => r.1 ∉ singerLines3 r.2 ∧ val C a r.1 r.2 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shape : ∀ t : I, ∀ i j : J, point t i ∈ singerLines3 (line t j) ↔ i≠j := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separate : ∀ t u : I, ∀ i j : J, diagonal t i = diagonal u j → t=u := by decide +kernel

theorem cleanCrown (C : Circuit) (a : Nat)
    (small : (leaks C a).card≤12)
    (good : RightOnIncidentPairs singerLines3 (⟨C.gates,a⟩ : Circuit)) :
    ∃ t : I, ∀ i j : J, val C a (point t i) (line t j) = decide (i≠j) := by
  classical
  have clean : ∃ t : I, ∀ i : J, diagonal t i ∉ leaks C a := by
    by_contra! bad
    choose idx hi using bad
    let f (t : I) := diagonal t (idx t)
    have inj : Function.Injective f := fun t u eq => separate t u _ _ eq
    have bound := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=leaks C a) f
      (fun i _ => hi i) inj.injOn
    simp only [Finset.card_univ,Fintype.card_fin] at bound
    omega
  obtain ⟨t,ht⟩ := clean
  refine ⟨t,fun i j => ?_⟩
  by_cases eq : i=j
  · subst j
    simp only [ne_eq,not_true_eq_false,decide_false]
    cases hv : val C a (point t i) (line t i) with
    | false => rfl
    | true =>
      exact False.elim (ht i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun h => ((shape t i i).mp h) rfl,hv⟩))
  · simp only [decide_eq_true eq]
    exact good _ _ ((shape t i j).mpr eq)
end PEqualNP.Outside.L_meta_17685
