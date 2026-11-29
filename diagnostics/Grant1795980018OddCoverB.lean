import PEqualNP.Outside.L_meta_6369
namespace PEqualNP.Outside.L_meta_9792.FoldRead
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.ReadK
set_option maxRecDepth 32768
set_option maxHeartbeats 0
abbrev V := Fin 21
def edges : List (Nat × Nat) := [(0, 10), (0, 14), (0, 20), (1, 10), (1, 11), (1, 15), (2, 11), (2, 12), (2, 16), (3, 10), (3, 12), (3, 13), (3, 17), (4, 11), (4, 13), (4, 14), (4, 18), (5, 12), (5, 14), (5, 15), (5, 19), (6, 13), (6, 15), (6, 16), (6, 20), (7, 15), (7, 17), (7, 18), (8, 10), (8, 16), (8, 18), (8, 19), (9, 11), (9, 17), (9, 19), (9, 20), (10, 12), (10, 18), (10, 20), (11, 13), (11, 19), (14, 15), (15, 16), (15, 17)]
def rel (a b : V) := (a.val,b.val) ∈ edges ∨ (b.val,a.val) ∈ edges
instance (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance
def G : SimpleGraph V where
  Adj := rel
  symm := ⟨fun a b h => Or.symm h⟩
  loopless := by
    have h : ∀ a : V, ¬rel a a := by decide +kernel
    exact ⟨h⟩
instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (rel a b))
theorem c4 : NoFourCycle G := by decide +kernel
theorem edgeCount : G.edgeFinset.card = 44 := by decide +kernel
def U (i : Fin 9) : V := ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List V).getD i.val 0
def W (i : Fin 9) : V := ([11, 12, 13, 14, 15, 16, 17, 18, 19] : List V).getD i.val 0
def tri : Finset V := {0,10,20}
theorem triangle : ∀a∈tri,∀b∈tri,a≠b→G.Adj a b := by decide +kernel
theorem triSize : tri.card=3 := by decide +kernel
private theorem matched : ∀i : Fin 9,G.Adj (U i) (W i) := by decide +kernel
private theorem apart : ∀i j : Fin 9,i≠j → U i≠U j ∧ U i≠W j ∧ W i≠U j ∧ W i≠W j := by decide +kernel
private theorem separate : ∀i : Fin 9,U i∉tri ∧ W i∉tri := by decide +kernel

theorem coverCount (S : Finset V) (cov : ∀a b : V,G.Adj a b → a∈S ∨ b∈S) : 11≤S.card := by
  let pick (i : Fin 9) : V := if U i∈S then U i else W i
  have mem (i : Fin 9) : pick i∈S := by
    by_cases x : U i∈S
    · simpa [pick,x] using x
    · simpa [pick,x] using (cov _ _ (matched i)).resolve_left x
  have out (i : Fin 9) : pick i∉tri := by
    by_cases x : U i∈S
    · simpa [pick,x] using (separate i).1
    · simpa [pick,x] using (separate i).2
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    obtain ⟨a,b,c,d⟩ := apart i j ne
    by_cases x : U i∈S <;> by_cases y : U j∈S <;> simp only [pick,x,y,ite_true,ite_false] at eq
    · exact a eq
    · exact b eq
    · exact c eq
    · exact d eq
  have h9 : 9≤(S \ tri).card := by
    let f (i : Fin 9) : {v // v∈S \ tri} := ⟨pick i,Finset.mem_sdiff.mpr ⟨mem _,out _⟩⟩
    have h := Fintype.card_le_of_injective f (fun _ _ eq=>inj (congrArg Subtype.val eq))
    simpa only [Fintype.card_fin,Fintype.card_coe] using h
  have h1 : (tri \ S).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨at',as'⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨bt,bs⟩ := Finset.mem_sdiff.mp hb
    exact (cov _ _ (triangle _ at' _ bt ne)).elim as' bs
  have h3 := triSize
  have first := Finset.card_sdiff_add_card_inter tri S
  have second := Finset.card_sdiff_add_card_inter S tri
  rw [Finset.inter_comm tri S] at first
  omega

theorem lower (C : Circuit) (ao : IsAO2 21 C) (r : IsReadK 21 C 1)
    (ok : ∀ x : V → Bool, C.eval (List.ofFn x)=true ↔ ∃ a b : V,(a.val,b.val)∈edges ∧ x a=true ∧ x b=true) : 54 ≤ C.size := by
  have h (x : V → Bool) : circuitFun 21 C x = decide (∃ a b : V, G.Adj a b ∧ x a=true ∧ x b=true) := by
    apply Bool.eq_iff_iff.mpr
    change C.eval (List.ofFn x)=true ↔ _
    rw [decide_eq_true_eq,ok]
    constructor
    · rintro ⟨a,b,ab,ha,hb⟩
      exact ⟨a,b,Or.inl ab,ha,hb⟩
    · rintro ⟨a,b,ab,ha,hb⟩
      rcases ab with ab | ba
      · exact ⟨a,b,ab,ha,hb⟩
      · exact ⟨b,a,ba,hb,ha⟩
  obtain ⟨S,hS,hcost⟩ := PEqualNP.Outside.L_meta_6369 21 G C c4 ao h r
  have hs := coverCount S hS
  rw [edgeCount] at hcost
  omega
end PEqualNP.Outside.L_meta_9792.FoldRead
