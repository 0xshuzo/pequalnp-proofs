import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Transfer
open PEqualNP.AndCount
private theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (val val' : Fin k → Bool) (h : ∀ j : Fin k, j < i → val j = val' j) :
    AndCountCircuit.sideTrue U B F i val = AndCountCircuit.sideTrue U B F i val' := by
  unfold AndCountCircuit.sideTrue
  rw [decide_eq_decide]
  constructor
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [← h j hlt]; exact hv⟩
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [h j hlt]; exact hv⟩

private theorem fuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (d d' : ℕ) (i : Fin C.size), i.val < d → i.val < d' →
      C.gateValFuel U d i = C.gateValFuel U d' i := by
  intro d
  induction d with
  | zero =>
    intro d' i h
    exact absurd h (Nat.not_lt_zero _)
  | succ e ih =>
    intro d' i h h'
    cases d' with
    | zero => exact absurd h' (Nat.not_lt_zero _)
    | succ e' =>
      have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateValFuel U e' j := by
        intro j hj
        have hji : j.val < i.val := hj
        exact ih e' j (by omega) (by omega)
      show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) =
        (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e') &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e'))
      rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
        sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

private theorem gateVal_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i =
      (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
        AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have hi : i.val < C.size := i.2
  obtain ⟨e, he⟩ : ∃ e, C.size = e + 1 := ⟨C.size - 1, by omega⟩
  have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateVal U j := by
    intro j hj
    have hji : j.val < i.val := hj
    exact fuel_indep C U e C.size j (by omega) j.2
  have h1 : C.gateVal U i = C.gateValFuel U (e + 1) i :=
    fuel_indep C U C.size (e + 1) i i.2 (by omega)
  rw [h1]
  show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
      AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) = _
  rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
    sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

private def signal {n k : ℕ} (U A : Finset (Fin n)) (P : Finset (Fin k))
    (val : Fin k → Bool) : Prop :=
  (∃ v ∈ A, v ∈ U) ∨ ∃ j ∈ P, val j = true

private theorem gate_spec {n : ℕ} (C : AndCountCircuit n) (hw : C.WellFormed)
    (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = true ↔ signal U (C.leftVars i) (C.leftGates i) (C.gateVal U) ∧
      signal U (C.rightVars i) (C.rightGates i) (C.gateVal U) := by
  rw [gateVal_eq, Bool.and_eq_true]
  simp only [signal, AndCountCircuit.sideTrue, decide_eq_true_eq]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rcases hl with h | ⟨j, hj, _, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, hv⟩
    · rcases hr with h | ⟨j, hj, _, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, hv⟩
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rcases hl with h | ⟨j, hj, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, (hw i).1 j hj, hv⟩
    · rcases hr with h | ⟨j, hj, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, (hw i).2 j hj, hv⟩

private theorem gateValFuel_mono {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (hUW : U ⊆ W) :
    ∀ (d : ℕ) (i : Fin C.size), C.gateValFuel U d i = true → C.gateValFuel W d i = true := by
  intro d
  induction d with
  | zero => intro i h; cases h
  | succ d ih =>
    intro i h
    simp only [AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨?_, ?_⟩
    · rcases h.1 with ⟨v, hv, hu⟩ | ⟨j, hj, hlt, hval⟩
      · exact Or.inl ⟨v, hv, hUW hu⟩
      · exact Or.inr ⟨j, hj, hlt, ih j hval⟩
    · rcases h.2 with ⟨v, hv, hu⟩ | ⟨j, hj, hlt, hval⟩
      · exact Or.inl ⟨v, hv, hUW hu⟩
      · exact Or.inr ⟨j, hj, hlt, ih j hval⟩

private theorem gateVal_mono {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (hUW : U ⊆ W) (i : Fin C.size) (h : C.gateVal U i = true) : C.gateVal W i = true :=
  gateValFuel_mono C hUW C.size i h

abbrev V := Fin 42
abbrev rel (a b : V) : Prop := a.val < 21 ∧ 21 ≤ b.val ∧ (b.val+21-a.val)%21 ∈ ([0,5,7,17,20]:List ℕ)
def G : SimpleGraph V := SimpleGraph.fromRel rel
def free (U:Finset V) := ∀a∈U,∀b∈U,¬G.Adj a b
def Safe (C:AndCountCircuit 42) (i:Fin C.size) := ∀U:Finset V,free U → C.gateVal U i=false
def refs (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) := if s then C.leftGates i else C.rightGates i
def vars (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) := if s then C.leftVars i else C.rightVars i
def arm (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) (U:Finset V) :=
  signal U (vars C i s) (refs C i s) (C.gateVal U)
theorem armBoth (C:AndCountCircuit 42) (wf:C.WellFormed) (i:Fin C.size) (s:Bool) (U:Finset V) :
 C.gateVal U i=true ↔ arm C i s U ∧ arm C i (!s) U := by
 cases s <;> simpa only [arm,refs,vars,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
  and_comm] using gate_spec C wf U i
theorem armMono (C:AndCountCircuit 42) (i:Fin C.size) (s:Bool) (U W:Finset V) (sub:U⊆W) :
 arm C i s U → arm C i s W := by
 rintro (⟨v,hv,vu⟩|⟨j,hj,on⟩)
 · exact Or.inl ⟨v,hv,sub vu⟩
 · exact Or.inr ⟨j,hj,gateVal_mono C sub j on⟩
theorem cross (C:AndCountCircuit 42) (wf:C.WellFormed) (i:Fin C.size) (safe:Safe C i)
 (s:Bool) {U W:Finset V} (u:free U) (w:free W) (left:arm C i s U) (right:arm C i (!s) W) :
 ∃a∈U,∃b∈W,G.Adj a b := by
 classical
 by_contra! no
 have cold : free (U∪W) := by
   intro a ha b hb
   rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
   · exact u a ha b hb
   · exact no a ha b hb
   · exact fun e=>no b hb a ha e.symm
   · exact w a ha b hb
 have on := (armBoth C wf i s (U∪W)).2 ⟨armMono C i s U _ Finset.subset_union_left left,
   armMono C i (!s) W _ Finset.subset_union_right right⟩
 rw [safe _ cold] at on
 contradiction
theorem outputSafe (C:AndCountCircuit 42) (hc:C.Computes G) (i:Fin C.size) (oi:i∈C.outGates) : Safe C i := by
 intro U neg
 apply Bool.eq_false_iff.mpr
 intro hi
 have hit:C.eval U=true := by
   simp only [AndCountCircuit.eval,decide_eq_true_eq]
   exact Or.inr ⟨i,oi,hi⟩
 obtain ⟨a,ha,b,hb,edge⟩:=(hc U).1 hit
 exact neg a ha b hb edge
theorem exclusiveRead (C:AndCountCircuit 42) (wf:C.WellFormed) (empty:C.outVars=∅)
    (disj:∀i,Disjoint (C.leftVars i) (C.rightVars i))
    (U:Finset V) (v:V) (neg:C.eval U=false) (pos:C.eval (insert v U)=true) :
    ∃ i:Fin C.size, ∃ s:Bool, v∈vars C i s ∧ ¬arm C i s U ∧ arm C i (!s) U := by
  classical
  let X := insert v U
  have hi (W:Finset V) : C.eval W=true ↔ ∃j∈C.outGates,C.gateVal W j=true := by
    simp [AndCountCircuit.eval,empty]
  obtain ⟨o,ho,ox⟩ := (hi X).1 pos
  have no : C.gateVal U o=false := Bool.eq_false_iff.mpr fun h =>
    Bool.eq_false_iff.mp neg ((hi U).2 ⟨o,ho,h⟩)
  let T := Finset.univ.filter fun i:Fin C.size=> C.gateVal U i=false ∧ C.gateVal X i=true
  have nt : T.Nonempty := ⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,no,ox⟩⟩
  let i := T.min' nt
  have here:= (Finset.mem_filter.mp (Finset.min'_mem T nt)).2
  have before (j:Fin C.size) (lt:j<i) (jx:C.gateVal X j=true) : C.gateVal U j=true := by
    cases e:C.gateVal U j with
    | true => rfl
    | false =>
      have ij : i≤j := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,jx⟩)
      exact (not_le_of_gt lt ij).elim
  have flip (s:Bool) (cold:¬arm C i s U) : v∈vars C i s := by
    have on := ((armBoth C wf i s X).1 here.2).1
    rcases on with ⟨w,hw,wx⟩ | ⟨j,hj,jx⟩
    · rcases Finset.mem_insert.mp wx with eq|mem
      · simpa only [eq] using hw
      · exact (cold (Or.inl ⟨w,hw,mem⟩)).elim
    · have lt : j<i := by
        cases s
        · exact (wf i).2 j hj
        · exact (wf i).1 j hj
      exact (cold (Or.inr ⟨j,hj,before j lt jx⟩)).elim
  by_cases l : arm C i true U
  · have r : ¬arm C i false U := by
      intro hit
      exact Bool.eq_false_iff.mp here.1 ((armBoth C wf i true U).2 ⟨l,hit⟩)
    exact ⟨i,false,flip false r,r,l⟩
  · by_cases r : arm C i false U
    · exact ⟨i,true,flip true l,l,r⟩
    · exact (Finset.disjoint_left.mp (disj i) (flip true l) (flip false r)).elim

end PEqualNP.Outside.L_meta_8528.Transfer
