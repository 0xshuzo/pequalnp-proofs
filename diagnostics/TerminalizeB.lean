import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8526_aux.Terminal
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
theorem firstSafe (C:AndCountCircuit 42) (hc:C.Computes G) (empty:C.outVars=∅)
    (a b:V) (e:G.Adj a b) :
 ∃i:Fin C.size, Safe C i ∧ C.gateVal {a,b} i=true ∧
   ∀ (j : Fin C.size), (j < i) → C.gateVal {a,b} j=true → ¬Safe C j := by
 classical
 have acc: C.eval {a,b}=true := (hc _).2 ⟨a,by simp,b,by simp,e⟩
 simp only [AndCountCircuit.eval,decide_eq_true_eq,empty,Finset.notMem_empty,false_and,exists_false,false_or] at acc
 obtain ⟨o,ho,on⟩:=acc
 let T := Finset.univ.filter fun i:Fin C.size=>Safe C i ∧ C.gateVal {a,b} i=true
 have nt:T.Nonempty:=⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,outputSafe C hc o ho,on⟩⟩
 let i:=T.min' nt
 obtain ⟨si,ti⟩:=(Finset.mem_filter.mp (Finset.min'_mem T nt)).2
 refine ⟨i,si,ti,?_⟩
 intro j lt on sj
 have h:i≤j:=Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sj,on⟩)
 exact (not_le_of_gt lt) h

noncomputable def safeSet (C : AndCountCircuit 42) : Finset (Fin C.size) := by
  classical
  exact Finset.univ.filter (Safe C)
@[simp] theorem mem_safeSet {C : AndCountCircuit 42} {i : Fin C.size} : i ∈ safeSet C ↔ Safe C i := by
  classical
  simp [safeSet]

noncomputable def terminal (C : AndCountCircuit 42) : AndCountCircuit 42 :=
  ⟨C.size, C.leftVars, fun i => C.leftGates i \ safeSet C, C.rightVars,
     fun i => C.rightGates i \ safeSet C, ∅, safeSet C⟩

theorem form {C : AndCountCircuit 42} (wf : C.WellFormed) : (terminal C).WellFormed := by
  intro i
  exact ⟨fun j hj => (wf i).1 j (Finset.mem_sdiff.mp hj).1,
         fun j hj => (wf i).2 j (Finset.mem_sdiff.mp hj).1⟩

theorem unchangedUntil (C : AndCountCircuit 42) (wf : C.WellFormed) (U : Finset V) (i : Fin C.size) :
    (∀ j < i, Safe C j → C.gateVal U j = false) →
      (terminal C).gateVal U i = C.gateVal U i := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
  | h i ih =>
    intro cold
    have sides (R : Finset V) (P : Finset (Fin C.size)) (back : ∀ j ∈ P, j < i) :
        signal U R (P \ safeSet C) ((terminal C).gateVal U) ↔ signal U R P (C.gateVal U) := by
      have equal (j) (hj : j ∈ P) : (terminal C).gateVal U j = C.gateVal U j :=
        ih j (back j hj) (fun k hk => cold k (hk.trans (back j hj)))
      constructor
      · rintro (raw | ⟨j,hj,v⟩)
        · exact Or.inl raw
        · obtain ⟨mem,_⟩ := Finset.mem_sdiff.mp hj
          exact Or.inr ⟨j,mem,(equal j mem).symm.trans v⟩
      · rintro (raw | ⟨j,hj,v⟩)
        · exact Or.inl raw
        · have no : j ∉ safeSet C := by
            intro hs
            rw [cold j (back j hj) (mem_safeSet.mp hs)] at v
            contradiction
          exact Or.inr ⟨j,Finset.mem_sdiff.mpr ⟨hj,no⟩,(equal j hj).trans v⟩
    apply Bool.eq_iff_iff.mpr
    exact (gate_spec (terminal C) (form wf) U i).trans
      ((and_congr (sides _ _ (wf i).1) (sides _ _ (wf i).2)).trans (gate_spec C wf U i).symm)

theorem onNegative (C : AndCountCircuit 42) (wf : C.WellFormed) (U : Finset V) (hn : free U)
    (i : Fin C.size) : (terminal C).gateVal U i = C.gateVal U i :=
  unchangedUntil C wf U i (fun _ _ hs => hs U hn)

theorem invariant (C : AndCountCircuit 42) (wf : C.WellFormed) (i : Fin C.size) :
    Safe (terminal C) i ↔ Safe C i := by
  constructor <;> intro h U hn
  · rw [←onNegative C wf U hn i]
    exact h U hn
  · rw [onNegative C wf U hn i]
    exact h U hn

theorem realizes (C : AndCountCircuit 42) (wf : C.WellFormed) (hc : C.Computes G)
    (empty : C.outVars = ∅) : (terminal C).Computes G := by
  classical
  intro U
  constructor
  · intro active
    by_contra no
    have hn : free U := fun a ha b hb e => no ⟨a,ha,b,hb,e⟩
    simp only [AndCountCircuit.eval,decide_eq_true_eq] at active
    rcases active with ⟨v,hv,_⟩|⟨i,hi,on⟩
    · exact Finset.notMem_empty v hv
    · have off := (invariant C wf i).2 (mem_safeSet.mp hi) U hn
      rw [off] at on
      contradiction
  · rintro ⟨a,ha,b,hb,e⟩
    obtain ⟨i,hs,active,first⟩ := firstSafe C hc empty a b e
    have eq := unchangedUntil C wf {a,b} i (fun j hj sj =>
      Bool.eq_false_iff.mpr (fun on => first j hj on sj))
    have on : (terminal C).gateVal U i = true := gateVal_mono (terminal C)
      (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro ha hb : ({a,b}:Finset V)⊆U)
      i (eq.trans active)
    simp only [AndCountCircuit.eval,decide_eq_true_eq]
    exact (Or.inr ⟨i,mem_safeSet.mpr hs,on⟩)

theorem terminalOnly (C : AndCountCircuit 42) (wf : C.WellFormed)
    (i j : Fin C.size) (read : j ∈ (terminal C).leftGates i ∨ j ∈ (terminal C).rightGates i) :
    ¬Safe (terminal C) j := by
  intro safe
  have mem := mem_safeSet.mpr ((invariant C wf j).1 safe)
  rcases read with hl|hr
  · exact (Finset.mem_sdiff.mp hl).2 mem
  · exact (Finset.mem_sdiff.mp hr).2 mem
end PEqualNP.Outside.L_meta_8526_aux.Terminal
