import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8526_aux.Graft
open PEqualNP.AndCount
variable {n : Nat}
theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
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

theorem fuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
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

theorem gateVal_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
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


def liftSet {k : Nat} (S : Finset (Fin k)) := S.image Fin.castSucc
abbrev append (C : AndCountCircuit n) (A B : Finset (Fin n)) : AndCountCircuit n where
  size := C.size+1
  leftVars := Fin.lastCases A C.leftVars
  rightVars := Fin.lastCases B C.rightVars
  leftGates := Fin.lastCases ∅ (fun i=>liftSet (C.leftGates i))
  rightGates := Fin.lastCases ∅ (fun i=>liftSet (C.rightGates i))
  outVars := C.outVars
  outGates := insert (Fin.last C.size) (liftSet C.outGates)

theorem form (C : AndCountCircuit n) (A B : Finset (Fin n)) (wf : C.WellFormed) : (append C A B).WellFormed := by
  intro i
  have mono {k j:Fin C.size} (h:k<j) : k.castSucc<j.castSucc := h
  have lift (F : Finset (Fin C.size)) (j:Fin C.size) (h:∀k∈F,k<j) :
      ∀k∈liftSet F,k<j.castSucc := by
    intro k hk
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hk
    exact mono (h t ht)
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [append,Fin.lastCases_last]
    exact ⟨fun _ h=>(Finset.notMem_empty _ h).elim,fun _ h=>(Finset.notMem_empty _ h).elim⟩
  · simp only [append,Fin.lastCases_castSucc]
    exact ⟨lift _ j (wf j).1,lift _ j (wf j).2⟩

theorem liftedSide {k : Nat} (U S : Finset (Fin n)) (E : Finset (Fin k)) (i : Fin k)
    (f : Fin k→Bool) (g : Fin (k+1)→Bool) (eq : ∀j,g j.castSucc=f j) :
    AndCountCircuit.sideTrue U S (liftSet E) i.castSucc g = AndCountCircuit.sideTrue U S E i f := by
  simp [AndCountCircuit.sideTrue,liftSet,eq]

theorem fuel (C : AndCountCircuit n) (A B U : Finset (Fin n)) (d : Nat) (i : Fin C.size) :
    (append C A B).gateValFuel U d i.castSucc=C.gateValFuel U d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [AndCountCircuit.gateValFuel]
    change (AndCountCircuit.sideTrue U (Fin.lastCases A C.leftVars i.castSucc)
      (Fin.lastCases ∅ (fun j=>liftSet (C.leftGates j)) i.castSucc) i.castSucc _ &&
      AndCountCircuit.sideTrue U (Fin.lastCases B C.rightVars i.castSucc)
      (Fin.lastCases ∅ (fun j=>liftSet (C.rightGates j)) i.castSucc) i.castSucc _) = _
    simp only [Fin.lastCases_castSucc]
    rw [liftedSide _ _ _ _ _ _ ih,liftedSide _ _ _ _ _ _ ih]

theorem gate (C : AndCountCircuit n) (A B U : Finset (Fin n)) (i : Fin C.size) :
    (append C A B).gateVal U i.castSucc=C.gateVal U i := by
  unfold AndCountCircuit.gateVal
  rw [fuel]
  exact fuel_indep C U _ _ _ (by have := i.isLt;change i.val<C.size+1;omega) i.isLt

theorem last_on (C : AndCountCircuit n) (A B U : Finset (Fin n)) :
    (append C A B).gateVal U (Fin.last C.size)=true ↔
      (∃x∈A,x∈U) ∧ (∃y∈B,y∈U) := by
  rw [gateVal_eq (append C A B) U (Fin.last C.size)]
  simp [append,AndCountCircuit.sideTrue]

theorem append_spec (C : AndCountCircuit n) (A B U : Finset (Fin n)) :
    (append C A B).eval U=true ↔ C.eval U=true ∨
      ((∃x∈A,x∈U) ∧ (∃y∈B,y∈U)) := by
  have previous : (∃j∈liftSet C.outGates,(append C A B).gateVal U j=true) ↔
      (∃j∈C.outGates,C.gateVal U j=true) := by
    constructor
    · rintro ⟨j,hj,on⟩
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
      exact ⟨k,hk,(gate C A B U k) ▸ on⟩
    · rintro ⟨j,hj,on⟩
      exact ⟨j.castSucc,Finset.mem_image_of_mem _ hj,(gate C A B U j).symm ▸ on⟩
  simp only [AndCountCircuit.eval,decide_eq_true_eq]
  change ((∃v∈C.outVars,v∈U) ∨ ∃j∈insert (Fin.last C.size) (liftSet C.outGates),
      (append C A B).gateVal U j=true) ↔ _
  rw [Finset.exists_mem_insert,previous,last_on]
  tauto

def nbrs (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v:Fin n) :=
  Finset.univ.filter (G.Adj v)
def touch (G:SimpleGraph (Fin n)) (v:Fin n) (U:Finset (Fin n)) : Prop :=
  v∈U ∧ ∃w∈U,G.Adj v w
theorem graftMany (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (D:AndCountCircuit n)
    (wf:D.WellFormed) (S:Finset (Fin n)) :
    ∃E:AndCountCircuit n,E.WellFormed ∧ E.size=D.size+S.card ∧
      ∀U,E.eval U=true ↔ D.eval U=true ∨ ∃v∈S,touch G v U := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D,wf,by simp,by simp⟩
  | @insert v S fresh ih =>
    obtain ⟨E,wE,sz,sem⟩:=ih
    refine ⟨append E {v} (nbrs G v),form _ _ _ wE,?_,?_⟩
    · change E.size+1=_
      rw [sz,Finset.card_insert_of_notMem fresh]
      omega
    · intro U
      rw [append_spec,sem,Finset.exists_mem_insert]
      have hit : (∃x∈({v}:Finset (Fin n)),x∈U) ∧ (∃y∈nbrs G v,y∈U) ↔ touch G v U := by
        simp only [touch,nbrs,Finset.mem_singleton,exists_eq_left,Finset.mem_filter,
          Finset.mem_univ,true_and]
        constructor
        · rintro ⟨hv,y,edge,hy⟩
          exact ⟨hv,y,hy,edge⟩
        · rintro ⟨hv,y,hy,edge⟩
          exact ⟨hv,y,edge,hy⟩
      rw [hit]
      tauto

theorem restore (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (C D:AndCountCircuit n)
    (comp:C.Computes G) (wf:D.WellFormed) (S:Finset (Fin n))
    (sem:∀U,D.eval U=C.eval (U ∩ (Finset.univ \ S))) :
    ∃E:AndCountCircuit n,E.WellFormed ∧ E.size=D.size+S.card ∧ E.Computes G := by
  obtain ⟨E,wE,sz,ext⟩:=graftMany G D wf S
  refine ⟨E,wE,sz,?_⟩
  intro U
  rw [ext,sem,comp]
  constructor
  · rintro (⟨a,ha,b,hb,ab⟩|⟨a,sa,ha,b,hb,ab⟩)
    · exact ⟨a,(Finset.mem_inter.mp ha).1,b,(Finset.mem_inter.mp hb).1,ab⟩
    · exact ⟨a,ha,b,hb,ab⟩
  · rintro ⟨a,ha,b,hb,ab⟩
    by_cases aa:a∈S
    · exact Or.inr ⟨a,aa,ha,b,hb,ab⟩
    by_cases bb:b∈S
    · exact Or.inr ⟨b,bb,hb,a,ha,ab.symm⟩
    exact Or.inl ⟨a,by simp [ha,aa],b,by simp [hb,bb],ab⟩
end PEqualNP.Outside.L_meta_8526_aux.Graft
