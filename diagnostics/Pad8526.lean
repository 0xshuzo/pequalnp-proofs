import PEqualNP.Defs
namespace Grant8526.Pad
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
def append (C : AndCountCircuit n) (A B : Finset (Fin n)) : AndCountCircuit n where
  size := C.size+1
  leftVars := Fin.lastCases A C.leftVars
  rightVars := Fin.lastCases B C.rightVars
  leftGates := Fin.lastCases ∅ (fun i=>liftSet (C.leftGates i))
  rightGates := Fin.lastCases ∅ (fun i=>liftSet (C.rightGates i))
  outVars := C.outVars
  outGates := liftSet C.outGates

theorem form (C : AndCountCircuit n) (A B : Finset (Fin n)) (wf : C.WellFormed) : (append C A B).WellFormed := by
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simpa [append,liftSet] using wf j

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

theorem computes (C : AndCountCircuit n) (A B : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (comp : C.Computes G) : (append C A B).Computes G := by
  intro U
  rw [←comp U]
  simp [AndCountCircuit.eval,append,liftSet,gate]

theorem singleton (C : AndCountCircuit n) (A B : Finset (Fin n)) (dis : Disjoint A B)
    (neg : ∀ i v,C.gateVal {v} i=false) : ∀ i v, (append C A B).gateVal {v} i=false := by
  intro i
  refine Fin.lastCases ?_ (fun j v=>by rw [gate]; exact neg j v) i
  intro v
  rw [gateVal_eq]
  have no : ¬(v∈A ∧ v∈B) := fun h=>Finset.disjoint_left.mp dis h.1 h.2
  simpa [append,AndCountCircuit.sideTrue,Bool.and_eq_true] using no

theorem rawDisjoint (C : AndCountCircuit n) (A B : Finset (Fin n)) (dis : Disjoint A B)
    (old : ∀ i,Disjoint (C.leftVars i) (C.rightVars i)) :
    ∀i, Disjoint ((append C A B).leftVars i) ((append C A B).rightVars i) := by
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa [append] using dis
  · simpa [append] using old j

def reads (C : AndCountCircuit n) (U : Finset (Fin n)) : Finset (Fin C.size) :=
  Finset.univ.filter fun i=>((C.leftVars i∪C.rightVars i)∩U).Nonempty

theorem read_cap (C : AndCountCircuit n) (A B U : Finset (Fin n)) :
    (reads (append C A B) U).card≤(reads C U).card+1 := by
  let R:=reads C U
  have sub : reads (append C A B) U⊆insert (Fin.last C.size) (liftSet R) := by
    intro i
    refine Fin.lastCases (by simp) (fun j=>?_) i
    intro h
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image_of_mem
    simpa [reads,R,append] using h
  have c:=Finset.card_le_card sub
  have cap:=Finset.card_insert_le (Fin.last C.size) (liftSet R)
  have old := Finset.card_image_le (s:=R) (f:=Fin.castSucc)
  change (liftSet R).card≤R.card at old
  change _≤R.card+1
  omega
end Grant8526.Pad
