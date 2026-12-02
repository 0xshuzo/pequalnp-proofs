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
abbrev append (C : AndCountCircuit n) (A B : Finset (Fin n)) : AndCountCircuit n where
  size := C.size+1
  leftVars := Fin.lastCases A C.leftVars
  rightVars := Fin.lastCases B C.rightVars
  leftGates := Fin.lastCases ∅ (fun i=>liftSet (C.leftGates i))
  rightGates := Fin.lastCases ∅ (fun i=>liftSet (C.rightGates i))
  outVars := C.outVars
  outGates := liftSet C.outGates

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

theorem eval_same (C : AndCountCircuit n) (A B U : Finset (Fin n)) :
    (append C A B).eval U = C.eval U := by
  apply decide_eq_decide.mpr
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,hj,on⟩
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
    exact ⟨k,hk,(gate C A B U k) ▸ on⟩
  · rintro ⟨j,hj,on⟩
    exact ⟨j.castSucc,Finset.mem_image_of_mem _ hj,(gate C A B U j).symm ▸ on⟩

theorem computes (C : AndCountCircuit n) (A B : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (comp : C.Computes G) : (append C A B).Computes G := by
  intro U
  rw [eval_same]
  exact comp U

theorem last_on (C : AndCountCircuit n) (A B U : Finset (Fin n)) :
    (append C A B).gateVal U (Fin.last C.size)=true ↔
      (∃x∈A,x∈U) ∧ (∃y∈B,y∈U) := by
  rw [gateVal_eq (append C A B) U (Fin.last C.size)]
  simp [append,AndCountCircuit.sideTrue]

theorem singleton (C : AndCountCircuit n) (A B : Finset (Fin n)) (dis : Disjoint A B)
    (neg : ∀ i v,C.gateVal {v} i=false) : ∀ i v, (append C A B).gateVal {v} i=false := by
  intro i
  refine Fin.lastCases ?_ (fun j v=>by rw [gate]; exact neg j v) i
  intro v
  apply Bool.eq_false_iff.mpr
  intro on
  have both := (last_on C A B {v}).1 on
  have bad : v∈A ∧ v∈B := by simpa using both
  exact Finset.disjoint_left.mp dis bad.1 bad.2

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
    refine Fin.lastCases (fun _=>Finset.mem_insert_self _ _) (fun j hj=>?_) i
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have old := (Finset.mem_filter.mp hj).2
    simpa only [append,Fin.lastCases_castSucc] using old
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

theorem card_at (C:AndCountCircuit n) (U:Finset (Fin n)) :
    (reads C U).card={i:Fin C.size | ∃v∈U,v∈C.leftVars i ∨ v∈C.rightVars i}.ncard := by
  have eq:(↑(reads C U):Set (Fin C.size))={i|∃v∈U,v∈C.leftVars i ∨ v∈C.rightVars i} := by
    ext i
    change i∈reads C U ↔ _
    simp only [reads,Finset.mem_filter,Finset.mem_univ,true_and,Finset.Nonempty,Finset.mem_inter,
      Finset.mem_union,Set.mem_setOf_eq]
    constructor
    · rintro ⟨v,hv,vu⟩
      exact ⟨v,vu,hv⟩
    · rintro ⟨v,vu,hv⟩
      exact ⟨v,hv,vu⟩
  rw [←eq,Set.ncard_coe_finset]

theorem oneCard (C:AndCountCircuit n) (p:Fin n) :
    (reads C {p}).card={i:Fin C.size | p∈C.leftVars i ∨ p∈C.rightVars i}.ncard := by
  simp [card_at]
theorem twoCard (C:AndCountCircuit n) (p l:Fin n) :
    (reads C {p,l}).card={i:Fin C.size |
      p∈C.leftVars i ∨ p∈C.rightVars i ∨ l∈C.leftVars i ∨ l∈C.rightVars i}.ncard := by
  simp [card_at,or_assoc]

theorem exactReduction (target : have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)), x2.WellFormed → x2.Computes x1 → x2.outVars = ∅ → (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) → (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) → x2.size = (20 : ℕ) → (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (4 : ℕ)) → (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (6 : ℕ)) → (∃ (x11 : Fin x2.size × Bool) (x12 : Fin (42 : ℕ)) (x13 : Fin (42 : ℕ)), ↑x12 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x13 ∧ ¬x1.Adj x12 x13 ∧ (if x11.2 = Bool.true then x2.leftVars x11.1 else x2.rightVars x11.1) = {x12, x13}) → False) : have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)), x2.WellFormed → x2.Computes x1 → x2.outVars = ∅ → (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) → (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) → x2.size = (19 : ℕ) → (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (3 : ℕ)) → (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (5 : ℕ)) → False := by
  intro G C wf c out clean dis sz one two
  let A:Finset (Fin 42):={0,22}
  let D:=append C A ∅
  have sep:Disjoint A ∅ := by simp
  apply target D (form C _ _ wf) (computes C _ _ G c) out
    (singleton C _ _ sep clean) (rawDisjoint C _ _ sep dis)
  · change C.size+1=20
    omega
  · intro v
    rw [←oneCard]
    have h : (reads D {v}).card≤(reads C {v}).card+1 := read_cap C A ∅ {v}
    rw [oneCard C v] at h
    have o:=one v
    change (reads D {v}).card≤4
    omega
  · intro p l hp hl hn
    rw [←twoCard]
    have h : (reads D {p,l}).card≤(reads C {p,l}).card+1 := read_cap C A ∅ {p,l}
    rw [twoCard C p l] at h
    have t:=two p l hp hl hn
    change (reads D {p,l}).card≤6
    omega
  · refine ⟨⟨Fin.last C.size,true⟩,0,22,by decide,by decide,?_,?_⟩
    · change ¬(SimpleGraph.fromRel _).Adj (0:Fin 42) 22
      rw [SimpleGraph.fromRel_adj]
      decide
    · simp [D,append,A]
end Grant8526.Pad
