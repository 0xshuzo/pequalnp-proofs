import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8526_aux

namespace Pin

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

private def expandVars {n m : ℕ} (i : Fin (m + 1)) (B A : Finset (Fin n))
    (P : Finset (Fin (m + 1))) : Finset (Fin n) :=
  A ∪ if i ∈ P then B else ∅

private def expandRefs {m : ℕ} (i : Fin (m + 1)) (F P : Finset (Fin (m + 1))) :
    Finset (Fin m) :=
  Finset.univ.filter (fun k => i.succAbove k ∈ P ∨ i ∈ P ∧ i.succAbove k ∈ F)

private theorem mem_expandVars {n m : ℕ} (i : Fin (m + 1)) (B A : Finset (Fin n))
    (P : Finset (Fin (m + 1))) (v : Fin n) :
    v ∈ expandVars i B A P ↔ v ∈ A ∨ i ∈ P ∧ v ∈ B := by
  by_cases h : i ∈ P <;> simp [expandVars, h]

private theorem mem_expandRefs {m : ℕ} (i : Fin (m + 1)) (F P : Finset (Fin (m + 1)))
    (k : Fin m) :
    k ∈ expandRefs i F P ↔ i.succAbove k ∈ P ∨ i ∈ P ∧ i.succAbove k ∈ F := by
  simp [expandRefs]

private theorem signal_expand {n m : ℕ} (i : Fin (m + 1)) (U B A : Finset (Fin n))
    (F P : Finset (Fin (m + 1))) (val : Fin (m + 1) → Bool) (val' : Fin m → Bool)
    (before : ∀ j ∈ F, j < i) (expand : val i = true ↔ signal U B F val)
    (agree : ∀ k ∈ expandRefs i F P, val' k = val (i.succAbove k)) :
    signal U (expandVars i B A P) (expandRefs i F P) val' ↔ signal U A P val := by
  constructor
  · rintro (⟨v, hv, hu⟩ | ⟨k, hk, ht⟩)
    · rcases (mem_expandVars i B A P v).mp hv with hvA | ⟨hi, hvB⟩
      · exact Or.inl ⟨v, hvA, hu⟩
      · exact Or.inr ⟨i, hi, expand.mpr (Or.inl ⟨v, hvB, hu⟩)⟩
    · rw [agree k hk] at ht
      rcases (mem_expandRefs i F P k).mp hk with hP | ⟨hi, hF⟩
      · exact Or.inr ⟨_, hP, ht⟩
      · exact Or.inr ⟨i, hi, expand.mpr (Or.inr ⟨_, hF, ht⟩)⟩
  · rintro (⟨v, hv, hu⟩ | ⟨j, hj, ht⟩)
    · exact Or.inl ⟨v, (mem_expandVars i B A P v).mpr (Or.inl hv), hu⟩
    · by_cases hji : j = i
      · subst j
        rcases expand.mp ht with ⟨v, hv, hu⟩ | ⟨l, hl, ht'⟩
        · exact Or.inl ⟨v, (mem_expandVars i B A P v).mpr (Or.inr ⟨hj, hv⟩), hu⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (before l hl))
          have hk := (mem_expandRefs i F P k).mpr (Or.inr ⟨hj, hl⟩)
          exact Or.inr ⟨k, hk, (agree k hk).trans ht'⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        have hk := (mem_expandRefs i F P k).mpr (Or.inl hj)
        exact Or.inr ⟨k, hk, (agree k hk).trans ht⟩

private def Removal {n : ℕ} (C : AndCountCircuit n) (D : Set (Finset (Fin n)))
    (i : Fin C.size) : Prop :=
  ∃ C' : AndCountCircuit n, ∃ f : Fin C'.size → Fin C.size,
    C'.WellFormed ∧ C'.size + 1 = C.size ∧ StrictMono f ∧
    (∀ j, j ≠ i ↔ ∃ k, f k = j) ∧
    (∀ k, C.leftVars (f k) ⊆ C'.leftVars k ∧ C.rightVars (f k) ⊆ C'.rightVars k) ∧
    ∀ U ∈ D, C'.eval U = C.eval U ∧ ∀ j, C'.gateVal U j = C.gateVal U (f j)

private theorem eliminate {n m : ℕ}
    (lv rv : Fin (m + 1) → Finset (Fin n)) (lg rg : Fin (m + 1) → Finset (Fin (m + 1)))
    (ov : Finset (Fin n)) (og : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (D : Set (Finset (Fin n))) (B : Finset (Fin n)) (F : Finset (Fin (m + 1)))
    (hw : (AndCountCircuit.mk (m + 1) lv lg rv rg ov og).WellFormed) (before : ∀ j ∈ F, j < i)
    (same : ∀ U ∈ D, (AndCountCircuit.mk (m + 1) lv lg rv rg ov og).gateVal U i = true ↔
      signal U B F ((AndCountCircuit.mk (m + 1) lv lg rv rg ov og).gateVal U)) :
    Removal (AndCountCircuit.mk (m + 1) lv lg rv rg ov og) D i := by
  let C : AndCountCircuit n := ⟨m + 1, lv, lg, rv, rg, ov, og⟩
  let C' : AndCountCircuit n :=
    ⟨m, fun j => expandVars i B (lv (i.succAbove j)) (lg (i.succAbove j)),
      fun j => expandRefs i F (lg (i.succAbove j)),
      fun j => expandVars i B (rv (i.succAbove j)) (rg (i.succAbove j)),
      fun j => expandRefs i F (rg (i.succAbove j)),
      expandVars i B ov og, expandRefs i F og⟩
  have lt_ref (j k : Fin m) (P : Finset (Fin (m + 1)))
      (old : ∀ l ∈ P, l < i.succAbove j) (hk : k ∈ expandRefs i F P) : k < j := by
    apply Fin.succAbove_lt_succAbove_iff.mp
    rcases (mem_expandRefs i F P k).mp hk with hp | ⟨hi, hf⟩
    · exact old _ hp
    · exact (before _ hf).trans (old i hi)
  have hw' : C'.WellFormed := by
    intro j
    exact ⟨fun k hk => lt_ref j k _ (hw (i.succAbove j)).1 hk,
      fun k hk => lt_ref j k _ (hw (i.succAbove j)).2 hk⟩
  refine ⟨C', i.succAbove, hw', rfl, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    exact Fin.succAbove_lt_succAbove_iff.mpr hjk
  · intro j
    exact ⟨Fin.exists_succAbove_eq, by rintro ⟨k, rfl⟩; exact Fin.succAbove_ne i k⟩
  · intro k
    exact ⟨fun _ h => (mem_expandVars i B _ _ _).mpr (Or.inl h),
      fun _ h => (mem_expandVars i B _ _ _).mpr (Or.inl h)⟩
  intro U hU
  have values (j : Fin m) : C'.gateVal U j = C.gateVal U (i.succAbove j) := by
    induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin m → Fin m → Prop)).induction with
    | h j ih =>
      rw [Bool.eq_iff_iff, gate_spec C' hw', gate_spec C hw]
      exact and_congr
        (signal_expand i U B _ F _ _ _ before (same U hU)
          (fun k hk => ih k (lt_ref j k _ (hw (i.succAbove j)).1 hk)))
        (signal_expand i U B _ F _ _ _ before (same U hU)
          (fun k hk => ih k (lt_ref j k _ (hw (i.succAbove j)).2 hk)))
  refine ⟨?_, values⟩
  unfold AndCountCircuit.eval
  rw [decide_eq_decide]
  exact signal_expand i U B ov F og _ _ before (same U hU) (fun k _ => values k)

private def Expandable {n : ℕ} (C : AndCountCircuit n) (D : Set (Finset (Fin n)))
    (i : Fin C.size) : Prop :=
  ∃ B : Finset (Fin n), ∃ F : Finset (Fin C.size), (∀ j ∈ F, j < i) ∧
    ∀ U ∈ D, C.gateVal U i = true ↔ signal U B F (C.gateVal U)

private theorem remove_one {n : ℕ} (C : AndCountCircuit n) (D : Set (Finset (Fin n)))
    (i : Fin C.size) (hw : C.WellFormed) (g : Expandable C D i) : Removal C D i := by
  obtain ⟨B, F, before, same⟩ := g
  rcases C with ⟨s, lv, lg, rv, rg, ov, og⟩
  cases s with
  | zero => exact Fin.elim0 i
  | succ m => exact eliminate lv rv lg rg ov og i D B F hw before same

variable {n : ℕ}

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

open PEqualNP.AndCount.AndCountCircuit

def mask (C : AndCountCircuit n) (A : Finset (Fin n)) : AndCountCircuit n :=
  ⟨C.size, fun i => C.leftVars i ∩ A, C.leftGates, fun i => C.rightVars i ∩ A,
    C.rightGates, C.outVars ∩ A, C.outGates⟩

@[simp] theorem mask_size (C : AndCountCircuit n) (A : Finset (Fin n)) :
    (mask C A).size = C.size := rfl

theorem mask_wf (C : AndCountCircuit n) (A : Finset (Fin n)) (wf : C.WellFormed) :
    (mask C A).WellFormed := wf

private abbrev Hits (U B : Finset (Fin n)) : Prop := ∃ v ∈ B, v ∈ U

private theorem hits_mask (U B A : Finset (Fin n)) :
    Hits U (B ∩ A) ↔ Hits (U ∩ A) B := by
  constructor
  · rintro ⟨v, hv, hu⟩
    obtain ⟨hB,hA⟩ := Finset.mem_inter.mp hv
    exact ⟨v,hB,Finset.mem_inter.mpr ⟨hu,hA⟩⟩
  · rintro ⟨v,hB,hv⟩
    obtain ⟨hu,hA⟩ := Finset.mem_inter.mp hv
    exact ⟨v,Finset.mem_inter.mpr ⟨hB,hA⟩,hu⟩

private theorem side_mask (U B A : Finset (Fin n)) {m : Nat}
    (F : Finset (Fin m)) (i : Fin m) (values : Fin m → Bool) :
    sideTrue U (B ∩ A) F i values = sideTrue (U ∩ A) B F i values := by
  unfold sideTrue
  exact decide_eq_decide.mpr (or_congr (hits_mask U B A) Iff.rfl)

theorem fuel_mask (C : AndCountCircuit n) (A U : Finset (Fin n)) :
    ∀ (d : Nat) (i : Fin C.size),
      (mask C A).gateValFuel U d i = C.gateValFuel (U ∩ A) d i := by
  intro d
  induction d with
  | zero => intro i; rfl
  | succ d ih =>
      intro i
      change
        (sideTrue U (C.leftVars i ∩ A) (C.leftGates i) i
          ((mask C A).gateValFuel U d) &&
         sideTrue U (C.rightVars i ∩ A) (C.rightGates i) i
          ((mask C A).gateValFuel U d)) =
        (sideTrue (U ∩ A) (C.leftVars i) (C.leftGates i) i
          (C.gateValFuel (U ∩ A) d) &&
         sideTrue (U ∩ A) (C.rightVars i) (C.rightGates i) i
          (C.gateValFuel (U ∩ A) d))
      rw [show (mask C A).gateValFuel U d = C.gateValFuel (U ∩ A) d from funext ih]
      simp only [side_mask]

theorem gate_mask (C : AndCountCircuit n) (A U : Finset (Fin n)) (i : Fin C.size) :
    (mask C A).gateVal U i = C.gateVal (U ∩ A) i :=
  fuel_mask C A U C.size i

theorem eval_mask (C : AndCountCircuit n) (A U : Finset (Fin n)) :
    (mask C A).eval U = C.eval (U ∩ A) := by
  unfold AndCountCircuit.eval
  apply decide_eq_decide.mpr
  change (Hits U (C.outVars ∩ A) ∨
      ∃ j ∈ C.outGates, (mask C A).gateVal U j = true) ↔
    (Hits (U ∩ A) C.outVars ∨ ∃ j ∈ C.outGates, C.gateVal (U ∩ A) j = true)
  exact or_congr (hits_mask U C.outVars A) (by simp only [gate_mask])

def cold (C:AndCountCircuit n) (A:Finset (Fin n)) :=
  Finset.univ.filter fun i:Fin C.size=>C.gateVal A i=false

private theorem cold_expandable (C:AndCountCircuit n) (A:Finset (Fin n)) (i:Fin C.size)
    (hi:i∈cold C A) : Expandable C {U:Finset (Fin n) | U⊆A} i := by
 refine ⟨∅,∅,by simp,?_⟩
 intro U hU
 have off: C.gateVal A i=false := (Finset.mem_filter.mp hi).2
 have no : C.gateVal U i≠true := fun on=>Bool.eq_false_iff.mp off (gateVal_mono C hU i on)
 simp [signal,no]

private theorem cold_remove (A:Finset (Fin n)) (s:Nat) :
    ∀C:AndCountCircuit n,C.size=s → C.WellFormed →
      ∃D:AndCountCircuit n,D.WellFormed ∧ D.size+(cold C A).card≤C.size ∧
        ∀U⊆A,D.eval U=C.eval U := by
 induction s using Nat.strong_induction_on with
 | _ s ih =>
   intro C hs wf
   by_cases e:cold C A=∅
   · exact ⟨C,wf,by simp [e],fun _ _=>rfl⟩
   obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr e
   obtain ⟨C',f,wf',size,mono,ran,bare,sem⟩:=
     remove_one C {U:Finset (Fin n) | U⊆A} i wf (cold_expandable C A i hi)
   have sub : (cold C A).erase i ⊆ (cold C' A).image f := by
     intro j hj
     obtain ⟨ne,jc⟩:=Finset.mem_erase.mp hj
     obtain ⟨k,rfl⟩ := (ran j).mp ne
     refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
     rw [(sem A (show A⊆A from Finset.Subset.rfl)).2 k]
     exact (Finset.mem_filter.mp jc).2
   have le:((cold C A).erase i).card≤(cold C' A).card:=(Finset.card_le_card sub).trans Finset.card_image_le
   have erase:=Finset.card_erase_add_one hi
   obtain ⟨D,wD,bound,same⟩ := ih C'.size (by omega) C' rfl wf'
   exact ⟨D,wD,by omega,fun U hU=>(same U hU).trans (sem U hU).1⟩

theorem deleteCold (C:AndCountCircuit n) (wf:C.WellFormed) (A:Finset (Fin n)) :
    ∃D:AndCountCircuit n,D.WellFormed ∧ D.size+(cold C A).card≤C.size ∧
      ∀U,D.eval U=C.eval (U ∩ A) := by
 obtain ⟨D,wD,bound,same⟩:=cold_remove A C.size C rfl wf
 refine ⟨mask D A,mask_wf D A wD,bound,?_⟩
 intro U
 exact (eval_mask D A U).trans (same _ Finset.inter_subset_right)
end Pin
end PEqualNP.Outside.L_meta_8526_aux
