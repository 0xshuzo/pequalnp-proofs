import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17267.Paths
open Finset PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
abbrev Edges (n m : Nat) := Finset (Fin n × Fin m)
def Linear {n m} (E : Edges n m) := ∀ a b i j, a ≠ b → i ≠ j →
  ¬ ((a,i) ∈ E ∧ (a,j) ∈ E ∧ (b,i) ∈ E ∧ (b,j) ∈ E)
def Flags {n m} (E : Edges n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1) = true ∧ x (Fin.natAdd n e.2) = true)
def Budget {n m} (E : Edges n m) (s : Nat) := ∃ A : Finset (Fin n), ∃ B : Finset (Fin m),
  (∀ e∈E, e.1∈A ∨ e.2∈B) ∧ E.card+A.card+B.card ≤ s+1
def Ends {n m} (E : Edges n m) : Finset (Fin (n+m)) := E.biUnion fun e =>
  {Fin.castAdd m e.1,Fin.natAdd n e.2}
def NoStar {n m} (E : Edges n m) := ¬∃ A B : Edges n m, ∃ v : Fin (n+m),
  A.Nonempty ∧ A∪B=E ∧ Disjoint (Ends A) (Ends B) ∧
  ∀ e∈A, Fin.castAdd m e.1=v ∨ Fin.natAdd n e.2=v
def PathCover {n m} (E : Edges n m) := ∀ e∈E, ∃ a b i j, a≠b ∧ i≠j ∧
  (a,i)∈E ∧ (a,j)∈E ∧ (b,j)∈E ∧ (e=(a,i) ∨ e=(a,j) ∨ e=(b,j))
theorem sep {n m} (a : Fin n) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd n b := by
  intro eq
  have z := congrArg Fin.val eq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at z
  have := a.isLt
  omega
theorem path_noStar {n m} {E : Edges n m} (h : PathCover E) : NoStar E := by
  rintro ⟨A,B,v,⟨e,he⟩,hu,hd,center⟩
  have propagate (r : Fin n × Fin m) (hr : r∈A) (s : Fin n × Fin m) (hs : s∈E) (close : r.1=s.1 ∨ r.2=s.2) : s∈A := by
    rw [←hu, mem_union] at hs
    rcases hs with hs|hs
    · exact hs
    · exfalso
      rcases close with f|f
      · exact (Finset.disjoint_left.mp hd)
          (show Fin.castAdd m r.1∈Ends A from mem_biUnion.mpr ⟨r,hr,by simp⟩)
          (show Fin.castAdd m r.1∈Ends B from mem_biUnion.mpr ⟨s,hs,by simp [f]⟩)
      · exact (Finset.disjoint_left.mp hd)
          (show Fin.natAdd n r.2∈Ends A from mem_biUnion.mpr ⟨r,hr,by simp⟩)
          (show Fin.natAdd n r.2∈Ends B from mem_biUnion.mpr ⟨s,hs,by simp [f]⟩)
  have hE : e∈E := hu ▸ mem_union_left _ he
  obtain ⟨a,b,i,j,ab,ij,ai,aj,bj,loc⟩ := h e hE
  have middle : (a,j)∈A := by
    rcases loc with rfl|rfl|rfl
    · exact propagate _ he _ aj (.inl rfl)
    · exact he
    · exact propagate _ he _ aj (.inr rfl)
  have one := center _ (propagate _ middle _ ai (.inl rfl))
  have two := center _ (propagate _ middle _ bj (.inr rfl))
  rcases one with h1|h1 <;> rcases two with h2|h2
  · exact ab (Fin.castAdd_inj.mp (h1.trans h2.symm))
  · exact sep a j (h1.trans h2.symm)
  · exact sep b i (h2.trans h1.symm)
  · have z := congrArg Fin.val (h1.trans h2.symm)
    change n+i.val=n+j.val at z
    exact ij (Fin.ext (by omega))

theorem touches {n m} (E : Edges n m) (p : Fin n) :
    Fin.castAdd m p∈Ends E ↔ ∃ j,(p,j)∈E := by
  constructor
  · intro h
    obtain ⟨⟨q,j⟩,he,hr⟩ := mem_biUnion.mp h
    simp only [mem_insert,mem_singleton] at hr
    have eq : p=q := Fin.castAdd_inj.mp (hr.resolve_right (sep p j))
    subst q
    exact ⟨j,he⟩
  · rintro ⟨j,h⟩
    exact mem_biUnion.mpr ⟨(p,j),h,by simp⟩
theorem ctouches {n m} (E : Edges n m) (j : Fin m) :
    Fin.natAdd n j∈Ends E ↔ ∃ p,(p,j)∈E := by
  constructor
  · intro h
    obtain ⟨⟨p,k⟩,he,hr⟩ := mem_biUnion.mp h
    simp only [mem_insert,mem_singleton] at hr
    have eq := congrArg Fin.val (hr.resolve_left (sep p j).symm)
    have e : j=k := Fin.ext (by change n+j.val=n+k.val at eq; omega)
    subst k
    exact ⟨p,he⟩
  · rintro ⟨p,h⟩
    exact mem_biUnion.mpr ⟨(p,j),h,by simp⟩

theorem noStar_paths {n m} {E : Edges n m} (ok : NoStar E) : PathCover E := by
  classical
  rintro ⟨a,i⟩ he
  have rowEsc : ∃ j b,(a,j)∈E ∧ (b,j)∈E ∧ b≠a := by
    by_contra! h
    let A := E.filter (fun e => e.1=a)
    let B := E.filter (fun e => e.1≠a)
    apply ok
    refine ⟨A,B,Fin.castAdd m a,⟨(a,i),by simpa [A] using he⟩,?_,?_,?_⟩
    · ext e; simp [A,B]; tauto
    · apply Finset.disjoint_left.mpr
      intro z
      refine Fin.addCases (motive:=fun z => z∈Ends A → z∉Ends B) ?_ ?_ z
      · intro r ha hb
        obtain ⟨c,ac⟩ := (touches A r).1 ha
        obtain ⟨d,bd⟩ := (touches B r).1 hb
        exact (mem_filter.mp bd).2 (mem_filter.mp ac).2
      · intro j ha hb
        obtain ⟨r,ar⟩ := (ctouches A j).1 ha
        obtain ⟨s,bs⟩ := (ctouches B j).1 hb
        obtain ⟨ar,ra⟩ := mem_filter.mp ar
        have rEq : r=a := ra
        subst r
        exact (mem_filter.mp bs).2 (h j s ar (mem_filter.mp bs).1)
    · intro e ha
      exact Or.inl (congrArg (Fin.castAdd m) (mem_filter.mp ha).2)
  have colEsc : ∃ b j,(b,i)∈E ∧ (b,j)∈E ∧ j≠i := by
    by_contra! h
    let A := E.filter (fun e => e.2=i)
    let B := E.filter (fun e => e.2≠i)
    apply ok
    refine ⟨A,B,Fin.natAdd n i,⟨(a,i),by simpa [A] using he⟩,?_,?_,?_⟩
    · ext e; simp [A,B]; tauto
    · apply Finset.disjoint_left.mpr
      intro z
      refine Fin.addCases (motive:=fun z => z∈Ends A → z∉Ends B) ?_ ?_ z
      · intro r ha hb
        obtain ⟨j,ar⟩ := (touches A r).1 ha
        obtain ⟨k,bs⟩ := (touches B r).1 hb
        obtain ⟨ar,ji⟩ := mem_filter.mp ar
        have jEq : j=i := ji
        subst j
        exact (mem_filter.mp bs).2 (h r k ar (mem_filter.mp bs).1)
      · intro j ha hb
        obtain ⟨p,ac⟩ := (ctouches A j).1 ha
        obtain ⟨q,bd⟩ := (ctouches B j).1 hb
        exact (mem_filter.mp bd).2 (mem_filter.mp ac).2
    · intro e ha
      exact Or.inr (congrArg (Fin.natAdd n) (mem_filter.mp ha).2)
  obtain ⟨j,b,aj,bj,ba⟩ := rowEsc
  obtain ⟨c,k,ci,ck,ki⟩ := colEsc
  by_cases ji : j=i
  · subst j
    by_cases ca : c=a
    · subst c
      exact ⟨a,b,k,i,ba.symm,ki,ck,he,bj,Or.inr (Or.inl rfl)⟩
    · exact ⟨c,a,k,i,ca,ki,ck,ci,he,Or.inr (Or.inr rfl)⟩
  · exact ⟨a,b,i,j,ba.symm,ji.symm,he,aj,bj,Or.inl rfl⟩
end PEqualNP.Outside.L_meta_17267.Paths
