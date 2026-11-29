import PEqualNP.Defs
namespace GraphProduct
universe u v
variable {P : Type u} {L : Type v}
def hits (G : P → L → Prop) (x : P → Prop) (y : L → Prop) := ∃ p l, G p l ∧ x p ∧ y l

theorem twoGraphs (F D A B : P → L → Prop) (ext : ∀ p l, D p l → F p l) :
    (∀ x y, hits F x y ↔ hits D x y ∨ (hits A x y ∧ hits B x y)) ↔
    (∀ p l, F p l → D p l ∨ (A p l ∧ B p l)) ∧
    (∀ p l q m, A p l → ¬F p l → B q m → ¬F q m → F p m ∨ F q l) := by
  classical
  constructor
  · intro corr
    constructor
    · intro p l flag
      have sing (G : P → L → Prop) : hits G (·=p) (·=l) ↔ G p l := by
        constructor
        · rintro ⟨a,b,h,rfl,rfl⟩; exact h
        · intro h; exact ⟨_,_,h,rfl,rfl⟩
      simpa only [sing] using (corr (·=p) (·=l)).mp ((sing F).mpr flag)
    · intro p l q m ap np bq nq
      have ha : hits A (fun z=>z=p ∨ z=q) (fun z=>z=l ∨ z=m) :=
        ⟨p,l,ap,Or.inl rfl,Or.inl rfl⟩
      have hb : hits B (fun z=>z=p ∨ z=q) (fun z=>z=l ∨ z=m) :=
        ⟨q,m,bq,Or.inr rfl,Or.inr rfl⟩
      obtain ⟨a,b,h,pa,pb⟩ := (corr _ _).mpr (Or.inr ⟨ha,hb⟩)
      rcases pa with rfl|rfl <;> rcases pb with rfl|rfl
      · exact (np h).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (nq h).elim
  · rintro ⟨cover,cross⟩ x y
    constructor
    · rintro ⟨p,l,edge,hp,hl⟩
      rcases cover p l edge with d|⟨a,b⟩
      · exact Or.inl ⟨p,l,d,hp,hl⟩
      · exact Or.inr ⟨⟨p,l,a,hp,hl⟩,⟨p,l,b,hp,hl⟩⟩
    · rintro (⟨p,l,d,hp,hl⟩|⟨⟨p,l,a,hp,hl⟩,⟨q,m,b,hq,hm⟩⟩)
      · exact ⟨p,l,ext p l d,hp,hl⟩
      · by_cases f : F p l
        · exact ⟨p,l,f,hp,hl⟩
        by_cases g : F q m
        · exact ⟨q,m,g,hq,hm⟩
        rcases cross p l q m a f b g with h|h
        · exact ⟨p,m,h,hp,hm⟩
        · exact ⟨q,l,h,hq,hl⟩
end GraphProduct
namespace GraphProduct
variable {P L : Type}
def Mon {P L : Type} (C : Set P → Set L → Prop) :=
  ∀ x y x' y', x ⊆ x' → y ⊆ y' → C x y → C x' y'
def shadow (C : Set P → Set L → Prop) (p : P) (l : L) := C {p} {l}

theorem arbitraryProduct (F : P → L → Prop) (A B : Set P → Set L → Prop)
    (ma : Mon A) (mb : Mon B) (safe : ∀ x y, A x y → B x y → hits F (fun p => p ∈ x) (fun l => l ∈ y)) :
    ∀ p l q m, shadow A p l → ¬F p l → shadow B q m → ¬F q m → F p m ∨ F q l := by
  intro p l q m ap np bq nq
  have a : A ({p,q} : Set P) ({l,m} : Set L) :=
    ma _ _ _ _ (by intro k hk; simp only [Set.mem_singleton_iff] at hk; simp [hk])
      (by intro k hk; simp only [Set.mem_singleton_iff] at hk; simp [hk]) ap
  have b : B ({p,q} : Set P) ({l,m} : Set L) :=
    mb _ _ _ _ (by intro k hk; simp only [Set.mem_singleton_iff] at hk; simp [hk])
      (by intro k hk; simp only [Set.mem_singleton_iff] at hk; simp [hk]) bq
  obtain ⟨u,v,h,hu,hv⟩ := safe _ _ a b
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (np h).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (nq h).elim
end GraphProduct
