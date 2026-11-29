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

namespace Median9737
variable {P L : Type}
def Linear (E : P → L → Prop) := ∀ {r s l m}, E r l → E r m → E s l → E s m → r = s ∨ l = m

/-- A raw pivot t and a true singleton q on one side of a safe median.
A and B below record only false dyads; A discards the raw q's own dyads. -/
theorem grid (E A B : P → L → Prop) (t : L) (q : P)
    (linear : Linear E) (base : E q t)
    (wA : ∀ {r l}, A r l → r ≠ q ∧ ¬ E r l ∧ E r t)
    (wB : ∀ {x m}, B x m → ¬ E x m ∧ E x t ∧ E q m)
    (cross : ∀ {r l x m}, A r l → B x m → E r m ∨ E x l)
    (ap : ∃ r l, A r l) (bp : ∃ x m, B x m) :
    ∃ x, x ≠ q ∧ E x t ∧ (∀ y m, B y m → y = x ∧ m ≠ t ∧ E q m) ∧
      (∀ r l, A r l → r ≠ x ∧ l ≠ t ∧ E x l) := by
  obtain ⟨r,l,ha⟩ := ap
  obtain ⟨x,m,hb⟩ := bp
  have link : ∀ {a i y j}, A a i → B y j → E y i := by
    intro a i y j ahi byj
    obtain ⟨aq,_,at'⟩ := wA ahi
    obtain ⟨nyj,yt,qj⟩ := wB byj
    rcases cross ahi byj with aj | yi
    · rcases linear at' aj base qj with h | h
      · exact (aq h).elim
      · exact (nyj (h ▸ yt)).elim
    · exact yi
  obtain ⟨nxm,xt,qm⟩ := wB hb
  refine ⟨x, (by intro h; subst x; exact nxm qm), xt, ?_, ?_⟩
  · intro y j hy
    obtain ⟨nyj,yt,qj⟩ := wB hy
    refine ⟨?_, (by intro h; subst j; exact nyj yt), qj⟩
    rcases linear yt (link ha hy) xt (link ha hb) with eq | eq
    · exact eq
    · exact ((wA ha).2.1 (eq ▸ (wA ha).2.2)).elim
  · intro a i h
    have xi := link h hb
    refine ⟨?_, ?_, xi⟩
    · intro ax
      subst a
      exact (wA h).2.1 xi
    · intro it'
      subst i
      exact (wA h).2.1 (wA h).2.2
end Median9737

namespace Median9737
open GraphProduct
variable {P L : Type}
def vote (p a b : Prop) := (p ∧ a) ∨ (p ∧ b) ∨ (a ∧ b)
theorem actual (E : P → L → Prop) (A B : Set P → Set L → Prop)
    (t : L) (q : P) (linear : Linear E) (ma : Mon A) (mb : Mon B)
    (safe : ∀ x y, vote (t ∈ y) (A x y) (B x y) → hits E (· ∈ x) (· ∈ y))
    (single : A {q} ∅)
    (ap : ∃ r l, r ≠ q ∧ ¬E r l ∧ shadow A r l)
    (bp : ∃ x m, ¬E x m ∧ shadow B x m) :
    ∃ x, x ≠ q ∧ E x t ∧
      (∀ y m, ¬E y m → shadow B y m → y = x ∧ m ≠ t ∧ E q m) ∧
      (∀ r l, r ≠ q → ¬E r l → shadow A r l → r ≠ x ∧ l ≠ t ∧ E x l) := by
  classical
  have qa (x : Set P) (y : Set L) (hq : q ∈ x) : A x y :=
    ma _ _ _ _ (by simpa using hq) (Set.empty_subset _) single
  have base : E q t := by
    obtain ⟨r,l,e,hr,hl⟩ := safe {q} {t} (Or.inl ⟨by simp, qa _ _ (by simp)⟩)
    simp only [Set.mem_singleton_iff] at hr hl
    simpa [hr,hl] using e
  have own (C : Set P → Set L → Prop) (mc : Mon C)
      (active : ∀ x y, t ∈ y → C x y → hits E (· ∈ x) (· ∈ y))
      {r l} (ne : ¬E r l) (sh : shadow C r l) : E r t := by
    have c : C {r} ({l,t} : Set L) :=
      mc _ _ _ _ (fun _ h => h) (by intro u hu; simp only [Set.mem_singleton_iff] at hu; simp [hu]) sh
    obtain ⟨a,b,e,ha,hb⟩ := active {r} {l,t} (by simp) c
    change a ∈ ({r} : Set P) at ha
    change b ∈ ({l,t} : Set L) at hb
    simp only [Set.mem_singleton_iff] at ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    subst a
    rcases hb with h|h
    · exact (ne (h ▸ e)).elim
    · exact h ▸ e
  have partner {r l} (ne : ¬E r l) (sh : shadow B r l) : E q l := by
    have b : B ({r,q} : Set P) {l} :=
      mb _ _ _ _ (by intro u hu; simp only [Set.mem_singleton_iff] at hu; simp [hu]) (fun _ h => h) sh
    obtain ⟨a,j,e,ha,hj⟩ := safe {r,q} {l} (Or.inr (Or.inr ⟨qa _ _ (by simp),b⟩))
    change a ∈ ({r,q} : Set P) at ha
    change j ∈ ({l} : Set L) at hj
    simp only [Set.mem_singleton_iff] at hj
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    subst j
    rcases ha with h|h
    · exact (ne (h ▸ e)).elim
    · exact h ▸ e
  let AA := fun r l => r ≠ q ∧ ¬ E r l ∧ shadow A r l
  let BB := fun r l => ¬E r l ∧ shadow B r l
  have wa : ∀ {r l}, AA r l → r ≠ q ∧ ¬E r l ∧ E r t := by
    rintro r l ⟨neq,notE,s⟩
    exact ⟨neq,notE,own A ma (fun x y a b => safe x y (Or.inl ⟨a,b⟩)) notE s⟩
  have wb : ∀ {r l}, BB r l → ¬E r l ∧ E r t ∧ E q l := by
    rintro r l ⟨notE,s⟩
    exact ⟨notE,own B mb (fun x y a b => safe x y (Or.inr (Or.inl ⟨a,b⟩))) notE s,partner notE s⟩
  have cross := arbitraryProduct E A B ma mb (fun x y a b => safe x y (Or.inr (Or.inr ⟨a,b⟩)))
  obtain ⟨x,eq,xt,left,right⟩ := grid E AA BB t q linear base wa wb
    (fun a b => cross _ _ _ _ a.2.2 a.2.1 b.2 b.1) ap bp
  exact ⟨x,eq,xt,fun y m n b => left y m ⟨n,b⟩,fun r l ne n a => right r l ⟨ne,n,a⟩⟩
end Median9737
