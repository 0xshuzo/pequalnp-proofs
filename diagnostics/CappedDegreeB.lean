import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_465_aux.Activity

def therm (z : ℕ) (i : ℕ) : Bool := decide (i<z)

def binaryBank : ℕ → (ℕ → Bool) → List Bool
  | 0, _ => []
  | b+1, u =>
    let m:=2^b
    let g:= !(u (m-1))
    g :: binaryBank b (fun j => u (m+j) || (u j && g))

def digitCode : ℕ → ℕ → List Bool
  | 0, _ => []
  | b+1, z =>
    let m:=2^b
    decide (z<m) :: digitCode b (if z<m then z else z-m)

theorem mid_bit (m z : ℕ) (hm : 0<m) :
    (!(therm z (m-1))) = decide (z<m) := by
  by_cases h : z<m
  · have h' : ¬m-1<z := by omega
    simp [therm,h,h']
  · have h' : m-1<z := by omega
    simp [therm,h,h']

theorem compress (m z : ℕ) (hm : 0<m) :
    (fun j=>therm z (m+j) || (therm z j && !(therm z (m-1)))) =
      therm (if z<m then z else z-m) := by
  funext j
  rw [mid_bit _ _ hm]
  by_cases h : z<m
  · have h' : ¬m+j<z := by omega
    simp [h,therm,h']
  · have h' : m+j<z ↔ j<z-m := by omega
    simp [h,therm,h']

theorem bank_correct (b z : ℕ) : binaryBank b (therm z)=digitCode b z := by
  induction b generalizing z with
  | zero => rfl
  | succ b ih =>
    have pos : 0<2^b:=by positivity
    simp only [binaryBank,digitCode]
    rw [compress _ _ pos,mid_bit _ _ pos,ih]

theorem code_inj (b x y : ℕ) (hx : x<2^b) (hy : y<2^b) (eq : digitCode b x=digitCode b y) :
    x=y := by
  induction b generalizing x y with
  | zero => simp at hx hy; omega
  | succ b ih =>
    have pos : 0<2^b:=by positivity
    simp only [digitCode,List.cons.injEq] at eq
    rw [pow_succ] at hx hy
    by_cases xx : x<2^b <;> by_cases yy : y<2^b
    · exact ih _ _ xx yy (by simpa only [xx,yy,ite_true] using eq.2)
    · simp [xx,yy] at eq
    · simp [xx,yy] at eq
    · have := ih (x-2^b) (y-2^b) (by omega) (by omega)
        (by simpa only [xx,yy,ite_false] using eq.2)
      omega

noncomputable def active {α : Type} [Fintype α] (G : α→α→Prop) : Finset α := by
  classical
  exact Finset.univ.filter (fun x=> ∃y,G x y)

def fill {α : Type} [DecidableEq α] (G : α→α→Prop) (A : Finset α) (x y : α) : Prop :=
  G x y ∨ (x∈A ∧ y∈A ∧ x≠y)

theorem mem_active {α : Type} [Fintype α] (G : α→α→Prop) (x : α) :
    x∈active G ↔ ∃y,G x y := by
  classical
  exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩⟩

theorem active_fill {α : Type} [Fintype α] [DecidableEq α] (G : α→α→Prop) (A : Finset α)
    (two : 2≤A.card) : active (fill G A)=active G ∪ A := by
  classical
  apply Finset.ext
  intro x
  rw [Finset.mem_union,mem_active,mem_active]
  change (∃y,G x y ∨ (x∈A ∧ y∈A ∧ x≠y)) ↔ (∃y,G x y) ∨ x∈A
  constructor
  · rintro ⟨y,old|new⟩
    · exact Or.inl ⟨y,old⟩
    · exact Or.inr new.1
  · rintro (⟨y,hy⟩|hx)
    · exact ⟨y,Or.inl hy⟩
    · obtain ⟨c,hc,d,hd,cd⟩:=Finset.one_lt_card.mp two
      by_cases xc : x=c
      · exact ⟨d,Or.inr ⟨hx,hd,fun e=>cd (xc.symm.trans e)⟩⟩
      · exact ⟨c,Or.inr ⟨hx,hc,xc⟩⟩

theorem poisoned {α : Type} [Fintype α] [DecidableEq α] (G : α→α→Prop) (A : Finset α)
    (q b : ℕ) (two : 2≤q) (card : A.card=q)
    (space : Fintype.card α/q<2^b) (isolated : Disjoint (active G) A) :
    binaryBank b (therm ((active (fill G A)).card/q)) ≠
      binaryBank b (therm ((active G).card/q)) := by
  intro same
  rw [bank_correct,bank_correct] at same
  have bound (H : α→α→Prop) : (active H).card/q<2^b :=
    lt_of_le_of_lt (Nat.div_le_div_right (Finset.card_le_univ _)) space
  have eq:=code_inj _ _ _ (bound _) (bound _) same
  rw [active_fill _ _ (by omega),Finset.card_union_of_disjoint isolated,card,
    Nat.add_div_right _ (by omega : 0<q)] at eq
  omega


noncomputable def neighbors {α : Type} [Fintype α] (G : α→α→Prop) (x : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun y=>G x y)

theorem mem_neighbors {α : Type} [Fintype α] (G : α→α→Prop) (x y : α) :
    y∈neighbors G x ↔ G x y := by
  classical
  exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ y,h⟩⟩

noncomputable def mass {α : Type} [Fintype α] (G : α→α→Prop) (H : ℕ) : ℕ :=
  ∑ x, min H (neighbors G x).card

theorem mass_bound {α : Type} [Fintype α] (G : α→α→Prop) (H : ℕ) :
    mass G H≤Fintype.card α*H := by
  classical
  calc mass G H ≤ ∑ _x : α, H := Finset.sum_le_sum (fun _ _=>Nat.min_le_left _ _)
       _ = Fintype.card α*H := by simp

theorem degree_fill {α : Type} [Fintype α] [DecidableEq α] (G : α→α→Prop) (A : Finset α)
    (indep : ∀ x∈A,∀y∈A,¬G x y) (x : α) :
    (neighbors (fill G A) x).card=(neighbors G x).card+(if x∈A then A.card-1 else 0) := by
  classical
  by_cases hx : x∈A
  · have eq : neighbors (fill G A) x=neighbors G x ∪ A.erase x := by
      apply Finset.ext
      intro y
      rw [Finset.mem_union,mem_neighbors,mem_neighbors,Finset.mem_erase]
      simp only [fill,hx,true_and]
      constructor
      · rintro (old|⟨mem,ne⟩)
        · exact Or.inl old
        · exact Or.inr ⟨Ne.symm ne,mem⟩
      · rintro (old|⟨ne,mem⟩)
        · exact Or.inl old
        · exact Or.inr ⟨mem,Ne.symm ne⟩
    have dis : Disjoint (neighbors G x) (A.erase x) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      exact indep x hx y (Finset.mem_erase.mp hz).2 ((mem_neighbors _ _ _).mp hy)
    rw [eq,Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem hx,if_pos hx]
  · have eq : neighbors (fill G A) x=neighbors G x := by
      apply Finset.ext
      intro y
      rw [mem_neighbors,mem_neighbors]
      simp [fill,hx]
    simp [eq,hx]

theorem mass_fill {α : Type} [Fintype α] [DecidableEq α] (G : α→α→Prop) (A : Finset α)
    (D : ℕ) (indep : ∀x∈A,∀y∈A,¬G x y) (small : ∀x∈A,(neighbors G x).card≤D) :
    mass (fill G A) (D+(A.card-1))=mass G (D+(A.card-1))+A.card*(A.card-1) := by
  classical
  let H := D+(A.card-1)
  have point (x : α) : min H (neighbors (fill G A) x).card =
      min H (neighbors G x).card+(if x∈A then A.card-1 else 0) := by
    rw [degree_fill G A indep]
    by_cases xx : x∈A
    · have sm:=small x xx
      have lt1 : (neighbors G x).card+(A.card-1)≤H := by dsimp [H]; omega
      have lt2 : (neighbors G x).card≤H := by dsimp [H]; omega
      simp only [xx,if_true,Nat.min_eq_right lt1,Nat.min_eq_right lt2]
    · simp [xx]
  unfold mass
  change (∑x,min H (neighbors (fill G A) x).card) = _
  rw [Finset.sum_congr rfl (fun x _=>point x),Finset.sum_add_distrib]
  congr 1
  simp

theorem capped_poison {α : Type} [Fintype α] [DecidableEq α] (G : α→α→Prop) (A : Finset α)
    (q D b : ℕ) (two : 2≤q) (card : A.card=q) (indep : ∀x∈A,∀y∈A,¬G x y)
    (small : ∀x∈A,(neighbors G x).card≤D)
    (space : Fintype.card α*(D+(q-1))/(q*(q-1))<2^b) :
    binaryBank b (therm (mass (fill G A) (D+(q-1))/(q*(q-1)))) ≠
      binaryBank b (therm (mass G (D+(q-1))/(q*(q-1)))) := by
  intro same
  have pos : 0<q*(q-1):=Nat.mul_pos (by omega) (by omega)
  have bound (F : α→α→Prop) : mass F (D+(q-1))/(q*(q-1))<2^b :=
    lt_of_le_of_lt (Nat.div_le_div_right (mass_bound F _)) space
  rw [bank_correct,bank_correct] at same
  have eq:=code_inj _ _ _ (bound _) (bound _) same
  have bump:=mass_fill G A D indep small
  rw [card] at bump
  rw [bump,Nat.add_div_right _ pos] at eq
  omega

end PEqualNP.Outside.L_clb_465_aux.Activity
