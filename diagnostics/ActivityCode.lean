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
    !(therm z (m-1)) = decide (z<m) := by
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

theorem active_fill {α : Type} [Fintype α] [DecidableEq α] (G : α→α→Prop) (A : Finset α)
    (two : 2≤A.card) : active (fill G A)=active G ∪ A := by
  classical
  ext x
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,fill]
  constructor
  · rintro ⟨y,old|new⟩
    · exact Or.inl ⟨y,old⟩
    · exact Or.inr new.1
  · rintro (⟨y,hy⟩|hx)
    · exact ⟨y,Or.inl hy⟩
    · obtain ⟨c,hc,d,hd,cd⟩:=Finset.one_lt_card.mp two
      by_cases xc : x=c
      · exact ⟨d,Or.inr ⟨hx,hd,xc ▸ cd⟩⟩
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

end PEqualNP.Outside.L_clb_465_aux.Activity
