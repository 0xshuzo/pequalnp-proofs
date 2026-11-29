import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397.Pool
inductive Source (α β : Type) where
  | row : α → Source α β
  | col : β → Source α β
  | group : Finset β → Source α β
  deriving DecidableEq

variable {α β : Type} [DecidableEq α] [DecidableEq β]
def get (X : Finset α) (Y : Finset β) : Source α β → Bool
  | .row a => decide (a∈X)
  | .col b => decide (b∈Y)
  | .group V => decide (∃ b∈V, b∈Y)

def hit (E : Finset (α × β)) (X : Finset α) (Y : Finset β) :=
  ∃ p∈X, ∃ l∈Y, (p,l)∈E

def subsetRow (E : Finset (α × β)) (p : α) (V : Finset β) := ∀ b∈V, (p,b)∈E

theorem distinguishColumn [Fintype β] (E : Finset (α × β)) (p : α) (l : β)
    (t : Source α β) (groups : ∀ V, t=.group V → 2≤V.card → ¬subsetRow E p V)
    (yes : get {p} {l} t=true)
    (no : get {p} (Finset.univ.filter (fun b => (p,b)∉E)) t=false) :
    t=.col l ∨ t=.group {l} := by
  cases t with
  | row a =>
    change decide (a∈({p}:Finset α))=true at yes
    change decide (a∈({p}:Finset α))=false at no
    simp_all
  | col b =>
    have e : b=l := by simpa [get] using yes
    exact Or.inl (congrArg Source.col e)
  | group V =>
    have vl : l∈V := by simpa [get] using yes
    have sub : subsetRow E p V := by
      intro b bv
      by_contra h
      have t : get {p} (Finset.univ.filter (fun c => (p,c)∉E)) (.group V)=true :=
        decide_eq_true (show ∃ c∈V,c∈Finset.univ.filter (fun d => (p,d)∉E) from
          ⟨b,bv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
      rw [t] at no
      contradiction
    have card : V.card≤1 := by
      by_contra nc
      exact groups V rfl (by omega) sub
    have eq : V={l} := by
      ext b
      constructor
      · intro bv
        exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp card) b bv l vl)
      · simp only [Finset.mem_singleton]
        rintro rfl
        exact vl
    exact Or.inr (congrArg Source.group eq)

theorem otherRow (E : Finset (α × β))
    (sq : ∀ p q l k, p≠q → l≠k → ¬((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E))
    (p q : α) (ne : p ≠ q) (V : Finset β) (two : 2≤V.card) (rowq : subsetRow E q V) :
    ¬subsetRow E p V := by
  intro rowp
  obtain ⟨l,hl,k,hk,lk⟩ := Finset.one_lt_card.mp (show 1<V.card by omega)
  exact sq p q l k ne lk ⟨rowp l hl,rowp k hk,rowq l hl,rowq k hk⟩

variable {N : Nat}
def encoded (T : Fin N → Source α β) (X : Finset α) (Y : Finset β) : Fin N → Bool :=
  fun i => get X Y (T i)
def respects (F : (Fin N → Bool) → Bool) (S : Finset (Fin N)) :=
  ∀ x y, (∀ i∈S, x i=true → y i=true) → F x=true → F y=true

theorem requiredCol [Fintype β] (E : Finset (α × β)) (T : Fin N → Source α β)
    (F : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (resp : respects F S)
    (rep : ∀ X Y, F (encoded T X Y)=true ↔ hit E X Y) (p : α) (l : β) (edge : (p,l)∈E)
    (locality : ∀ i∈S, ∀ V, T i=.group V → 2≤V.card → ¬subsetRow E p V) :
    ∃ i∈S, T i=.col l ∨ T i=.group {l} := by
  classical
  let B := Finset.univ.filter (fun b => (p,b)∉E)
  have no : ¬hit E {p} B := by
    rintro ⟨a,ha,b,hb,ab⟩
    have e := Finset.mem_singleton.mp ha
    subst a
    exact (Finset.mem_filter.mp hb).2 ab
  have yes : hit E {p} {l} := ⟨p,by simp,l,by simp,edge⟩
  by_contra neg
  apply no
  apply (rep _ _).mp
  apply resp _ _ _ ((rep _ _).mpr yes)
  intro i hi positive
  cases h : get {p} B (T i) with
  | true => exact h
  | false =>
    exact False.elim (neg ⟨i,hi,distinguishColumn E p l (T i) (locality i hi) positive h⟩)

theorem requiredRow (E : Finset (α × β)) (T : Fin N → Source α β)
    (F : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (resp : respects F S)
    (rep : ∀ X Y, F (encoded T X Y)=true ↔ hit E X Y) (p : α) (l : β) (edge : (p,l)∈E) :
    ∃ i∈S, T i=.row p := by
  classical
  by_contra neg
  have no : ¬hit E ∅ {l} := by simp [hit]
  apply no
  apply (rep _ _).mp
  apply resp (encoded T {p} {l}) (encoded T ∅ {l}) _ ((rep {p} {l}).mpr ⟨p,by simp,l,by simp,edge⟩)
  intro i hi v
  change get {p} {l} (T i)=true at v
  change get ∅ {l} (T i)=true
  cases t : T i with
  | row a =>
    have eq : a=p := by simpa [t,get] using v
    exact False.elim (neg ⟨i,hi,eq ▸ t⟩)
  | col b => simpa only [t,get] using v
  | group U => simpa only [t,get] using v

end PEqualNP.Outside.L_meta_18397.Pool
