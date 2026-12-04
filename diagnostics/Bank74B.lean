import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.Transpose
open Finset
inductive Bank
  | finish (reads : Finset (ℕ × ℕ))
  | join (wire left right : ℕ) (tail : Bank)
def update (x : ℕ→Prop) (w a b : ℕ) (i : ℕ) : Prop :=
  if i=w then x a ∨ x b else x i
def eval (x y : ℕ→Prop) : Bank → Prop
  | .finish E => ∃ e∈E,x e.1 ∧ y e.2
  | .join w a b t => eval (update x w a b) y t
def back (d : ℕ→Prop) (w a b i : ℕ) := (i≠w ∧ d i) ∨ ((i=a ∨ i=b) ∧ d w)
def reverse (y : ℕ→Prop) : Bank→ℕ→Prop
  | .finish E, i => ∃ e∈E, e.1=i ∧ y e.2
  | .join w a b t, i => back (reverse y t) w a b i

theorem dual (B : Bank) (x y : ℕ→Prop) : eval x y B ↔ ∃ i,x i ∧ reverse y B i := by
  induction B generalizing x with
  | finish E =>
    constructor
    · rintro ⟨e,he,hx,hy⟩;exact ⟨e.1,hx,e,he,rfl,hy⟩
    · rintro ⟨i,h,⟨e,he,rfl,hy⟩⟩;exact ⟨e,he,h,hy⟩
  | join w a b t ih =>
    rw [eval,ih]
    constructor
    · rintro ⟨i,hi,hy⟩
      by_cases eq : i=w
      · subst i
        rcases (show x a ∨ x b by simpa [update] using hi) with left|right
        · exact ⟨a,left,Or.inr ⟨Or.inl rfl,hy⟩⟩
        · exact ⟨b,right,Or.inr ⟨Or.inr rfl,hy⟩⟩
      · exact ⟨i,by simpa [update,eq] using hi,Or.inl ⟨eq,hy⟩⟩
    · rintro ⟨i,hx,h⟩
      rcases h with ⟨ne,hy⟩|⟨rfl|rfl,hy⟩
      · exact ⟨i,by simpa [update,ne] using hx,hy⟩
      · exact ⟨w,by simpa [update] using (Or.inl hx : x i ∨ x b),hy⟩
      · exact ⟨w,by simpa [update] using (Or.inr hx : x a ∨ x i),hy⟩

def spread (d : Finset ℕ) (w a b : ℕ) := if w∈d then insert b (insert a (d.erase w)) else d
def live : Bank → Finset ℕ
  | .finish E => E.image Prod.fst
  | .join w a b t => spread (live t) w a b
theorem supported (B : Bank) (y : ℕ→Prop) (i : ℕ) (h : reverse y B i) : i∈live B := by
  induction B generalizing i with
  | finish E =>
    obtain ⟨e,he,rfl,_⟩:=h;exact Finset.mem_image_of_mem _ he
  | join w a b t ih =>
    change i∈spread (live t) w a b
    change back _ _ _ _ _ at h
    rcases h with ⟨ne,hi⟩|⟨e,hw⟩
    · have hp:=ih _ hi
      by_cases u : w∈live t <;> simp [spread,u,ne,hp]
    · have u:=ih _ hw
      rcases e with rfl|rfl <;> simp [spread,u]

def extra (i : ℕ) (S : Finset ℕ) : ℕ := if i∈S then 1 else 0
def mergeCost (S : Finset ℕ) (w a b : ℕ) :=
  if w∈S then extra a (S.erase w) + extra b (insert a (S.erase w)) else 0
theorem insertFee (i : ℕ) (S : Finset ℕ) : (insert i S).card+extra i S=S.card+1 := by
  by_cases h : i∈S <;> simp [extra,h]
theorem ledger (d : Finset ℕ) (w a b : ℕ) :
    (spread d w a b).card+mergeCost d w a b=d.card+extra w d := by
  by_cases h : w∈d
  · have x:=insertFee a (d.erase w)
    have y:=insertFee b (insert a (d.erase w))
    have z:=Finset.card_erase_add_one h
    simp only [spread,mergeCost,if_pos h,extra,if_pos h] at ⊢
    unfold extra at x y
    omega
  · simp [spread,mergeCost,extra,h]
def inputs : Bank→ℕ
  | .finish E => E.card
  | .join _ _ _ t => inputs t
def gates : Bank→ℕ
  | .finish _ => 0
  | .join _ _ _ t => gates t+1
def charge : Bank→ℕ
  | .finish E => E.card-(E.image Prod.fst).card
  | .join w a b t => charge t+mergeCost (live t) w a b
theorem charge_bound (B : Bank) : charge B + (live B).card ≤ inputs B+gates B := by
  induction B with
  | finish E =>
    have h := Finset.card_image_le (s:=E) (f:=Prod.fst)
    change E.card-(E.image Prod.fst).card+(E.image Prod.fst).card≤E.card+0
    omega
  | join w a b t ih =>
    have h:=ledger (live t) w a b
    have q : extra w (live t)≤1 := by unfold extra;split <;> omega
    change charge t+mergeCost (live t) w a b+(spread (live t) w a b).card ≤ inputs t+(gates t+1)
    omega
end PEqualNP.Outside.L_meta_9838.Transpose
namespace PEqualNP.Outside.L_meta_9838.Transpose
open Finset
abbrev V := Fin 20
def board : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def edge (r c : V) := board[r.val]!.testBit c.val=true
theorem boardRule : (∀r:V, edge r r) ∧ (∀ r s : V,r≠s → ¬(edge r s ∧ edge s r)) := by
  unfold edge
  decide +kernel
def entries : Bank→Finset (ℕ×ℕ)
  | .finish E => E
  | .join _ _ _ t => entries t
def forward (x : ℕ→Prop) : Bank→ℕ→Prop
  | .finish _ => x
  | .join w a b t => forward (update x w a b) t
theorem countE (B : Bank) : (entries B).card=inputs B := by
  induction B with
  | finish _ => rfl
  | join _ _ _ _ ih => exact ih
theorem factored (B : Bank) (x y : ℕ→Prop) :
    eval x y B ↔ ∃ e∈entries B, forward x B e.1 ∧ y e.2 := by
  induction B generalizing x with
  | finish _ => rfl
  | join _ _ _ _ ih => exact ih _
def needle (c : V) (i : ℕ) := i=c.val
def Represents (B : Bank) (a : (V→Prop)→ℕ→Prop) :=
  ∀ (X : V→Prop) (c : V), eval (needle c) (a X) B ↔ ∃ r, X r ∧ edge r c
theorem coefficients {B : Bank} {a : (V→Prop)→ℕ→Prop} (rep : Represents B a)
    (X : V→Prop) (c : V) : reverse (a X) B c.val ↔ ∃ r,X r ∧ edge r c := by
  rw [←rep X c,dual]
  simp [needle]
theorem bound74 {B : Bank} {a : (V→Prop)→ℕ→Prop} (rep : Represents B a)
    (arows : ℕ) (budget : arows+gates B+inputs B+(inputs B-1)≤113) :
    arows+charge B≤74 := by
  classical
  let singleton := fun (r:V) (s:V) => s=r
  have yes (r : V) : eval (needle r) (a (singleton r)) B :=
    (rep _ _).mpr ⟨r,rfl,boardRule.1 r⟩
  choose pick mem fx ay using fun r => (factored B _ _).mp (yes r)
  have link (r s : V) (eq : pick r=pick s) : edge r s := by
    have e : eval (needle s) (a (singleton r)) B :=
      (factored B _ _).mpr ⟨pick r,mem r,eq ▸ fx s,ay r⟩
    obtain ⟨u,h,ok⟩:=(rep _ _).mp e
    change u=r at h
    exact h ▸ ok
  have inj : Function.Injective pick := by
    intro r s eq
    by_contra ne
    exact boardRule.2 r s ne ⟨link r s eq,link s r eq.symm⟩
  let lift (r : V) : ↑(entries B) := ⟨pick r,mem r⟩
  have inj' : Function.Injective lift := fun _ _ he => inj (congrArg Subtype.val he)
  have m := Fintype.card_le_of_injective lift inj'
  have taps : 20 ≤ inputs B := by
    rw [←countE,←Fintype.card_coe]
    exact m
  have active (r : V) : r.val∈live B := by
    obtain ⟨i,hi,hy⟩ := (dual B _ _).mp (yes r)
    change i=r.val at hi
    exact hi ▸ supported B _ _ hy
  let used (r : V) : ↑(live B) := ⟨r.val,active r⟩
  have ui : Function.Injective used := fun _ _ he => Fin.ext (congrArg Subtype.val he)
  have m2:=Fintype.card_le_of_injective used ui
  have needed : 20 ≤ (live B).card := by rw [←Fintype.card_coe];exact m2
  have bound:=charge_bound B
  omega
end PEqualNP.Outside.L_meta_9838.Transpose
