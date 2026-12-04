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
