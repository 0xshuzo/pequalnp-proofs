import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.Peel

variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Rule (V : Type) := Finset V → Bool
abbrev Rail (V : Type) := Finset V → Finset V → Bool

def run (D : Rail V) (e : Nat) : Nat → Rule V
  | 0, x => decide (e ≤ x.card)
  | j+1, x => D x (Finset.univ.filter (fun i => run D e j (x.erase i) = true))

theorem erase_sub {a b : Finset V} (ab : a⊆b) (i : V) : a.erase i⊆b.erase i := by
  intro u hu
  have z := Finset.mem_erase.mp hu
  exact Finset.mem_erase.mpr ⟨z.1,ab z.2⟩

theorem monotone {D : Rail V}
    (mono : ∀ {a b t u},a⊆b → t⊆u → D a t=true → D b u=true) (e j : Nat) :
    ∀ {a b : Finset V},a⊆b → run D e j a=true → run D e j b=true := by
  induction j with
  | zero =>
    intro a b ab h
    exact decide_eq_true ((of_decide_eq_true h).trans (Finset.card_le_card ab))
  | succ j ih =>
    intro a b ab h
    apply mono ab _ h
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ih (erase_sub ab i) (Finset.mem_filter.mp hi).2⟩

theorem sides {D : Rail V} {f : Rule V}
    (inc : ∀ {a b},a⊆b → f a=true → f b=true)
    (diag : ∀ a,D a aᶜ=f a)
    (mono : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    (e j : Nat) :
    (∀ x,e≤x.card → f x=true → run D e j x=true) ∧
    (∀ y,y.card<e+j → f y=false → run D e j y=false) := by
  induction j with
  | zero =>
    constructor
    · intro x hx h
      exact decide_eq_true hx
    · intro y hy h
      exact decide_eq_false (by omega)
  | succ j ih =>
    constructor
    · intro x hx fx
      apply mono (a:=x) (t:=xᶜ) _ ((diag x).trans fx)
      intro i hi
      have absent:=Finset.mem_compl.mp hi
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by rw [Finset.erase_eq_of_notMem absent];exact ih.1 x hx fx⟩
    · intro y hy fy
      cases eq : run D e (j+1) y with
      | false => rfl
      | true =>
        have sub : Finset.univ.filter (fun i => run D e j (y.erase i)=true)⊆yᶜ := by
          intro i hi
          apply Finset.mem_compl.mpr
          intro iy
          have no : f (y.erase i)=false := by
            cases v : f (y.erase i) with
            | false => rfl
            | true => have bad:=inc (Finset.erase_subset i y) v; rw [fy] at bad; contradiction
          have pos:=Finset.card_pos.mpr ⟨i,iy⟩
          have w : (y.erase i).card < e+j := by rw [Finset.card_erase_of_mem iy];omega
          have a:=ih.2 (y.erase i) w no
          have b:=(Finset.mem_filter.mp hi).2
          rw [a] at b
          contradiction
        have bad:=mono sub eq
        rw [diag,fy] at bad
        contradiction

theorem agree {D : Rail V} {f : Rule V}
    (inc : ∀ {a b},a⊆b → f a=true → f b=true)
    (diag : ∀ a,D a aᶜ=f a)
    (mono : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    {e w : Nat} {x : Finset V} (low : e≤x.card) (high : x.card≤e+w) :
    run D e (w+1) x=f x := by
  have z:=sides inc diag mono e (w+1)
  cases h : f x with
  | false => exact z.2 x (by omega) h
  | true => exact z.1 x low h

end PEqualNP.Outside.L_clb_554_aux.Peel
