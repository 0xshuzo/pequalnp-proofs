import PEqualNP.Outside.L_meta_5670
import PEqualNP.Outside.L_meta_9752

namespace Ear9838
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_5670

def pinned {n : Nat} (f : (Fin n → Bool) → Bool) (p : Fin n) (b : Bool) :=
  fun x => f (Function.update x p b)
def flips {n : Nat} (f : (Fin n → Bool) → Bool) (p : Fin n) :=
  ∃ x, f (Function.update x p (!(x p))) ≠ f x
def varies {n : Nat} (f : (Fin n → Bool) → Bool) := ∃ x y, f x ≠ f y

theorem one {n m k : Nat} (f : (Fin (n+1) → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (p : Fin (n+1)) (proj : Fin (n+1) → Fin m)
    (dep : flips f p) (surv : varies (pinned f p false))
    (eqn : ∀ x, pinned f p false (x ∘ proj) = g x)
    (core : ¬ HasCircuitSize m g k) : ¬ HasCircuitSize (n+1) f (k+1) := by
  intro h
  have next := Base.Forest.one_gate_at n f p false k dep surv h
  have mapped := Base.PermInputs.relabel_size proj (pinned f p false) k next
  have eq : (fun x => pinned f p false (x ∘ proj)) = g := funext eqn
  rw [eq] at mapped
  exact core mapped

theorem ear {n m k : Nat} (f : (Fin (n+1) → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (p u : Fin (n+1)) (proj : Fin (n+1) → Fin m)
    (pd : flips f p) (ps : ∀ b, varies (pinned f p b))
    (ud : ∀ b, flips (pinned f p b) u)
    (us : ∀ b, varies (pinned (pinned f p b) u false))
    (eqn : ∀ b x, pinned (pinned f p b) u false (x ∘ proj) = g x)
    (core : ¬ HasCircuitSize m g k) : ¬ HasCircuitSize (n+1) f (k+3) := by
  intro h
  obtain ⟨b,t,hcost,hfirst⟩ := Base.PermInputs.gate_elim_at n f p (k+3) pd ps h
  obtain ⟨C,fan,size,ev⟩ := hfirst
  have hsmall : HasCircuitSize (n+1) (pinned f p b) (k+1) :=
    ⟨C,fan,size.trans (by omega),ev⟩
  have next := Base.Forest.one_gate_at n (pinned f p b) u false k (ud b) (us b) hsmall
  have mapped := Base.PermInputs.relabel_size proj (pinned (pinned f p b) u false) k next
  have eq : (fun x => pinned (pinned f p b) u false (x ∘ proj)) = g := funext (eqn b)
  rw [eq] at mapped
  exact core mapped

set_option maxRecDepth 14000
abbrev V := Fin 40
def board (x : V → Bool) := (x 0 && x 20) || (x 0 && x 25) || (x 0 && x 27) || (x 0 && x 37) || (x 1 && x 21) || (x 1 && x 26) || (x 1 && x 28) || (x 1 && x 38) || (x 2 && x 21) || (x 2 && x 22) || (x 2 && x 27) || (x 2 && x 29) || (x 2 && x 39) || (x 3 && x 20) || (x 3 && x 22) || (x 3 && x 23) || (x 3 && x 28) || (x 3 && x 30) || (x 4 && x 23) || (x 4 && x 24) || (x 4 && x 29) || (x 4 && x 31) || (x 5 && x 21) || (x 5 && x 24) || (x 5 && x 25) || (x 5 && x 30) || (x 5 && x 32) || (x 6 && x 22) || (x 6 && x 25) || (x 6 && x 26) || (x 6 && x 31) || (x 6 && x 33) || (x 7 && x 23) || (x 7 && x 26) || (x 7 && x 27) || (x 7 && x 32) || (x 7 && x 34) || (x 8 && x 24) || (x 8 && x 27) || (x 8 && x 28) || (x 8 && x 33) || (x 8 && x 35) || (x 9 && x 25) || (x 9 && x 28) || (x 9 && x 29) || (x 9 && x 34) || (x 9 && x 36) || (x 10 && x 26) || (x 10 && x 29) || (x 10 && x 30) || (x 10 && x 35) || (x 10 && x 37) || (x 11 && x 27) || (x 11 && x 30) || (x 11 && x 31) || (x 11 && x 36) || (x 11 && x 38) || (x 12 && x 28) || (x 12 && x 31) || (x 12 && x 32) || (x 12 && x 37) || (x 12 && x 39) || (x 13 && x 20) || (x 13 && x 29) || (x 13 && x 32) || (x 13 && x 33) || (x 13 && x 38) || (x 14 && x 30) || (x 14 && x 33) || (x 14 && x 34) || (x 14 && x 39) || (x 15 && x 20) || (x 15 && x 21) || (x 15 && x 31) || (x 15 && x 34) || (x 15 && x 35) || (x 16 && x 22) || (x 16 && x 32) || (x 16 && x 35) || (x 16 && x 36) || (x 17 && x 21) || (x 17 && x 23) || (x 17 && x 33) || (x 17 && x 36) || (x 17 && x 37) || (x 18 && x 22) || (x 18 && x 24) || (x 18 && x 34) || (x 18 && x 37) || (x 18 && x 38) || (x 19 && x 23) || (x 19 && x 25) || (x 19 && x 35) || (x 19 && x 38) || (x 19 && x 39)
def edges : List (V × V) := [(0,20),(0,25),(0,27),(0,37),(1,21),(1,26),(1,28),(1,38),(2,21),(2,22),(2,27),(2,29),(2,39),(3,20),(3,22),(3,23),(3,28),(3,30),(4,23),(4,24),(4,29),(4,31),(5,21),(5,24),(5,25),(5,30),(5,32),(6,22),(6,25),(6,26),(6,31),(6,33),(7,23),(7,26),(7,27),(7,32),(7,34),(8,24),(8,27),(8,28),(8,33),(8,35),(9,25),(9,28),(9,29),(9,34),(9,36),(10,26),(10,29),(10,30),(10,35),(10,37),(11,27),(11,30),(11,31),(11,36),(11,38),(12,28),(12,31),(12,32),(12,37),(12,39),(13,20),(13,29),(13,32),(13,33),(13,38),(14,30),(14,33),(14,34),(14,39),(15,20),(15,21),(15,31),(15,34),(15,35),(16,22),(16,32),(16,35),(16,36),(17,21),(17,23),(17,33),(17,36),(17,37),(18,22),(18,24),(18,34),(18,37),(18,38),(19,23),(19,25),(19,35),(19,38),(19,39)]

def adjacent (p q : V) : Prop := (p,q) ∈ edges ∨ (q,p) ∈ edges
instance (p q : V) : Decidable (adjacent p q) := inferInstanceAs (Decidable (_ ∨ _))
theorem evalWitness (x : V → Bool) : board x = true ↔
    ∃ e ∈ edges, x e.1 = true ∧ x e.2 = true := by
  have id : board x = edges.any (fun e => x e.1 && x e.2) := by
    unfold board edges
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    ac_rfl
  rw [id]
  simp only [List.any_eq_true, Bool.and_eq_true]
theorem simple : ∀ (u : V), (u,u) ∉ edges := by decide +kernel

def unitAt (r : V) (i : V) : Bool := decide (i=r)
def setTwo (r p q : V) (a b : Bool) :=
  Function.update (Function.update (unitAt r) p a) q b

theorem restored (p q r : V) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (pos : adjacent p r) (neg : ¬ adjacent q r) (a b : Bool) :
    board (setTwo r p q a b) = a := by
  have atP : setTwo r p q a b p = a := by simp [setTwo,Function.update_of_ne hpq]
  have atR : setTwo r p q a b r = true := by
    simp [setTwo,Function.update_of_ne hrq,Function.update_of_ne hrp,unitAt]
  cases a with
  | true =>
    apply (evalWitness _).mpr
    rcases pos with h | h
    · exact ⟨(p,r),h,atP,atR⟩
    · exact ⟨(r,p),h,atR,atP⟩
  | false =>
    cases hv : board (setTwo r p q false b) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨⟨s,t⟩,edge,hs,ht⟩ := (evalWitness _).mp hv
      have support : ∀ i, setTwo r p q false b i = true → i = q ∨ i = r := by
        intro i hi
        by_cases iq : i=q
        · exact Or.inl iq
        right
        by_cases ip : i=p
        · subst i
          rw [atP] at hi
          contradiction
        simpa [setTwo,Function.update_of_ne iq,Function.update_of_ne ip,unitAt] using hi
      rcases support s hs with rfl | rfl <;> rcases support t ht with rfl | rfl
      · exact simple _ edge
      · exact neg (Or.inl edge)
      · exact neg (Or.inr edge)
      · exact simple _ edge
private def chooser0 : V → V := ![0,20,20,25,20,20,20,20,20,20,20,20,20,25,20,25,20,20,20,20,25,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20]
private theorem row0 : ∀ q : V, (0 : V) ≠ q → let r := chooser0 q; r ≠ 0 ∧ r ≠ q ∧ adjacent 0 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser1 : V → V := ![21,0,26,21,21,26,21,21,21,21,21,21,21,21,21,26,21,26,21,21,21,26,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21]
private theorem row1 : ∀ q : V, (1 : V) ≠ q → let r := chooser1 q; r ≠ 1 ∧ r ≠ q ∧ adjacent 1 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser2 : V → V := ![21,22,0,21,21,22,21,21,21,21,21,21,21,21,21,22,21,22,21,21,21,22,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21]
private theorem row2 : ∀ q : V, (2 : V) ≠ q → let r := chooser2 q; r ≠ 2 ∧ r ≠ q ∧ adjacent 2 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser3 : V → V := ![22,20,20,0,20,20,20,20,20,20,20,20,20,22,20,22,20,20,20,20,22,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20]
private theorem row3 : ∀ q : V, (3 : V) ≠ q → let r := chooser3 q; r ≠ 3 ∧ r ≠ q ∧ adjacent 3 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser4 : V → V := ![23,23,23,24,0,23,23,24,23,23,23,23,23,23,23,23,23,24,23,24,23,23,23,24,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
private theorem row4 : ∀ q : V, (4 : V) ≠ q → let r := chooser4 q; r ≠ 4 ∧ r ≠ q ∧ adjacent 4 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser5 : V → V := ![21,24,24,21,21,0,21,21,21,21,21,21,21,21,21,24,21,24,21,21,21,24,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21]
private theorem row5 : ∀ q : V, (5 : V) ≠ q → let r := chooser5 q; r ≠ 5 ∧ r ≠ q ∧ adjacent 5 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser6 : V → V := ![22,22,25,25,22,22,0,22,22,22,22,22,22,22,22,22,25,22,25,22,22,22,25,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22]
private theorem row6 : ∀ q : V, (6 : V) ≠ q → let r := chooser6 q; r ≠ 6 ∧ r ≠ q ∧ adjacent 6 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser7 : V → V := ![23,23,23,26,26,23,23,0,23,23,23,23,23,23,23,23,23,26,23,26,23,23,23,26,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
private theorem row7 : ∀ q : V, (7 : V) ≠ q → let r := chooser7 q; r ≠ 7 ∧ r ≠ q ∧ adjacent 7 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser8 : V → V := ![24,24,24,24,27,27,24,24,0,24,24,24,24,24,24,24,24,24,27,24,24,24,24,24,27,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24]
private theorem row8 : ∀ q : V, (8 : V) ≠ q → let r := chooser8 q; r ≠ 8 ∧ r ≠ q ∧ adjacent 8 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser9 : V → V := ![28,25,25,25,25,28,28,25,25,0,25,25,25,25,25,25,25,25,25,28,25,25,25,25,25,28,25,25,25,25,25,25,25,25,25,25,25,25,25,25]
private theorem row9 : ∀ q : V, (9 : V) ≠ q → let r := chooser9 q; r ≠ 9 ∧ r ≠ q ∧ adjacent 9 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser10 : V → V := ![26,29,26,26,26,26,29,29,26,26,0,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,29,26,26,26,26,26,26,26,26,26,26,26,26,26]
private theorem row10 : ∀ q : V, (10 : V) ≠ q → let r := chooser10 q; r ≠ 10 ∧ r ≠ q ∧ adjacent 10 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser11 : V → V := ![30,27,30,27,27,27,27,30,30,27,27,0,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,30,27,27,27,27,27,27,27,27,27,27,27,27]
private theorem row11 : ∀ q : V, (11 : V) ≠ q → let r := chooser11 q; r ≠ 11 ∧ r ≠ q ∧ adjacent 11 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser12 : V → V := ![28,31,28,31,28,28,28,28,31,31,28,28,0,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,31,28,28,28,28,28,28,28,28,28,28,28]
private theorem row12 : ∀ q : V, (12 : V) ≠ q → let r := chooser12 q; r ≠ 12 ∧ r ≠ q ∧ adjacent 12 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser13 : V → V := ![29,20,20,29,20,20,20,20,20,20,20,20,20,0,20,29,20,20,20,20,29,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20]
private theorem row13 : ∀ q : V, (13 : V) ≠ q → let r := chooser13 q; r ≠ 13 ∧ r ≠ q ∧ adjacent 13 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser14 : V → V := ![30,30,30,33,30,33,30,30,30,30,33,33,30,30,0,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,33,30,30,30,30,30,30,30,30,30]
private theorem row14 : ∀ q : V, (14 : V) ≠ q → let r := chooser14 q; r ≠ 14 ∧ r ≠ q ∧ adjacent 14 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser15 : V → V := ![21,20,20,21,20,20,20,20,20,20,20,20,20,21,20,0,20,20,20,20,21,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20]
private theorem row15 : ∀ q : V, (15 : V) ≠ q → let r := chooser15 q; r ≠ 15 ∧ r ≠ q ∧ adjacent 15 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser16 : V → V := ![22,22,32,32,22,22,32,22,22,22,22,22,22,22,22,22,0,22,32,22,22,22,32,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22]
private theorem row16 : ∀ q : V, (16 : V) ≠ q → let r := chooser16 q; r ≠ 16 ∧ r ≠ q ∧ adjacent 16 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser17 : V → V := ![21,23,23,21,21,23,21,21,21,21,21,21,21,21,21,23,21,0,21,21,21,23,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21]
private theorem row17 : ∀ q : V, (17 : V) ≠ q → let r := chooser17 q; r ≠ 17 ∧ r ≠ q ∧ adjacent 17 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser18 : V → V := ![22,22,24,24,22,22,24,22,22,22,22,22,22,22,22,22,24,22,0,22,22,22,24,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22]
private theorem row18 : ∀ q : V, (18 : V) ≠ q → let r := chooser18 q; r ≠ 18 ∧ r ≠ q ∧ adjacent 18 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser19 : V → V := ![23,23,23,25,25,23,23,25,23,23,23,23,23,23,23,23,23,25,23,0,23,23,23,25,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
private theorem row19 : ∀ q : V, (19 : V) ≠ q → let r := chooser19 q; r ≠ 19 ∧ r ≠ q ∧ adjacent 19 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser20 : V → V := ![3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,0,0,0,0,0,3,0,0]
private theorem row20 : ∀ q : V, (20 : V) ≠ q → let r := chooser20 q; r ≠ 20 ∧ r ≠ q ∧ adjacent 20 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser21 : V → V := ![1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,2,1]
private theorem row21 : ∀ q : V, (21 : V) ≠ q → let r := chooser21 q; r ≠ 21 ∧ r ≠ q ∧ adjacent 21 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser22 : V → V := ![2,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,0,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,3]
private theorem row22 : ∀ q : V, (22 : V) ≠ q → let r := chooser22 q; r ≠ 22 ∧ r ≠ q ∧ adjacent 22 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser23 : V → V := ![3,3,3,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,3,4,0,3,3,3,3,4,3,4,3,3,3,3,3,3,3,3,3]
private theorem row23 : ∀ q : V, (23 : V) ≠ q → let r := chooser23 q; r ≠ 23 ∧ r ≠ q ∧ adjacent 23 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser24 : V → V := ![4,4,4,4,5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,0,4,4,4,4,5,4,5,4,4,4,4,4,4,4,4]
private theorem row24 : ∀ q : V, (24 : V) ≠ q → let r := chooser24 q; r ≠ 24 ∧ r ≠ q ∧ adjacent 24 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser25 : V → V := ![5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,5,0,0]
private theorem row25 : ∀ q : V, (25 : V) ≠ q → let r := chooser25 q; r ≠ 25 ∧ r ≠ q ∧ adjacent 25 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser26 : V → V := ![1,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,1,1,1,1,0,1,6,1,1,1,1,1,1,1,1,1,6,1]
private theorem row26 : ∀ q : V, (26 : V) ≠ q → let r := chooser26 q; r ≠ 26 ∧ r ≠ q ∧ adjacent 26 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser27 : V → V := ![2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0]
private theorem row27 : ∀ q : V, (27 : V) ≠ q → let r := chooser27 q; r ≠ 27 ∧ r ≠ q ∧ adjacent 27 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser28 : V → V := ![1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,3,1,0,1,1,1,1,1,1,1,1,1,3,1]
private theorem row28 : ∀ q : V, (28 : V) ≠ q → let r := chooser28 q; r ≠ 28 ∧ r ≠ q ∧ adjacent 28 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser29 : V → V := ![2,2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,2,2,2,2,4,2,0,2,2,2,2,2,2,2,2,2,4]
private theorem row29 : ∀ q : V, (29 : V) ≠ q → let r := chooser29 q; r ≠ 29 ∧ r ≠ q ∧ adjacent 29 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser30 : V → V := ![3,3,3,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,3,5,5,3,3,3,3,5,3,0,3,3,3,3,3,3,3,3,3]
private theorem row30 : ∀ q : V, (30 : V) ≠ q → let r := chooser30 q; r ≠ 30 ∧ r ≠ q ∧ adjacent 30 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser31 : V → V := ![4,4,4,4,6,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,6,6,4,4,4,4,6,4,0,4,4,4,4,4,4,4,4]
private theorem row31 : ∀ q : V, (31 : V) ≠ q → let r := chooser31 q; r ≠ 31 ∧ r ≠ q ∧ adjacent 31 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser32 : V → V := ![5,5,5,5,5,7,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,7,5,5,7,7,5,5,5,5,7,5,0,5,5,5,5,5,5,5]
private theorem row32 : ∀ q : V, (32 : V) ≠ q → let r := chooser32 q; r ≠ 32 ∧ r ≠ q ∧ adjacent 32 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser33 : V → V := ![6,6,6,6,6,6,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,8,6,6,8,8,6,6,6,6,8,6,0,6,6,6,6,6,6]
private theorem row33 : ∀ q : V, (33 : V) ≠ q → let r := chooser33 q; r ≠ 33 ∧ r ≠ q ∧ adjacent 33 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser34 : V → V := ![7,7,7,7,7,7,7,9,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,9,7,7,9,9,7,7,7,7,9,7,0,7,7,7,7,7]
private theorem row34 : ∀ q : V, (34 : V) ≠ q → let r := chooser34 q; r ≠ 34 ∧ r ≠ q ∧ adjacent 34 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser35 : V → V := ![8,8,8,8,8,8,8,8,10,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,10,8,8,10,10,8,8,8,8,10,8,0,8,8,8,8]
private theorem row35 : ∀ q : V, (35 : V) ≠ q → let r := chooser35 q; r ≠ 35 ∧ r ≠ q ∧ adjacent 35 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser36 : V → V := ![9,9,9,9,9,9,9,9,9,11,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,11,9,9,11,11,9,9,9,9,11,9,0,9,9,9]
private theorem row36 : ∀ q : V, (36 : V) ≠ q → let r := chooser36 q; r ≠ 36 ∧ r ≠ q ∧ adjacent 36 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser37 : V → V := ![10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem row37 : ∀ q : V, (37 : V) ≠ q → let r := chooser37 q; r ≠ 37 ∧ r ≠ q ∧ adjacent 37 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser38 : V → V := ![1,11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,11,1,1,1,1,11,1,11,1,1,1,1,1,1,1,1,1,0,1]
private theorem row38 : ∀ q : V, (38 : V) ≠ q → let r := chooser38 q; r ≠ 38 ∧ r ≠ q ∧ adjacent 38 r ∧ ¬ adjacent q r := by
  decide +kernel
private def chooser39 : V → V := ![2,2,12,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,12,12,2,2,2,2,12,2,12,2,2,2,2,2,2,2,2,2,0]
private theorem row39 : ∀ q : V, (39 : V) ≠ q → let r := chooser39 q; r ≠ 39 ∧ r ≠ q ∧ adjacent 39 r ∧ ¬ adjacent q r := by
  decide +kernel
def HasSeparator (p q : V) := ∃ r : V, r ≠ p ∧ r ≠ q ∧ adjacent p r ∧ ¬ adjacent q r
theorem separators (p q : V) (h : p ≠ q) : HasSeparator p q := by
  fin_cases p
  · exact ⟨_,row0 q h⟩
  · exact ⟨_,row1 q h⟩
  · exact ⟨_,row2 q h⟩
  · exact ⟨_,row3 q h⟩
  · exact ⟨_,row4 q h⟩
  · exact ⟨_,row5 q h⟩
  · exact ⟨_,row6 q h⟩
  · exact ⟨_,row7 q h⟩
  · exact ⟨_,row8 q h⟩
  · exact ⟨_,row9 q h⟩
  · exact ⟨_,row10 q h⟩
  · exact ⟨_,row11 q h⟩
  · exact ⟨_,row12 q h⟩
  · exact ⟨_,row13 q h⟩
  · exact ⟨_,row14 q h⟩
  · exact ⟨_,row15 q h⟩
  · exact ⟨_,row16 q h⟩
  · exact ⟨_,row17 q h⟩
  · exact ⟨_,row18 q h⟩
  · exact ⟨_,row19 q h⟩
  · exact ⟨_,row20 q h⟩
  · exact ⟨_,row21 q h⟩
  · exact ⟨_,row22 q h⟩
  · exact ⟨_,row23 q h⟩
  · exact ⟨_,row24 q h⟩
  · exact ⟨_,row25 q h⟩
  · exact ⟨_,row26 q h⟩
  · exact ⟨_,row27 q h⟩
  · exact ⟨_,row28 q h⟩
  · exact ⟨_,row29 q h⟩
  · exact ⟨_,row30 q h⟩
  · exact ⟨_,row31 q h⟩
  · exact ⟨_,row32 q h⟩
  · exact ⟨_,row33 q h⟩
  · exact ⟨_,row34 q h⟩
  · exact ⟨_,row35 q h⟩
  · exact ⟨_,row36 q h⟩
  · exact ⟨_,row37 q h⟩
  · exact ⟨_,row38 q h⟩
  · exact ⟨_,row39 q h⟩

theorem noFunnel (p q : V) (hpq : p ≠ q) : ¬ ∃ a b : Bool, ∀ x : V → Bool,
    board (Function.update (Function.update x p (!a)) q b) =
      board (Function.update (Function.update x p a) q (!b)) ∧
    board (Function.update (Function.update x p a) q (!b)) =
      board (Function.update (Function.update x p (!a)) q (!b)) := by
  rintro ⟨a,b,allx⟩
  obtain ⟨r,rp,rq,hp,hq⟩ := separators p q hpq
  have e := (allx (unitAt r)).1
  change board (setTwo r p q (!a) b) = board (setTwo r p q a (!b)) at e
  rw [restored p q r hpq rp rq hp hq,restored p q r hpq rp rq hp hq] at e
  cases a <;> contradiction
end Ear9838
