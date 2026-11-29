import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60338

noncomputable section
open Finset
open scoped BigOperators

private lemma splitBool60338 (b : Bool) : b=false ∨ b=true := by cases b <;> simp

def tally {X : Type*} [Fintype X] (w : X → ℕ) (f : X → Bool) := ∑ x, if f x then w x else 0

lemma twoDisjoint {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) (D : ℕ)
    (hfg : ∀ x, ¬(f x = true ∧ g x = true))
    (hD : (∑ x, w x) ≤ 2*D) (hf : D ≤ tally w f) (hg : D ≤ tally w g) :
    (∑ x, w x) = 2*D ∧ tally w f = D ∧ tally w g = D ∧
      ∀ x, 0 < w x → g x = !(f x) := by
  classical
  let both := fun x => (if f x then w x else 0)+(if g x then w x else 0)
  have hpoint (x : X) : both x ≤ w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have hs : tally w f + tally w g = ∑ x, both x := by
    simp only [tally,both,Finset.sum_add_distrib]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (x : X) _ => hpoint x)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x hx
  by_contra ne
  have hlt : both x < w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have strict : (∑ x, both x) < ∑ x, w x :=
    Finset.sum_lt_sum (fun y _ => hpoint y) ⟨x,Finset.mem_univ _,hlt⟩
  omega

lemma tallyPair {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) :
    tally w (fun x => xor (f x) (g x)) + 2*tally w (fun x => f x && g x) =
      tally w f+tally w g := by
  classical
  simp only [tally, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases splitBool60338 (f x) with hf | hf <;>
    rcases splitBool60338 (g x) with hg | hg <;> simp [hf,hg] <;> omega

lemma weightedCongr {X : Type*} [Fintype X] (w : X → ℕ) {f g : X → Bool}
    (agree : ∀ x, 0 < w x → f x = g x) : tally w f = tally w g := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 0 < w x
  · rw [agree x h]
  · have z : w x = 0 := by omega
    simp [z]

lemma doubleOverlap {X : Type*} [Fintype X] (w : X → ℕ) (f g ng : X → Bool) (D : ℕ)
    (total : (∑ x, w x) = 2*D) (hf : tally w f = D) (hg : tally w g = D)
    (hn : ∀ x, 0 < w x → ng x = !(g x))
    (dl : D ≤ tally w (fun x => xor (f x) (g x)))
    (dr : D ≤ tally w (fun x => xor (f x) (ng x))) :
    2*tally w (fun x => f x && g x) = D := by
  classical
  have eq : tally w (fun x => xor (f x) (ng x)) =
      tally w (fun x => !(xor (f x) (g x))) := by
    apply weightedCongr
    intro x hx
    rw [hn x hx]
    cases f x <;> cases g x <;> rfl
  have part : tally w (fun x => xor (f x) (g x)) + tally w (fun x => !(xor (f x) (g x))) = ∑ x, w x := by
    simp only [tally, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases splitBool60338 (xor (f x) (g x)) with hh | hh <;> simp [hh]
  have ident := tallyPair w f g
  omega

lemma tallyNot {X : Type*} [Fintype X] (w : X → ℕ) (f : X → Bool) :
    tally w f + tally w (fun x => !(f x)) = ∑ x, w x := by
  classical
  simp only [tally,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases splitBool60338 (f x) with hh | hh <;> simp [hh]

def law {I X : Type*} [Fintype X] (w : X → ℕ) (port : I → Bool → X → Bool) (D : ℕ) :=
  (∑ x, w x) = 2*D ∧
  (∀ x, 0<w x → ∀ i, port i false x = !(port i true x)) ∧
  (∀ i, tally w (port i true) = D) ∧
  (∀ i j, i≠j → 2*tally w (fun x => port i true x && port j true x)=D)

lemma lawCriteria {I X : Type*} [Fintype X] (i0 : I) (w : X → ℕ)
    (p : I → Bool → X → Bool) (D : ℕ)
    (disjoint : ∀ i x, ¬(p i true x=true ∧ p i false x=true))
    (bound : (∑ x, w x) ≤ 2*D) :
    law w p D ↔
      (∀ i b, D ≤ tally w (p i b)) ∧
      (∀ i j b c, (i,b) ≠ (j,c) → D ≤ tally w (fun x => xor (p i b x) (p j c x))) ∧
      (∀ i j b, D ≤ tally w (fun x => xor (p i b x) (p j false x || p j true x))) := by
  classical
  constructor
  · rintro ⟨total,pol,one,two⟩
    have allOne (i : I) (b : Bool) : tally w (p i b)=D := by
      cases b with
      | true => exact one i
      | false =>
        have eq := weightedCongr w (f := p i false) (g := fun x => !(p i true x)) (fun x hx => pol x hx i)
        have on := one i
        have nt := tallyNot w (p i true)
        omega
    have val (i : I) (b : Bool) {x : X} (hx : 0<w x) :
        p i b x = (if b then p i true x else !(p i true x)) := by
      cases b with
      | false => exact pol x hx i
      | true => rfl
    refine ⟨fun i b => (allOne i b).ge,?_,?_⟩
    · intro i j b c diff
      by_cases ij : i=j
      · subst j
        have bc : b≠c := fun e => diff (e ▸ rfl)
        have ee : tally w (fun x => xor (p i b x) (p i c x)) = tally w (fun _ => true) := by
          apply weightedCongr
          intro x hx
          rw [val i b hx,val i c hx]
          cases b <;> cases c <;> cases p i true x <;> simp_all
        change tally w (fun x => xor (p i b x) (p i c x)) = ∑ x, w x at ee
        change D ≤ tally w (fun x => xor (p i b x) (p i c x))
        omega
      · have hbase := tallyPair w (p i true) (p j true)
        rw [one i,one j,two i j ij] at hbase
        let g := fun x => xor (p i true x) (p j true x)
        have hg : tally w g=D := by dsimp [g]; omega
        have ng := tallyNot w g
        have hng : tally w (fun x => !(g x))=D := by omega
        have hconvert : tally w (fun x => xor (p i b x) (p j c x)) =
            (if b=c then tally w g else tally w (fun x => !(g x))) := by
          split <;> rename_i hh
          · subst c
            apply weightedCongr
            intro x hx
            rw [val i b hx,val j b hx]
            cases b <;> cases p i true x <;> cases p j true x <;> rfl
          · apply weightedCongr
            intro x hx
            rw [val i b hx,val j c hx]
            cases b <;> cases c <;> cases p i true x <;> cases p j true x <;> simp_all [g]
        rw [hconvert,hg,hng]; simp
    · intro i j b
      have eq : tally w (fun x => xor (p i b x) (p j false x || p j true x)) =
          tally w (fun x => !(p i b x)) := by
        apply weightedCongr
        intro x hx
        rw [pol x hx j]
        cases p j true x <;> cases p i b x <;> rfl
      rw [eq]
      have nt := tallyNot w (p i b)
      have on := allOne i b
      omega
  · rintro ⟨single,pair,_⟩
    have sat (i : I) := twoDisjoint w (p i true) (p i false) D (disjoint i) bound (single i true) (single i false)
    refine ⟨(sat i0).1,fun x hx i => (sat i).2.2.2 x hx,fun i => (sat i).2.1,?_⟩
    intro i j ne
    apply doubleOverlap w (p i true) (p j true) (p j false) D (sat i0).1 (sat i).2.1 (sat j).2.1
      (fun x hx => (sat j).2.2.2 x hx)
    · exact pair i j true true (fun eq => ne (congrArg Prod.fst eq))
    · exact pair i j true false (fun eq => ne (congrArg Prod.fst eq))

end
end PEqualNP.Outside.L_meta_60338
