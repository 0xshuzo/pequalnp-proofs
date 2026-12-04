import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121_aux.Project
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev ClauseV (V : Type) := PEqualNP.ProofComplexity.Clause V
def foreign (f : Finset V) := ¬ ∃ x : V, f = {x}
def hot (v : Finset V → Bool) (C : LinClause V) := ∃ f, foreign f ∧ (f,v f) ∈ C
def fits (A : ClauseV V) (C : LinClause V) := ∀ l ∈ A, (({l.1} : Finset V),l.2) ∈ C
section Count
variable [Fintype V]

noncomputable def bad (W : LinClause V) : Finset (Finset V → Bool) := by
  classical
  exact Finset.univ.filter (fun v => ¬hot v W)

def twoWide (W : LinClause V) := ∃ f g : Finset V, ∃ s d : Bool,
  f ≠ g ∧ foreign f ∧ foreign g ∧ (f,s) ∈ W ∧ (g,d) ∈ W

theorem badFour {W : LinClause V} (wide : twoWide W) :
    4*(bad W).card ≤ Fintype.card (Finset V → Bool) := by
  classical
  obtain ⟨f,g,s,d,ne,nf,ng,hs,hd⟩ := wide
  have coldF (v : ↥(bad W)) : v.val f = !s := by
    have cold := (Finset.mem_filter.mp v.property).2
    have h : v.val f ≠ s := fun e => cold ⟨f,nf,e.symm ▸ hs⟩
    cases z : v.val f <;> cases s <;> simp_all
  have coldG (v : ↥(bad W)) : v.val g = !d := by
    have cold := (Finset.mem_filter.mp v.property).2
    have h : v.val g ≠ d := fun e => cold ⟨g,ng,e.symm ▸ hd⟩
    cases z : v.val g <;> cases d <;> simp_all
  let code (r : ↥(bad W) × (Bool × Bool)) (k : Finset V) :=
    if k=f then r.2.1 else if k=g then r.2.2 else r.1.val k
  have inj : Function.Injective code := by
    rintro ⟨a,p,q⟩ ⟨b,r,t⟩ eql
    have one : p=r := by simpa [code] using congrFun eql f
    have two : q=t := by simpa [code,Ne.symm ne] using congrFun eql g
    have ab : a=b := by
      apply Subtype.ext
      funext k
      by_cases kf : k=f
      · subst k; rw [coldF a,coldF b]
      by_cases kg : k=g
      · subst k; rw [coldG a,coldG b]
      simpa [code,kf,kg] using congrFun eql k
    subst b; subst r; subst t; rfl
  have bound := Fintype.card_le_of_injective code inj
  simpa [Fintype.card_prod,Nat.mul_comm] using bound

theorem threeCover {A B C : LinClause V} (a : twoWide A) (b : twoWide B) (c : twoWide C) :
    ∃ v, hot v A ∧ hot v B ∧ hot v C := by
  classical
  by_contra fail
  have eq : (Finset.univ : Finset (Finset V → Bool)) = (bad A ∪ bad B) ∪ bad C := by
    ext v
    simp only [Finset.mem_univ,true_iff,Finset.mem_union, bad, Finset.mem_filter,true_and]
    by_contra h
    push_neg at h
    exact fail ⟨v,h.1.1,h.1.2,h.2⟩
  have p := Finset.card_union_le (bad A) (bad B)
  have q := Finset.card_union_le (bad A ∪ bad B) (bad C)
  have n := congrArg Finset.card eq
  have pos : 0 < Fintype.card (Finset V → Bool) := Fintype.card_pos
  have ha := badFour a
  have hb := badFour b
  have hc := badFour c
  rw [Finset.card_univ] at n
  omega
end Count
end PEqualNP.Outside.L_pcx_121_aux.Project
