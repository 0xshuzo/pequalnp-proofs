import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.PrivateBlock
abbrev V := Fin 5 × Fin 4
abbrev L := Literal V
abbrev C := Clause V
abbrev Xt := V → Bool
def Sat (x : Xt) (c : C) := ∃ l∈c,x l.1=l.2
def Cube (A : Set Xt) (y : Xt) : Prop :=
  ∀ l : L, (∀ x∈A, x l.1=l.2) → y l.1=l.2

theorem falseHull {A : Set Xt} {c : C} (miss : ∀ x∈A, ¬Sat x c)
    {y : Xt} (hull : Cube A y) : ¬Sat y c := by
  rintro ⟨l,hl,yes⟩
  have anti := hull (negLit l) (fun x hx => by
    change x l.1 = !l.2
    have h : x l.1 ≠ l.2 := fun e => miss x hx ⟨l,hl,e⟩
    cases a : x l.1 <;> cases b : l.2 <;> simp_all)
  change y l.1 = !l.2 at anti
  rw [yes] at anti
  cases b : l.2 <;> simp [b] at anti


theorem blocked {ι : Type} [LinearOrder ι] [DecidableEq ι] (boards : Set Xt)
    (clause : ι → C) (chart : ι → Xt → Prop) (owner : Xt → ι)
    (hit : ∀ x∈boards, chart (owner x) x)
    (firstFalse : ∀ x∈boards, ¬Sat x (clause (owner x)))
    (before : ∀ x∈boards, ∀ j, j < owner x → Sat x (clause j))
    (block : Finset ι) (live : block.Nonempty)
    (cuts : ∀ j∈block, ∃ (S : Set Xt) (w : Xt),
      S ⊆ boards ∧ w∈boards ∧ Cube S w ∧ ¬chart j w ∧
      (∀ x∈S, ∀ i, i ≠ j → ¬chart i x) ∧
      (∀ i, i∉block → ¬chart i w)) : False := by
  classical
  let j := block.min' live
  have hj : j∈block := Finset.min'_mem _ _
  obtain ⟨S,w,ss,wb,hull,miss,alone,outside⟩ := cuts j hj
  have dead : ∀ x∈S, ¬Sat x (clause j) := by
    intro x hx
    have b := ss hx
    have eq : owner x = j := by
      by_contra ne
      exact alone x hx (owner x) ne (hit x b)
    simpa only [← eq] using firstFalse x b
  have dw : ¬Sat w (clause j) := falseHull dead hull
  have wr : owner w∈block := by
    by_contra n
    exact outside (owner w) n (hit w wb)
  have le : j ≤ owner w := Finset.min'_le _ _ wr
  rcases lt_or_eq_of_le le with lt|eq
  · exact dw (before w wb j lt)
  · exact miss (by simpa only [eq] using hit w wb)
end PEqualNP.Outside.L_meta_9246.PrivateBlock
