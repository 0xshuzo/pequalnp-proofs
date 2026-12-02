import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_169.CutPrice
open PEqualNP.ProofComplexity

variable {V G : Type} [DecidableEq V] [DecidableEq G]

/-- The selected classes charge distinct physical clauses. An uncolored set
of directly observed clauses can be charged in addition. -/
theorem price {F : Set (Clause V)} {t : List (Clause V)}
    (ref : IsRefutation F t) (goals : Finset G) (outside : Finset (Clause V))
    (color : Clause V → Option G) (allowed : Set (Clause V))
    (safe : G → Set (Clause V)) (seen : outside ⊆ t.toFinset)
    (uncolored : ∀ c ∈ outside, color c = none)
    (typed : ∀ c ∈ t, c ∈ allowed)
    (root : ∀ g ∈ goals, (∅ : Clause V) ∉ safe g)
    (start : ∀ g ∈ goals, ∀ c ∈ F, c ∈ allowed → color c ≠ some g → c ∈ safe g)
    (step : ∀ g ∈ goals, ∀ a ∈ safe g, ∀ b ∈ safe g, ∀ z ∈ allowed,
      IsResolvent a b z → color z ≠ some g → z ∈ safe g) :
    goals.card + outside.card ≤ t.length := by
  classical
  have visit (g : G) (hg : g ∈ goals) : ∃ c ∈ t, color c = some g := by
    by_contra! no
    have closed {p : List (Clause V)} (der : IsDerivation F p)
        (ok : ∀ c ∈ p, c ∈ allowed) (free : ∀ c ∈ p, color c ≠ some g) :
        ∀ c ∈ p, c ∈ safe g := by
      induction der with
      | nil => simp
      | @ax p c _ ax ih =>
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact start g hg _ ax (ok _ (List.mem_cons_self ..)) (free _ (List.mem_cons_self ..))
        · exact ih (fun w h => ok w (List.mem_cons_of_mem _ h))
            (fun w h => free w (List.mem_cons_of_mem _ h)) q hq
      | @res p a b z _ ha hb rule ih =>
        have old := ih (fun w h => ok w (List.mem_cons_of_mem _ h))
          (fun w h => free w (List.mem_cons_of_mem _ h))
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact step g hg a (old a ha) b (old b hb) _ (ok _ (List.mem_cons_self ..)) rule
            (free _ (List.mem_cons_self ..))
        · exact old q hq
    exact (root g hg) (closed ref.1 typed no _ ref.2)
  let kept := t.toFinset \ outside
  have produce (g : ↥goals) : ∃ c : ↥kept, color c.val = some g.val := by
    obtain ⟨c,hc,he⟩ := visit g.val g.property
    have notOut : c ∉ outside := by
      intro h
      rw [uncolored c h] at he
      contradiction
    exact ⟨⟨c,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hc,notOut⟩⟩,he⟩
  let pick (g : ↥goals) : ↥kept := Classical.choose (produce g)
  have spec (g : ↥goals) : color (pick g).val = some g.val := Classical.choose_spec (produce g)
  have inj : Function.Injective pick := by
    intro a b eq
    have h := spec a
    rw [eq,spec b] at h
    exact Subtype.ext (Option.some.inj h.symm)
  have lower : goals.card ≤ kept.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  have count : kept.card + outside.card = t.toFinset.card := Finset.card_sdiff_add_card_eq_card seen
  have hlen := List.toFinset_card_le t
  omega

end PEqualNP.Outside.L_pcx_169.CutPrice
