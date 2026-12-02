import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_133.WeakLimit

open PEqualNP.ProofComplexity

variable {U : Type} [DecidableEq U]

abbrev ClauseOf (U : Type) := Finset (U × Bool)
def Sat (p : U → Bool) (C : ClauseOf U) : Prop := ∃ q ∈ C, p q.1 = q.2

/-- The two families match on the observed values of each ordinary input atom.
A propositional derivation from ordinary premises, one semantic weakening, and
further propositional reasoning cannot produce the advertised output. -/
theorem one_weak (raw : Set U) (Q : Set (ClauseOf U)) (A B R : ClauseOf U)
    (X Y : Set (U → Bool)) (nonemptyX : X.Nonempty)
    (rawQ : ∀ C ∈ Q, ∀ q ∈ C, q.1 ∈ raw) (rawA : ∀ q ∈ A, q.1 ∈ raw)
    (source : ∀ x ∈ X, ∀ C ∈ Q, Sat x C)
    (prerule : ∀ x ∈ X, Sat x A)
    (weak : ∀ y ∈ Y, Sat y A → Sat y B)
    (exitX : ∀ x ∈ X, ∀ q ∈ R, q.1 ∈ raw → x q.1 ≠ q.2)
    (exitY : ∀ y ∈ Y, ¬ Sat y R)
    (forth : ∀ x ∈ X, ∀ u ∈ raw, ∃ y ∈ Y, x u = y u)
    (back : ∀ y ∈ Y, ∀ u ∈ raw, ∃ x ∈ X, x u = y u) :
    ¬ (∀ p : U → Bool, (∀ C ∈ Q, Sat p C) → Sat p B → Sat p R) := by
  classical
  intro post
  obtain ⟨x, hx⟩ := nonemptyX
  obtain ⟨i, hi, vi⟩ := prerule x hx
  obtain ⟨y, hy, same⟩ := forth x hx i.1 (rawA i hi)
  obtain ⟨j, hj, vj⟩ := weak y hy ⟨i, hi, same.symm.trans vi⟩
  have pick : ∃ z ∈ X, (j.1 ∈ raw → z j.1 = y j.1) := by
    by_cases h : j.1 ∈ raw
    · obtain ⟨z, hz, eq⟩ := back y hy j.1 h
      exact ⟨z, hz, fun _ => eq⟩
    · exact ⟨x, hx, fun h' => (h h').elim⟩
  obtain ⟨z, hz, matchj⟩ := pick
  let p (u : U) := if u ∈ raw then z u else y u
  have good : ∀ C ∈ Q, Sat p C := by
    intro C hC
    obtain ⟨q, hq, vq⟩ := source z hz C hC
    exact ⟨q, hq, by simpa [p, rawQ C hC q hq] using vq⟩
  have yes : Sat p B := by
    refine ⟨j, hj, ?_⟩
    by_cases h : j.1 ∈ raw
    · simpa [p, h] using (matchj h).trans vj
    · simpa [p, h] using vj
  obtain ⟨q, hq, vq⟩ := post p good yes
  by_cases h : q.1 ∈ raw
  · exact exitX z hz q hq h (by simpa [p, h] using vq)
  · exact exitY y hy ⟨q, hq, by simpa [p, h] using vq⟩

variable {V : Type} [DecidableEq V]
theorem binary_sound (p : Finset V → Bool) {C D R : LinClause V}
    (rule : IsLinResolvent C D R) (c : Sat p C) (d : Sat p D) : Sat p R := by
  obtain ⟨f, _, _, rfl⟩ := rule
  cases h : p f with
  | false =>
    obtain ⟨q,hq,eq⟩ := d
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_,hq⟩),eq⟩
    rintro rfl
    simp_all
  | true =>
    obtain ⟨q,hq,eq⟩ := c
    refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_,hq⟩),eq⟩
    rintro rfl
    simp_all

end PEqualNP.Outside.L_pcx_133.WeakLimit
