import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_181.SkewRule
open PEqualNP.ProofComplexity

theorem ten {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {xs : List (LinClause V)} (base : IsLinDerivation F xs)
    (A B C D R : LinClause V) (a b c : Finset V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fa : ∀ s : Bool, (a,s) ∉ R) (fb : ∀ s : Bool, (b,s) ∉ R)
    (fc : ∀ s : Bool, (c,s) ∉ R)
    (ha : A ∈ xs) (hb : B ∈ xs) (hc : C ∈ xs) (hd : D ∈ xs)
    (w0 : ∀ z, LinClauseSat z A → LinClauseSat z (insert (b, true) (insert (c, true) R)))
    (w1 : ∀ z, LinClauseSat z C → LinClauseSat z (insert (a, true) (insert (b, false) (insert (c, true) R))))
    (w3 : ∀ z, LinClauseSat z B → LinClauseSat z (insert (a, true) (insert (c, false) R)))
    (w5 : ∀ z, LinClauseSat z C → LinClauseSat z (insert (a, false) (insert (b, true) (insert (c, false) R))))
    (w7 : ∀ z, LinClauseSat z D → LinClauseSat z (insert (a, false) (insert (b, false) R)))
    : ∃ added : List (LinClause V), added.length = 10 ∧ R ∈ added ∧
      IsLinDerivation F (added ++ xs) := by
  classical
  let l0 : LinClause V := (insert (b, true) (insert (c, true) R))
  have d0 : IsLinDerivation F (l0 :: xs) := by
    exact .weak base (ha) w0
  let l1 : LinClause V := (insert (a, true) (insert (b, false) (insert (c, true) R)))
  have d1 : IsLinDerivation F (l1 :: l0 :: xs) := by
    exact .weak d0 (List.mem_cons_of_mem _ (hc)) w1
  let l2 : LinClause V := (insert (a, true) (insert (c, true) R))
  have d2 : IsLinDerivation F (l2 :: l1 :: l0 :: xs) := by
    apply IsLinDerivation.res d1 (C:=l1) (D:=l0) (by simp) (by simp)
    refine ⟨b, by simp [l1], by simp [l0], ?_⟩
    ext z
    simp only [l1, l0, l2, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    grind
  let l3 : LinClause V := (insert (a, true) (insert (c, false) R))
  have d3 : IsLinDerivation F (l3 :: l2 :: l1 :: l0 :: xs) := by
    exact .weak d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hb)))) w3
  let l4 : LinClause V := (insert (a, true) R)
  have d4 : IsLinDerivation F (l4 :: l3 :: l2 :: l1 :: l0 :: xs) := by
    apply IsLinDerivation.res d3 (C:=l3) (D:=l2) (by simp) (by simp)
    refine ⟨c, by simp [l3], by simp [l2], ?_⟩
    ext z
    simp only [l3, l2, l4, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    grind
  let l5 : LinClause V := (insert (a, false) (insert (b, true) (insert (c, false) R)))
  have d5 : IsLinDerivation F (l5 :: l4 :: l3 :: l2 :: l1 :: l0 :: xs) := by
    exact .weak d4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hc)))))) w5
  let l6 : LinClause V := (insert (a, false) (insert (b, true) R))
  have d6 : IsLinDerivation F (l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: l0 :: xs) := by
    apply IsLinDerivation.res d5 (C:=l5) (D:=l0) (by simp) (by simp)
    refine ⟨c, by simp [l5], by simp [l0], ?_⟩
    ext z
    simp only [l5, l0, l6, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    grind
  let l7 : LinClause V := (insert (a, false) (insert (b, false) R))
  have d7 : IsLinDerivation F (l7 :: l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: l0 :: xs) := by
    exact .weak d6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hd)))))))) w7
  let l8 : LinClause V := (insert (a, false) R)
  have d8 : IsLinDerivation F (l8 :: l7 :: l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: l0 :: xs) := by
    apply IsLinDerivation.res d7 (C:=l7) (D:=l6) (by simp) (by simp)
    refine ⟨b, by simp [l7], by simp [l6], ?_⟩
    ext z
    simp only [l7, l6, l8, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    grind
  let l9 : LinClause V := R
  have d9 : IsLinDerivation F (l9 :: l8 :: l7 :: l6 :: l5 :: l4 :: l3 :: l2 :: l1 :: l0 :: xs) := by
    apply IsLinDerivation.res d8 (C:=l8) (D:=l4) (by simp) (by simp)
    refine ⟨a, by simp [l8], by simp [l4], ?_⟩
    ext z
    simp only [l8, l4, l9, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    grind
  exact ⟨[l9, l8, l7, l6, l5, l4, l3, l2, l1, l0], rfl, by simp [l9], d9⟩

end PEqualNP.Outside.L_pcx_181.SkewRule
