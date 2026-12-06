import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26257

private lemma colorNorm_injective (a b : Fin 3) (hab : a ≠ b) :
    Function.Injective (fun z : Fin 3 => if z = a then (0 : Fin 3) else if z = b then 1 else 2) := by
  intro x y hxy
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

end PEqualNP.Outside.L_lib_26257

open PEqualNP.Outside.L_lib_26257

set_option maxRecDepth 100000 in

theorem PEqualNP.Outside.L_lib_26257 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 4), (0, 8), (0, 9), (1, 2), (1, 5), (1, 8), (2, 6), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (6, 7), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst E
  let edges : List (Fin 10 × Fin 10) :=
    [ (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
      (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩),
      (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩),
      (⟨1, by decide⟩, ⟨8, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩),
      (⟨2, by decide⟩, ⟨8, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩),
      (⟨3, by decide⟩, ⟨5, by decide⟩), (⟨3, by decide⟩, ⟨6, by decide⟩),
      (⟨3, by decide⟩, ⟨7, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩),
      (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨7, by decide⟩, ⟨9, by decide⟩),
      (⟨8, by decide⟩, ⟨9, by decide⟩) ]
  have hnoNorm : ¬ ∃ c : Fin 10 → Fin 3,
      c ⟨3, by decide⟩ = 0 ∧ c ⟨4, by decide⟩ = 1 ∧
      ∀ e ∈ edges, c e.1 ≠ c e.2 := by
    rintro ⟨d, hd3, hd4, hedges⟩
    have edge (u v : Fin 10) (huv : (u, v) ∈ edges) : d u ≠ d v := hedges (u, v) huv
    have h35 : d ⟨3, by decide⟩ ≠ d ⟨5, by decide⟩ := edge _ _ (by simp [edges])
    have h36 : d ⟨3, by decide⟩ ≠ d ⟨6, by decide⟩ := edge _ _ (by simp [edges])
    have h37 : d ⟨3, by decide⟩ ≠ d ⟨7, by decide⟩ := edge _ _ (by simp [edges])
    have h67 : d ⟨6, by decide⟩ ≠ d ⟨7, by decide⟩ := edge _ _ (by simp [edges])
    have h12 : d ⟨1, by decide⟩ ≠ d ⟨2, by decide⟩ := edge _ _ (by simp [edges])
    have h15 : d ⟨1, by decide⟩ ≠ d ⟨5, by decide⟩ := edge _ _ (by simp [edges])
    have h26 : d ⟨2, by decide⟩ ≠ d ⟨6, by decide⟩ := edge _ _ (by simp [edges])
    have h04 : d ⟨0, by decide⟩ ≠ d ⟨4, by decide⟩ := edge _ _ (by simp [edges])
    have h45 : d ⟨4, by decide⟩ ≠ d ⟨5, by decide⟩ := edge _ _ (by simp [edges])
    have h02 : d ⟨0, by decide⟩ ≠ d ⟨2, by decide⟩ := edge _ _ (by simp [edges])
    have h08 : d ⟨0, by decide⟩ ≠ d ⟨8, by decide⟩ := edge _ _ (by simp [edges])
    have h18 : d ⟨1, by decide⟩ ≠ d ⟨8, by decide⟩ := edge _ _ (by simp [edges])
    have h28 : d ⟨2, by decide⟩ ≠ d ⟨8, by decide⟩ := edge _ _ (by simp [edges])
    have h09 : d ⟨0, by decide⟩ ≠ d ⟨9, by decide⟩ := edge _ _ (by simp [edges])
    have h79 : d ⟨7, by decide⟩ ≠ d ⟨9, by decide⟩ := edge _ _ (by simp [edges])
    have h89 : d ⟨8, by decide⟩ ≠ d ⟨9, by decide⟩ := edge _ _ (by simp [edges])
    simp only [hd3, hd4] at *
    generalize h5 : d ⟨5, by decide⟩ = c5
    fin_cases c5 <;> simp_all
    all_goals
      generalize h6 : d ⟨6, by decide⟩ = c6
      fin_cases c6 <;> simp_all
    all_goals
      generalize h7 : d ⟨7, by decide⟩ = c7
      fin_cases c7 <;> simp_all
    all_goals
      generalize h1 : d ⟨1, by decide⟩ = c1
      fin_cases c1 <;> simp_all
    all_goals
      generalize h2 : d ⟨2, by decide⟩ = c2
      fin_cases c2 <;> simp_all
    all_goals
      generalize h0 : d ⟨0, by decide⟩ = c0
      fin_cases c0 <;> simp_all
    all_goals
      generalize h8 : d ⟨8, by decide⟩ = c8
      fin_cases c8 <;> simp_all
    all_goals
      generalize h9 : d ⟨9, by decide⟩ = c9
      fin_cases c9 <;> simp_all
  rintro ⟨col, hcol⟩
  let c : Fin 10 → Fin 3 := fun i => col i.val
  have hproper : ∀ e ∈ edges, c e.1 ≠ c e.2 := by
    intro e he
    have he'' : (e.1.val, e.2.val) ∈ edges.map (fun p => (p.1.val, p.2.val)) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have he' : (e.1.val, e.2.val) ∈
        ([(0, 2), (0, 4), (0, 8), (0, 9), (1, 2), (1, 5), (1, 8), (2, 6),
          (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (6, 7), (7, 9),
          (8, 9)] : List (ℕ × ℕ)) := by
      simpa [edges] using he''
    exact hcol (e.1.val, e.2.val) he'
  let a := c ⟨3, by decide⟩
  let b := c ⟨4, by decide⟩
  have hab : a ≠ b := by
    have := hproper (⟨3, by decide⟩, ⟨4, by decide⟩) (by simp [edges])
    exact this
  let norm : Fin 3 → Fin 3 := fun z => if z = a then 0 else if z = b then 1 else 2
  have hnorm_inj : Function.Injective norm := by
    simpa [norm] using colorNorm_injective a b hab
  apply hnoNorm
  refine ⟨fun i => norm (c i), ?_, ?_, ?_⟩
  · simp [norm, a]
  · simp [norm, a, b]
    exact Ne.symm hab
  · intro e he
    intro heq
    exact hproper e he (hnorm_inj heq)
