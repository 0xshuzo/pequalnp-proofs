import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_165.OwnerPrice
open PEqualNP.ProofComplexity

abbrev Board (m n : ℕ) := Fin n → Option (Fin m)

def bits {m n} (p : Board m n) (v : Fin m × Fin n) : Bool :=
  decide (p v.2 = some v.1)

def meet {m n} (p q : Board m n) : Board m n :=
  fun h => if p h = q h then p h else none

theorem bit_parent {m n} (p q : Board m n) (v : Fin m × Fin n) :
    bits (meet p q) v = bits p v ∨ bits (meet p q) v = bits q v := by
  by_cases same : p v.2 = q v.2
  · exact Or.inl (by simp [bits, meet, same])
  · by_cases first : p v.2 = some v.1
    · have second : q v.2 ≠ some v.1 := fun h => same (first.trans h.symm)
      exact Or.inr (by simp [bits, meet, same, second])
    · exact Or.inl (by simp [bits, meet, same, first])

theorem meet_misses {m n} {p q : Board m n} {c : Clause (Fin m × Fin n)}
    (hp : ¬ ClauseSat (bits p) c) (hq : ¬ ClauseSat (bits q) c) :
    ¬ ClauseSat (bits (meet p q)) c := by
  rintro ⟨l, hl, e⟩
  rcases bit_parent p q l.1 with a | b
  · exact hp ⟨l, hl, a.symm.trans e⟩
  · exact hq ⟨l, hl, b.symm.trans e⟩

abbrev Shores (m n : ℕ) := Fin n → Finset (Option (Fin m))
def Inside {m n} (U : Shores m n) (p : Board m n) := ∀ h, p h ∈ U h
abbrev Corner {m n} (U : Shores m n) :=
  (h : Fin n) → {v : Option (Fin m) // v ∈ U h ∧ (none ∈ U h → v = none)}

def boardOf {m n} {U : Shores m n} (x : Corner U) : Board m n := fun h => (x h).val

theorem apart {m n} {U : Shores m n} {x y : Corner U}
    (inside : Inside U (meet (boardOf x) (boardOf y))) : x = y := by
  funext h
  apply Subtype.ext
  by_contra ne
  have absent : none ∈ U h := by
    have hh := inside h
    simpa [meet, boardOf, ne] using hh
  exact ne (((x h).property.2 absent).trans ((y h).property.2 absent).symm)

theorem price {m n k} (U : Shores m n) (C : Fin k → Clause (Fin m × Fin n))
    (coding : ∀ p : Board m n, Inside U p ↔ ∃ j, ¬ ClauseSat (bits p) (C j)) :
    Fintype.card (Corner U) ≤ k := by
  classical
  have h (x : Corner U) : ∃ j, ¬ ClauseSat (bits (boardOf x)) (C j) :=
    (coding _).mp (fun h => (x h).property.1)
  choose idx misses using h
  have inj : Function.Injective idx := by
    intro x y eq
    apply apart
    apply (coding _).mpr
    exact ⟨idx x, meet_misses (misses x) (eq.symm ▸ misses y)⟩
  simpa using Fintype.card_le_of_injective idx inj

def piece {m n} (U : Shores m n) (x : Corner U) : Clause (Fin m × Fin n) :=
  Finset.univ.filter (fun l =>
    if none ∈ U l.1.2 then l.2 = true ∧ some l.1.1 ∉ U l.1.2
    else l.2 = false ∧ some l.1.1 = (x l.1.2).val)

theorem represented {m n} (U : Shores m n) (p : Board m n) :
    Inside U p ↔ ∃ x : Corner U, ¬ ClauseSat (bits p) (piece U x) := by
  classical
  constructor
  · intro hi
    let x : Corner U := fun h =>
      if a : none ∈ U h then ⟨none, a, fun _ => rfl⟩
      else ⟨p h, hi h, fun z => (a z).elim⟩
    refine ⟨x, ?_⟩
    rintro ⟨⟨⟨r,h⟩,s⟩, mem, eq⟩
    have sel := (Finset.mem_filter.mp mem).2
    by_cases a : none ∈ U h
    · obtain ⟨sgn, bad⟩ : s = true ∧ some r ∉ U h := by simpa [a] using sel
      have b : p h = some r := by simpa [bits, sgn] using eq
      exact bad (b ▸ hi h)
    · obtain ⟨sgn, good⟩ : s = false ∧ some r = p h := by simpa [x,a] using sel
      simpa [bits, sgn, good] using eq
  · rintro ⟨x, miss⟩ h
    by_contra bad
    apply miss
    by_cases a : none ∈ U h
    · cases e : p h with
      | none => exact (bad (e.symm ▸ a)).elim
      | some r =>
        exact ⟨((r,h),true), by simpa [piece, a, ← e] using bad, by simp [bits,e]⟩
    · obtain ⟨r, er⟩ : ∃ r, (x h).val = some r := by
        cases e : (x h).val with
        | none => exact (a (e ▸ (x h).property.1)).elim
        | some r => exact ⟨r,rfl⟩
      have ne : p h ≠ some r := by
        intro e
        apply bad
        rw [e, ← er]
        exact (x h).property.1
      exact ⟨((r,h),false), by simp [piece, a, er], by simp [bits, ne]⟩

end PEqualNP.Outside.L_pcx_165.OwnerPrice
