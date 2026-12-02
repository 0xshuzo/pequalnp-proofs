import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133_aux.ProductWeak
open PEqualNP.ProofComplexity
abbrev Bit := Fin 5 × Fin 2
abbrev Word := Fin 2 → Bool

def supported (e : LinEq Bit) (i : Fin 5) : Prop := ∀ v ∈ e.1, v.1 = i

def localClause (C : LinClause Bit) : Prop := ∀ e ∈ C, ∃ i, supported e i

def allowed (C : LinClause Bit) (i : Fin 5) (w : Word) : Prop :=
  ∀ e ∈ C, supported e i → ¬LinEqSat (fun v => w v.2) e

theorem onWord (e : LinEq Bit) (i : Fin 5) (he : supported e i)
    (x : Fin 5 → Word) :
    LinEqSat (fun v => x v.1 v.2) e ↔ LinEqSat (fun v => x i v.2) e := by
  have eq : e.1.filter (fun v => x v.1 v.2 = true) =
      e.1.filter (fun v => x i v.2 = true) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hx⟩
      exact ⟨hv, by simpa only [he v hv] using hx⟩
    · rintro ⟨hv, hx⟩
      exact ⟨hv, by simpa only [he v hv] using hx⟩
  unfold LinEqSat
  rw [eq]

theorem false_iff (C : LinClause Bit) (hc : localClause C) (x : Fin 5 → Word) :
    ¬LinClauseSat (fun v => x v.1 v.2) C ↔ ∀ i, allowed C i (x i) := by
  constructor
  · intro hn i e he hs ht
    exact hn ⟨e, he, (onWord e i hs x).mpr ht⟩
  · rintro ha ⟨e, he, ht⟩
    obtain ⟨i, hs⟩ := hc e he
    exact ha i e he hs ((onWord e i hs x).mp ht)

theorem weak_iff (C D : LinClause Bit) (hc : localClause C) (hd : localClause D) :
    (∀ a, LinClauseSat a C → LinClauseSat a D) ↔
      (∃ i, ¬∃ w, allowed D i w) ∨ ∀ i w, allowed D i w → allowed C i w := by
  classical
  constructor
  · intro h
    by_cases empty : ∃ i, ¬∃ w, allowed D i w
    · exact Or.inl empty
    · right
      push_neg at empty
      choose base ok using empty
      intro i w hw
      let x : Fin 5 → Word := fun j => if j = i then w else base j
      have allD : ∀ j, allowed D j (x j) := by
        intro j
        by_cases eq : j = i
        · subst j
          simpa [x] using hw
        · simpa [x, eq] using ok j
      have nd := (false_iff D hd x).mpr allD
      have nc : ¬LinClauseSat (fun v => x v.1 v.2) C := fun sc => nd (h _ sc)
      simpa [x] using (false_iff C hc x).mp nc i
  · intro h a sc
    by_contra nd
    let x : Fin 5 → Word := fun i b => a (i, b)
    have allD := (false_iff D hd x).mp nd
    rcases h with ⟨i, empty⟩ | incl
    · exact empty ⟨x i, allD i⟩
    · exact (false_iff C hc x).mpr (fun i => incl i (x i) (allD i)) sc

end PEqualNP.Outside.L_pcx_133_aux.ProductWeak
