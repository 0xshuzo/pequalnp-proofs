import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177.MovePrefix
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev C (V : Type) := LinClause V

def avoid (bank p : List (C V)) := p.filter fun x => decide (x ∉ bank)
def common (bank p : List (C V)) := p.filter fun x => decide (x ∈ bank)
theorem available {x : C V} {bank p : List (C V)} (mem : x ∈ p) : x ∈ avoid bank p ++ bank := by
  by_cases h : x ∈ bank
  · exact List.mem_append.mpr (Or.inr h)
  · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨mem,decide_eq_true h⟩))

theorem move {F F' : Set (C V)} {bank p : List (C V)}
    (keep : F ⊆ F') (b : IsLinDerivation F' bank) (d : IsLinDerivation F p) :
    IsLinDerivation F' (avoid bank p ++ bank) := by
  induction d with
  | nil => simpa [avoid] using b
  | @ax p Q d mem ih =>
    by_cases h : Q ∈ bank
    · simpa [avoid,h] using ih
    · simpa [avoid,h] using IsLinDerivation.ax ih (keep mem)
  | @res p A B R d a c step ih =>
    by_cases h : R ∈ bank
    · simpa [avoid,h] using ih
    · simpa [avoid,h] using IsLinDerivation.res ih (available a) (available c) step
  | @weak p A Q d a step ih =>
    by_cases h : Q ∈ bank
    · simpa [avoid,h] using ih
    · simpa [avoid,h] using IsLinDerivation.weak ih (available a) step

theorem lengths (B p : List (C V)) : (avoid B p).length + (common B p).length = p.length := by
  induction p with
  | nil => simp [avoid,common]
  | cons x p ih =>
    by_cases h : x∈B <;> simp [avoid,common,h] at ih ⊢ <;> omega

theorem price (B p : List (C V)) (nd : B.Nodup) :
    (avoid B p ++ B).length ≤ p.length + (avoid p B).length := by
  have hn : (common p B).Nodup := nd.filter _
  have sub : (common p B).toFinset ⊆ (common B p).toFinset := by
    intro x h
    simpa [common,and_comm] using h
  have lower := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at lower
  have upper := List.toFinset_card_le (common B p)
  have left := lengths B p
  have right := lengths p B
  simp only [List.length_append]
  omega

theorem capped {F F' : Set (C V)} {B p : List (C V)} (keep : F ⊆ F')
    (bank : IsLinDerivation F' B) (d : IsLinDerivation F p) (e : ∅ ∈ p)
    (nd : B.Nodup) (floor : ∀ t, IsLinDerivation F' (t++B) → (∅ : C V)∈t++B → 108 ≤ (t++B).length) :
    108 ≤ p.length + (avoid p B).length := by
  exact (floor _ (move keep bank d) (available e)).trans (price B p nd)
end PEqualNP.Outside.L_pcx_177.MovePrefix
