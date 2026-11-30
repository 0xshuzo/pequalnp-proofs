import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18963
abbrev G : SimpleGraph (Fin 26) := SimpleGraph.fromRel fun (p l : Fin 26) =>
  p.val < 13 ∧ 13 ≤ l.val ∧ (p.val+l.val)%13 ∈ ([0,1,3,9] : List ℕ)
abbrev flag (p l : Fin 13) : Sym2 (Fin 26) := s(Fin.castAdd 13 p,Fin.natAdd 13 l)
def star : Finset (Sym2 (Fin 26)) := {flag 0 0,flag 0 1,flag 0 3,flag 0 9}
def spread : Finset (Sym2 (Fin 26)) := {flag 0 1,flag 1 0,flag 2 12,flag 3 11,flag 4 10}
def K : Finset (Fin 26) := Finset.univ.filter fun v => 0 < v.val ∧ v.val < 13
def D : Finset (Fin 13) := {0,1,3,9}
def M (d : Fin 13) : Finset (Sym2 (Fin 26)) := Finset.univ.image fun p : Fin 13 => flag p (d-p)
def profile (U : Finset (Sym2 (Fin 26))) (a b : ℕ) : Prop :=
    4 ≤ b ∧ 4 ≤ U.card ∧ 52+a+b ≤ 63+U.card+1 ∧
    (∀ d ∈ D, 13 ≤ a+(U ∩ M d).card ∧ b < U.card+(U ∩ M d).card) ∧
    (∃ d ∈ D, 4*(U ∩ M d).card ≤ U.card) ∧ ¬ (13+U.card ≤ a+b)
instance (U : Finset (Sym2 (Fin 26))) (a b : ℕ) : Decidable (profile U a b) := by
  unfold profile
  infer_instance
def pgRelB (u v : ℕ) : Bool :=
  decide (u < 13) && decide (13 ≤ v) && ([0, 1, 3, 9].contains ((u + v) % 13))

def pgAdjB (u v : ℕ) : Bool :=
  pgRelB u v || pgRelB v u

lemma adj_iff (u v : Fin 26) : G.Adj u v ↔ pgAdjB u.val v.val = true := by
  simp only [G, SimpleGraph.fromRel_adj, pgAdjB, pgRelB, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, h⟩
    tauto
  · intro h
    refine ⟨?_, by tauto⟩
    intro heq
    subst heq
    rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> omega

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem starCounterprofile :
    star.card = 4 ∧ K.card = 12 ∧ (∀ d ∈ D, (star ∩ M d).card = 1) ∧ profile star 12 4 ∧
    (∀ p l : Fin 13, flag p l ∈ star → G.Adj (Fin.castAdd 13 p) (Fin.natAdd 13 l)) ∧
    (∀ u v : Fin 26, G.Adj u v → s(u,v) ∈ star ∨ u ∈ K ∨ v ∈ K) := by
  simp only [adj_iff]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem spreadCounterprofile :
    spread.card = 5 ∧ profile spread 13 4 ∧
    (∀ p l : Fin 13, flag p l ∈ spread → G.Adj (Fin.castAdd 13 p) (Fin.natAdd 13 l)) ∧
    (∀ p : Fin 13, G.Adj (Fin.castAdd 13 p) (Fin.natAdd 13 (-p)) ∧ flag p (-p) ∉ spread) := by
  simp only [adj_iff]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_18963
