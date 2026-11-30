import PEqualNP.Defs

namespace PEqualNP.Outside.Grant1796056475Pencils

def points : Finset ℕ := {0,1,3,9}
def bad (r : Fin 9) : Finset ℕ := {26+4*r.val,27+4*r.val,28+4*r.val}

theorem escape (K : Finset ℕ) (budget : K.card ≤ 12) (hpts : points ⊆ K) :
    ∃ r : Fin 9, ∀ w ∈ K, w ∉ bad r := by
  classical
  by_contra! no
  have separate {r t : Fin 9} {w : ℕ} (a:w∈bad r) (b:w∈bad t) : r=t := by
    simp only [bad,Finset.mem_insert,Finset.mem_singleton] at a b
    apply Fin.ext
    rcases a with a|a|a <;> rcases b with b|b|b <;> omega
  have outside {r : Fin 9} {w : ℕ} (a:w∈bad r) : w∉points := by
    simp only [bad,Finset.mem_insert,Finset.mem_singleton] at a
    simp only [points,Finset.mem_insert,Finset.mem_singleton,not_or]
    rcases a with h|h|h <;> omega
  let port (r:Fin 9) : ↥(K \ points) :=
    ⟨(no r).choose, Finset.mem_sdiff.mpr ⟨(no r).choose_spec.1,outside (no r).choose_spec.2⟩⟩
  have inject : Function.Injective port := by
    intro r t eqn
    have hs : (no r).choose=(no t).choose := congrArg (fun u : ↥(K \ points) => u.val) eqn
    exact separate ((no r).choose_spec.2) (hs.symm ▸ (no t).choose_spec.2)
  have card:=Fintype.card_le_of_injective port inject
  simp only [Fintype.card_fin,Fintype.card_coe,Finset.card_sdiff_of_subset hpts] at card
  have four:points.card=4:=by decide
  omega

end PEqualNP.Outside.Grant1796056475Pencils
