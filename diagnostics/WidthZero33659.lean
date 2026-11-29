import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33659

abbrev Edge (k : Nat) := Fin k × Fin k
def tag {k : Nat} (e : Edge k) := k + e.1.val*k + e.2.val
def verts {k : Nat} (E : Finset (Edge k)) := (Finset.range k) ∪ E.image tag
def Decomp {k : Nat} (E : Finset (Edge k)) (joint : Edge k → Edge k → Prop)
    (width t : Nat) (par : Fin (t+1) → Fin (t+1)) (B : Fin (t+1) → Finset Nat) : Prop :=
  par 0 = 0 ∧ (∀ i, i ≠ 0 → par i < i) ∧
  (∀ i, B i ⊆ verts E ∧ (B i).card ≤ width+1) ∧
  (∀ v ∈ verts E, ∃ a, v ∈ B a ∧ ∀ i, v ∈ B i → i ≠ a → i ≠ 0 ∧ v ∈ B (par i)) ∧
  (∀ e ∈ E, (∃ i, tag e ∈ B i ∧ e.1.val ∈ B i) ∧ (∃ i, tag e ∈ B i ∧ e.2.val ∈ B i)) ∧
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → joint e f → ∃ i, tag e ∈ B i ∧ tag f ∈ B i

theorem decomposition_mono {k : Nat} {E : Finset (Edge k)} {joint : Edge k → Edge k → Prop}
    {w t v par B} (d : Decomp E joint w t par B) (h : w ≤ v) : Decomp E joint v t par B := by
  rcases d with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨h₀,h₁,fun i => ⟨(h₂ i).1, le_trans (h₂ i).2 (by omega)⟩, h₃,h₄,h₅⟩

theorem empty_tree {k : Nat} (joint : Edge k → Edge k → Prop) :
    ∃ (t : Nat) par B, Decomp (∅ : Finset (Edge k)) joint 0 t par B := by
  classical
  let B (i : Fin (k+1)) : Finset Nat := if i.val < k then {i.val} else ∅
  refine ⟨k, fun _ => 0, B, rfl, ?_, ?_, ?_, by simp, by simp⟩
  · intro i hn
    have h : i.val ≠ 0 := fun h => hn (Fin.ext h)
    change 0 < i.val
    omega
  · intro i
    by_cases h : i.val < k <;> simp [B, h, verts]
  · intro v hv
    have bound : v < k := by simpa [verts] using hv
    let a : Fin (k+1) := ⟨v, by omega⟩
    refine ⟨a, by simp [B,a,bound], ?_⟩
    intro i mem ne
    by_cases h : i.val < k
    · have e : v=i.val := by simpa [B,h] using mem
      exact (ne (Fin.ext e.symm)).elim
    · simp [B,h] at mem

theorem width_zero_iff {k : Nat} (E : Finset (Edge k)) (joint : Edge k → Edge k → Prop) :
    (∃ (t : Nat) par B, Decomp E joint 0 t par B) ↔ E=∅ := by
  classical
  constructor
  · rintro ⟨t,par,B,d⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨i,ht,hv⟩ := (d.2.2.2.2.1 e he).1
    have hcard := (d.2.2.1 i).2
    have h := Finset.card_le_one.mp hcard (tag e) ht e.1.val hv
    have hi := e.1.isLt
    dsimp [tag] at h
    omega
  · rintro rfl
    exact empty_tree joint

end PEqualNP.Outside.L_meta_33659
