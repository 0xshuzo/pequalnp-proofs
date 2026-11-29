import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60340
theorem rowCard : Fintype.card {x : Finset (Fin 5) // (0 : Fin 5) ∉ x} = 16 := by decide +kernel
end PEqualNP.Outside.L_meta_60340

theorem PEqualNP.Outside.L_meta_60340 : ¬ (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ (v : Nat) (b : Fin n), 0 < v →
    let P := 2^(n-1)
    v < P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      let real := fun e : Finset (Fin v) =>
        Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
      let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
      let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
      let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
        ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
          valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
      let full := fun (F : Finset (Finset (Fin v))) (h : Nat) => works F (v*h) (v/2*h*P)
      v % 2 = 0 → ∀ h : Nat, h % 2 = 1 →
        ((∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
           (∃ j : Nat, j % 2 = 1 ∧ full F j) → full F h) ↔ v < 3*h+7) ∧
        (3*h+7 ≤ v → ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
          ∀ j : Nat, full F j ↔ j % 2 = 0 ∨ h+2 ≤ j) ∧
        (v = 3*h+7 → ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
          ((∃ j : Nat, j % 2 = 1 ∧ full F j) ∧ ¬ full F h) ↔
            ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
              (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
              (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
                ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
              ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s)) := by
  intro claimed
  let row : Fin 16 ≃ {x : Finset (Fin 5) // (0 : Fin 5) ∉ x} :=
    (Fintype.equivFinOfCardEq PEqualNP.Outside.L_meta_60340.rowCard).symm
  let F : Finset (Finset (Fin 10)) := {∅}
  have malformed : ¬ (∀ e ∈ F, e.card = 2) := by
    intro he
    have p := he ∅ (Finset.mem_singleton_self _)
    simp at p
  have criterion := (claimed 5 10 0 (by decide) (by decide) row (by decide) 1 (by decide)).2.2 (by decide) F
  obtain ⟨z,T,card,_,groups,_⟩ := criterion.mp (fun allPairs=>False.elim (malformed allPairs))
  obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0<T.card by omega)
  obtain ⟨x,_,edge⟩:=(groups s hs).2.2.1
  simpa [F] using edge
