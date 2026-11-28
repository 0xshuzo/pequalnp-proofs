import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.ChargeLedger
open Finset
open scoped BigOperators
variable {Site Label : Type} [Fintype Site] [DecidableEq Site] [DecidableEq Label]

theorem bill (productive : Finset Site) (possible : Finset Label) (label : Site → Label)
    (distinct : Set.InjOn label (productive : Set Site))
    (fee charge : Site → Nat) (paid : ∀ s, charge s ≤ fee s)
    (owns : ∀ s ∈ productive, 1 ≤ fee s)
    (joint : ∀ s ∈ productive, 0 < charge s → label s ∈ possible) :
    productive.card + ∑ s, charge s ≤ (∑ s, fee s) + possible.card := by
  classical
  let hit := productive.filter (fun s => 0 < charge s)
  have img : hit.image label ⊆ possible := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact joint s (mem_filter.mp hs).1 (mem_filter.mp hs).2
  have card : hit.card ≤ possible.card := by
    have eq : (hit.image label).card = hit.card := card_image_of_injOn (fun a ha b hb e =>
      distinct (mem_filter.mp ha).1 (mem_filter.mp hb).1 e)
    exact eq ▸ card_le_card img
  have point (s : Site) : (if s ∈ productive then 1 else 0) + charge s ≤
      fee s + (if s ∈ hit then 1 else 0) := by
    have q := paid s
    by_cases hp : s ∈ productive
    · have q' := owns s hp
      by_cases hc : 0 < charge s
      · simp [hit,hp,hc] <;> omega
      · simp [hit,hp,hc] <;> omega
    · simp [hit,hp,q]
  have h := sum_le_sum (s := (univ : Finset Site)) (fun s _ => point s)
  simp only [sum_add_distrib] at h
  have left : (∑ s : Site, if s ∈ productive then 1 else 0) = productive.card := by simp
  have right : (∑ s : Site, if s ∈ hit then 1 else 0) = hit.card := by simp
  omega
end PEqualNP.Outside.L_pcx_166.ChargeLedger
