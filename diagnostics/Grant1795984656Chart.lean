import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60340
abbrev VLabel (k q : ℕ) := Unit ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin q ⊕ Fin q
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
def hub {k:ℕ} : VLabel k 0 := .inl ()
def u0 {k:ℕ} (i:Fin k) : VLabel k 0 := .inr (.inl i)
def u1 {k:ℕ} (i:Fin k) : VLabel k 0 := .inr (.inr (.inl i))
def u2 {k:ℕ} (i:Fin k) : VLabel k 0 := .inr (.inr (.inr (.inl i)))
def tri {k v : ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : Finset (Fin v) :=
  {σ (u0 i),σ (u1 i),σ (u2 i)}
theorem labelPartition {v k:ℕ} (size : v=1+3*k) (z:Fin v) (T:Finset (Finset (Fin v)))
    (ct : T.card=k) (cover : ∀x:Fin v,x≠z → ∃s∈T,x∈s)
    (triple : ∀s∈T,s.card=3) (P : Fin v → Prop) (point : ∀s∈T,∃x∈s,P x) :
    ∃(σ:VLabel k 0 ≃ Fin v) (e:Fin k ≃ T), σ hub=z ∧
      (∀i, tri σ i=(e i).val) ∧ ∀i,P (σ (u0 i)) := by
  classical
  let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simpa using ct : Fintype.card T=k)).symm
  let V (i:Fin k) := (e i).val
  have mark (i:Fin k) : ∃x:V i,P x.val := by
    obtain ⟨x,hx,px⟩ := point _ (e i).property
    exact ⟨⟨x,hx⟩,px⟩
  choose pick atP using mark
  let b (i:Fin k) : Fin 3 ≃ V i :=
    (Fintype.equivFinOfCardEq (by simpa [V] using triple _ (e i).property : Fintype.card (V i)=3)).symm
  let d (i:Fin k) := (b i).trans (Equiv.swap (b i 0) (pick i))
  let f : VLabel k 0 → Fin v := Sum.elim (fun _=>z) (Sum.elim (fun i=>(d i 0).val)
    (Sum.elim (fun i=>(d i 1).val) (Sum.elim (fun i=>(d i 2).val) (Sum.elim Fin.elim0 Fin.elim0))))
  have sur : Function.Surjective f := by
    intro x
    by_cases h : x=z
    · exact ⟨hub,h.symm⟩
    · obtain ⟨s,hs,hx⟩ := cover x h
      obtain ⟨i,eq⟩ := e.surjective ⟨s,hs⟩
      have ei : V i=s := congrArg Subtype.val eq
      obtain ⟨t,et⟩ := (d i).surjective ⟨x,ei.symm ▸ hx⟩
      have ex := congrArg Subtype.val et
      fin_cases t
      · exact ⟨u0 i,ex⟩
      · exact ⟨u1 i,ex⟩
      · exact ⟨u2 i,ex⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,by
    simp only [VLabel,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit];omega⟩
  let σ := Equiv.ofBijective f bij
  refine ⟨σ,e,rfl,fun i=>?_,fun i=>?_⟩
  · ext x
    change x∈({(d i 0).val,(d i 1).val,(d i 2).val}:Finset (Fin v)) ↔ x∈V i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl) <;> exact Subtype.property _
    · intro hx; obtain ⟨t,et⟩ := (d i).surjective ⟨x,hx⟩
      have ex := congrArg Subtype.val et
      fin_cases t <;> simp_all
  · change P ((Equiv.swap (b i 0) (pick i) (b i 0)).val)
    rw [Equiv.swap_apply_left]; exact atP i
end PEqualNP.Outside.L_meta_60340
