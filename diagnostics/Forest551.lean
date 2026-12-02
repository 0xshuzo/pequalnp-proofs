import Mathlib
namespace PC551
open Finset
open scoped BigOperators
abbrev Cell (n : Nat) := Fin n × Fin n
abbrev Vec (n : Nat) := Cell n → ℚ

def flow {n : Nat} (W : Finset (Cell n)) : Submodule ℚ (Vec n) where
  carrier := {z | (∀ e,e∉W → z e=0) ∧ (∀ r,∑ c : Fin n,z (r,c)=0) ∧ (∀ c,∑ r : Fin n,z (r,c)=0)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ao,ar,ac⟩ ⟨bo,br,bc⟩
    exact ⟨fun e h=>by simp [ao e h,bo e h],fun r=>by simp [Finset.sum_add_distrib,ar,br],
      fun c=>by simp [Finset.sum_add_distrib,ac,bc]⟩
  smul_mem' := by
    rintro s a ⟨ao,ar,ac⟩
    exact ⟨fun e h=>by simp [ao e h],fun r=>by simp [←Finset.mul_sum,ar],
      fun c=>by simp [←Finset.mul_sum,ac]⟩

theorem fiber_cost {α β : Type*} [DecidableEq α] [DecidableEq β] (Z : Finset α) (f : α → β)
    (two : ∀ a∈Z,∃ b∈Z,b≠a ∧ f b=f a) : 2*(Z.image f).card ≤ Z.card := by
  classical
  have lower (v : β) (hv : v∈Z.image f) : 2 ≤ (Z.filter fun x=>f x=v).card := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb,ba,same⟩ := two a ha
    apply Finset.one_lt_card.mpr
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,same⟩,a,Finset.mem_filter.mpr ⟨ha,rfl⟩,ba⟩
  calc
    _ = ∑ _v∈Z.image f,(2 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ v∈Z.image f,(Z.filter fun x=>f x=v).card := Finset.sum_le_sum lower
    _ = Z.card := (Finset.card_eq_sum_card_fiberwise (f:=f) (t:=Z.image f)
      (fun a ha=>Finset.mem_image_of_mem f ha)).symm

theorem elsewhere {α : Type*} [Fintype α] [DecidableEq α] (f : α→ℚ)
    (sum0 : ∑ i,f i=0) (a : α) (nz : f a≠0) : ∃ b,b≠a ∧ f b≠0 := by
  by_contra! h
  have atA : ∑ i,f i=f a := Finset.sum_eq_single a (fun j _ ja=>h j ja) (by simp)
  exact nz (atA.symm.trans sum0)

def observe {n : Nat} (W K : Finset (Cell n)) : flow W →ₗ[ℚ] (↥K→ℚ) where
  toFun z := fun e=>z.val e.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem observe_inj {n : Nat} (W K : Finset (Cell n))
    (acyc : ∀ Z : Finset (Cell n), Z⊆W\K → Z.Nonempty →
      Z.card<(Z.image Prod.fst).card+(Z.image Prod.snd).card) : Function.Injective (observe W K) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro z zero
  have vanish (e : Cell n) (ek : e∈K) : z.val e=0 := congrFun zero ⟨e,ek⟩
  let Z := Finset.univ.filter (fun e : Cell n=>z.val e≠0)
  have mem (e : Cell n) : e∈Z ↔ z.val e≠0 := by simp [Z]
  have sub : Z⊆W\K := by
    intro e he
    have nz := (mem e).mp he
    exact Finset.mem_sdiff.mpr ⟨by by_contra ew;exact nz (z.property.1 e ew),fun ek=>nz (vanish e ek)⟩
  apply Subtype.ext
  funext e
  change z.val e=0
  by_contra nz
  have rank := acyc Z sub ⟨e,(mem e).mpr nz⟩
  have row := fiber_cost Z Prod.fst (by
    rintro ⟨r,c⟩ hm
    obtain ⟨d,dc,zd⟩ := elsewhere (fun j=>z.val (r,j)) (z.property.2.1 r) c ((mem _).mp hm)
    exact ⟨(r,d),(mem _).mpr zd,fun eq=>dc (congrArg Prod.snd eq),rfl⟩)
  have col := fiber_cost Z Prod.snd (by
    rintro ⟨r,c⟩ hm
    obtain ⟨s,sr,zs⟩ := elsewhere (fun i=>z.val (i,c)) (z.property.2.2 c) r ((mem _).mp hm)
    exact ⟨(s,c),(mem _).mpr zs,fun eq=>sr (congrArg Prod.fst eq),rfl⟩)
  omega
end PC551
