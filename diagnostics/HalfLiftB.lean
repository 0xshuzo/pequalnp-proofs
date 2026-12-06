import Mathlib
import PEqualNP.Defs

namespace LiftSpan

variable {α : Type*} [Fintype α] [DecidableEq α]

def edge (i j : α) : (α ⊕ α) → ZMod 2 :=
  Sum.elim (fun u => if u=i then 1 else 0) (fun u => if u=j then 1 else 0)

def space (R : α → α → Prop) : Submodule (ZMod 2) ((α ⊕ α) → ZMod 2) :=
  Submodule.span (ZMod 2) {z | ∃ i j, R i j ∧ z=edge i j}

def passes (R : α → α → Prop) := (fun _ => (1 : ZMod 2)) ∈ space R

theorem rowMem {R : α → α → Prop} {i j} (h : R i j) : edge i j ∈ space R :=
  Submodule.subset_span ⟨i,j,h,rfl⟩

theorem ofVirtualMatching {R : α → α → Prop} (p : Equiv.Perm α)
    (h : ∀ i, edge i (p i) ∈ space R) : passes R := by
  classical
  have s := (space R).sum_mem (t := Finset.univ) (fun i _ => h i)
  have eq : ∑ i : α, edge i (p i) = (fun _ => 1) := by
    funext u
    cases u with
    | inl i => simp [edge,Finset.sum_apply]
    | inr j =>
      have iff (i : α) : j=p i ↔ i=p.symm j := by
        constructor
        · rintro rfl; simp
        · rintro rfl; simp
      simp [edge,Finset.sum_apply,iff]
  rwa [eq] at s

theorem ofMatching {R : α → α → Prop} (p : Equiv.Perm α) (h : ∀ i, R i (p i)) :
    passes R := ofVirtualMatching p (fun i => rowMem (h i))

theorem ofHubs {R : α → α → Prop} (a b : α) (left : ∀ j, R a j) (right : ∀ i, R i b) :
    passes R := by
  apply ofVirtualMatching (Equiv.refl α)
  intro i
  have h := (space R).add_mem ((space R).add_mem (rowMem (right i)) (rowMem (left b))) (rowMem (left i))
  have eq : edge i b + edge a b + edge a i = edge i i := by
    funext k
    cases k with
    | inl u =>
      change ((if u=i then 1 else 0 : ZMod 2) + (if u=a then 1 else 0) +
        (if u=a then 1 else 0)) = (if u=i then 1 else 0)
      split_ifs <;> decide
    | inr u =>
      change ((if u=b then 1 else 0 : ZMod 2) + (if u=b then 1 else 0) +
        (if u=i then 1 else 0)) = (if u=i then 1 else 0)
      split_ifs <;> decide
  exact eq ▸ h

theorem isolated {R : α → α → Prop} (k : α ⊕ α)
    (zero : ∀ i j, R i j → edge i j k=0) : ¬ passes R := by
  intro ht
  let K : Submodule (ZMod 2) ((α ⊕ α) → ZMod 2) :=
    { carrier := {z | z k=0}
      zero_mem' := rfl
      add_mem' := by intro x y hx hy; change x k + y k=0; rw [hx,hy,add_zero]
      smul_mem' := by intro c x hx; change c * x k=0; rw [hx,mul_zero] }
  have sub : space R ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,ij,rfl⟩
    exact zero i j ij
  have falseEq : (1 : ZMod 2)=0 := sub ht
  exact one_ne_zero falseEq

theorem noLeft {R : α → α → Prop} (a : α) (none : ∀ j, ¬R a j) : ¬passes R := by
  apply isolated (Sum.inl a)
  intro i j h
  have ne : a≠i := fun e => none j (e ▸ h)
  simp [edge,ne]

theorem noRight {R : α → α → Prop} (b : α) (none : ∀ i, ¬R i b) : ¬passes R := by
  apply isolated (Sum.inr b)
  intro i j h
  have ne : b≠j := fun e => none i (e ▸ h)
  simp [edge,ne]

end LiftSpan
namespace LiftHall
open Finset
abbrev Part (m k : ℕ) := {S : Finset (Fin m) // S.card=k}
abbrev Perfect (R : Fin m → Fin m → Prop) := ∃ σ : Equiv.Perm (Fin m), ∀ i, R i (σ i)

def lifted (R : Fin m → Fin m → Prop) (P Q : Part m k) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), P.val.map σ.toEmbedding = Q.val ∧ ∀ i ∈ P.val, R i (σ i)

def permPart (σ : Equiv.Perm (Fin m)) (k : ℕ) : Equiv.Perm (Part m k) where
  toFun P := ⟨P.val.map σ.toEmbedding,by simp [P.property]⟩
  invFun P := ⟨P.val.map σ.symm.toEmbedding,by simp [P.property]⟩
  left_inv P := by apply Subtype.ext; ext i; simp
  right_inv P := by apply Subtype.ext; ext i; simp

theorem liftPass {R : Fin m → Fin m → Prop} (pm : Perfect R) (k : ℕ) :
    LiftSpan.passes (lifted (k:=k) R) := by
  obtain ⟨σ,h⟩ := pm
  exact LiftSpan.ofMatching (permPart σ k) (fun P => ⟨σ,rfl,fun i _ => h i⟩)

theorem rectangle {R : Fin m → Fin m → Prop} (bad : ¬Perfect R) :
    ∃ S T : Finset (Fin m), S.card+T.card=m+1 ∧ ∀ i∈S, ∀ j∈T, ¬R i j := by
  classical
  let N := fun i => Finset.univ.filter (R i)
  have fail : ¬∀ S : Finset (Fin m), S.card ≤ (S.biUnion N).card := by
    intro h
    obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp h
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
    exact bad ⟨σ,fun i => (Finset.mem_filter.mp (mem i)).2⟩
  push_neg at fail
  obtain ⟨S,hs⟩ := fail
  have cap : S.card ≤ m := by simpa using Finset.card_le_univ S
  have u : m+1-S.card ≤ (Finset.univ \ S.biUnion N).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,subset,ct⟩ := Finset.exists_subset_card_eq u
  refine ⟨S,T,by omega,?_⟩
  intro i si j tj e
  exact (Finset.mem_sdiff.mp (subset tj)).2
    (Finset.mem_biUnion.mpr ⟨i,si,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩)

theorem blockLeft {R : Fin m → Fin m → Prop} {S T : Finset (Fin m)}
    (size : m < S.card+T.card) (ban : ∀ i∈S, ∀ j∈T, ¬R i j) (P : Part m k)
    (sub : S ⊆ P.val) : ∀ Q, ¬ lifted R P Q := by
  intro Q h
  obtain ⟨σ,_,e⟩ := h
  have away : S.map σ.toEmbedding ⊆ Finset.univ \ T := by
    intro j hj
    obtain ⟨i,si,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun tj => ban i si _ tj (e i (sub si))⟩
  have p := Finset.card_le_card away
  rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at p
  have tcap : T.card ≤ m := by simpa using Finset.card_le_univ T
  omega

theorem reverseEdge {R : Fin m → Fin m → Prop} {P Q : Part m k} (h : lifted R P Q) :
    lifted (fun i j => R j i) Q P := by
  obtain ⟨σ,eq,ok⟩ := h
  refine ⟨σ.symm,?_,?_⟩
  · rw [←eq]; ext i; simp
  · intro j hj
    rw [←eq] at hj
    obtain ⟨i,pi,rfl⟩ := Finset.mem_map.mp hj
    simpa using ok i pi

theorem exactHalf (R : Fin m → Fin m → Prop) {k : ℕ} (km : k ≤ m) (half : m ≤ 2*k) :
    LiftSpan.passes (lifted (k:=k) R) ↔ Perfect R := by
  classical
  refine ⟨?_,fun h => liftPass h k⟩
  intro yes
  by_contra bad
  obtain ⟨S,T,sz,ban⟩ := rectangle bad
  have full : k ≤ (Finset.univ : Finset (Fin m)).card := by simpa using km
  by_cases sc : S.card ≤ k
  · obtain ⟨P,sp,_,pc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) sc full
    exact LiftSpan.noLeft (⟨P,pc⟩ : Part m k) (blockLeft (by omega) ban _ sp) yes
  · have tc : T.card ≤ k := by omega
    obtain ⟨Q,tq,_,qc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) tc full
    apply LiftSpan.noRight (⟨Q,qc⟩ : Part m k) _ yes
    intro P ep
    exact blockLeft (R:=fun i j => R j i) (S:=T) (T:=S) (by omega)
      (fun i hi j hj => ban j hj i hi) (⟨Q,qc⟩ : Part m k) tq P (reverseEdge ep)

end LiftHall
