import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.CrossCollision
open Finset
abbrev V := Fin 20
def masks : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def N (r : V) : Finset V := univ.filter fun c => (masks[r.val]!).testBit c.val
theorem minDegree : ∀ r, 4 ≤ (N r).card := by decide +kernel
theorem rootDegree : (N 0).card = 4 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem linear : ∀ r s : V, r ≠ s → ((N r) ∩ (N s)).card ≤ 1 := by decide +kernel

theorem privateColumn (T : Finset V) (r : V) (hr : r∈T) (small : T.card ≤ (N r).card) :
    ∃ v∈N r, ∀ q∈T, v∈N q → q=r := by
  classical
  by_contra! no
  have sub : N r ⊆ (T.erase r).biUnion (fun q => N r ∩ N q) := by
    intro v hv
    obtain ⟨q,hq,inc,ne⟩ := no v hv
    exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨ne,hq⟩,mem_inter.mpr ⟨hv,inc⟩⟩
  have price : (N r).card ≤ (T.erase r).card := calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ q ∈ T.erase r, (N r ∩ N q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ T.erase r, 1 := by
      exact sum_le_sum fun q hq => linear r q (Ne.symm (mem_erase.mp hq).1)
    _ = _ := by simp
  have dec := card_erase_add_one hr
  omega

def word (m : V → V) (r c : V) : Finset V := univ.filter fun t => m t ∈ N r ∧ c ∈ N t
theorem matched (m : V → V) (hi : Function.Injective m) (inc : ∀ r, m r ∈ N r) (r : V) :
    word m r (m r) = {r} := by
  ext q
  simp only [word, mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro ⟨mq,mr⟩
    by_contra ne
    have small := card_le_one.mp (linear q r ne)
    exact ne (hi (small (m q) (mem_inter.mpr ⟨inc q,mq⟩) (m r) (mem_inter.mpr ⟨mr,inc r⟩)))
  · rintro rfl
    exact ⟨inc _,inc _⟩

theorem falseSingleton (m : V → V) (hi : Function.Injective m) (inc : ∀ r, m r ∈ N r) :
    ∃ r v : V, v ∉ N 0 ∧ word m 0 v = word m r (m r) := by
  classical
  let T : Finset V := univ.filter fun z => m z ∈ N 0
  have ht (z : V) : z∈T ↔ m z∈N 0 := by simp [T]
  have sur := Finite.injective_iff_surjective.mp hi
  have im : T.image m = N 0 := by
    ext c
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (ht z).mp hz
    · intro h
      obtain ⟨z,rfl⟩ := sur c
      exact mem_image.mpr ⟨z,(ht z).mpr h,rfl⟩
  have size : T.card = 4 := by
    rw [←card_image_of_injective T hi,im,rootDegree]
  have existsOther : ∃ r∈T, r ≠ 0 := by
    by_contra! allZero
    have sub : T ⊆ {0} := fun z hz => mem_singleton.mpr (allZero z hz)
    have le := card_le_card sub
    simp only [card_singleton] at le
    omega
  obtain ⟨r,hr,ne⟩ := existsOther
  obtain ⟨v,hv,only⟩ := privateColumn T r hr (by rw [size]; exact minDegree r)
  refine ⟨r,v,fun bad => ne (only 0 ((ht 0).mpr (inc 0)) bad).symm,?_⟩
  rw [matched m hi inc]
  ext q
  simp only [word,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun h => only q ((ht q).mpr h.1) h.2,fun eq => eq ▸ ⟨(ht r).mp hr,hv⟩⟩

theorem impossible (m : V → V) (hi : Function.Injective m) (inc : ∀ r, m r ∈ N r)
    (D : Finset V → Prop) : ¬(∀ r c, D (word m r c) ↔ c∈N r) := by
  intro h
  obtain ⟨r,v,off,eq⟩ := falseSingleton m hi inc
  exact off ((h 0 v).mp (eq.symm ▸ (h r (m r)).mpr (inc r)))
end PEqualNP.Outside.L_meta_9838.CrossCollision
