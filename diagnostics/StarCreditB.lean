import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.StarCredit
variable {X I : Type} [DecidableEq X] [DecidableEq I]

def covered (bank : Finset (Finset X)) (demand : Finset X) :=
  ∀x∈demand, ∃t∈bank,x∈t

theorem fill (tabs bank : Finset (Finset X)) (R A : Finset X) (paid : bank⊆tabs)
    (single : ∀e∈R, {e}∈tabs) (serves : covered bank A) :
    ∃ full : Finset (Finset X), full⊆tabs ∧ covered full R ∧
      full.card≤bank.card+(R\A).card := by
  classical
  let extras : Finset (Finset X) := (R\A).image (fun e=>{e})
  refine ⟨bank∪extras,?_,?_,?_⟩
  · intro t h
    rcases Finset.mem_union.mp h with old|new
    · exact paid old
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp new
      exact single _ (Finset.mem_sdiff.mp he).1
  · intro e er
    by_cases inside : e∈A
    · obtain ⟨t,ht,et⟩ := serves _ inside
      exact ⟨t,Finset.mem_union_left _ ht,et⟩
    · exact ⟨{e},Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr ⟨er,inside⟩,rfl⟩),
        Finset.mem_singleton_self _⟩
  · have add := Finset.card_union_le bank extras
    have less : extras.card≤(R\A).card := Finset.card_image_le
    omega

theorem localCredit {tabs bank : Finset (Finset X)} {R A : Finset X} (sub:A⊆R)
    (paid : bank⊆tabs) (single : ∀e∈R,{e}∈tabs) (serves : covered bank A) (price : Nat)
    (lower : ∀full⊆tabs, covered full R → price≤full.card) : A.card ≤ bank.card+(R.card-price) := by
  obtain ⟨all,ok,cov,lim⟩ := fill tabs bank R A paid single serves
  have cost := lower all ok cov
  have diff := Finset.card_sdiff_of_subset sub
  have included : A.card ≤ R.card := Finset.card_le_card sub
  omega

theorem aggregate (centers : Finset I) (R M : Finset X) (assign : I → Finset X)
    (fee credit : I → Nat) (coveredR : R⊆centers.biUnion assign) (matching : M⊆R)
    (one : ∀i∈centers,(M∩assign i).card≤1) (bounds : ∀i∈centers,(assign i).card≤fee i+credit i) :
    R.card+M.card≤(∑i∈centers, fee i)+(∑i∈centers,credit i)+centers.card := by
  classical
  have price := (Finset.card_le_card coveredR).trans (Finset.card_biUnion_le)
  have costs := Finset.sum_le_sum bounds
  rw [Finset.sum_add_distrib] at costs
  have mb : M⊆centers.biUnion (fun i=>M∩assign i) := by
    intro e me
    obtain ⟨i,ic,ea⟩ := Finset.mem_biUnion.mp (coveredR (matching me))
    exact Finset.mem_biUnion.mpr ⟨i,ic,Finset.mem_inter.mpr ⟨me,ea⟩⟩
  have mprice := (Finset.card_le_card mb).trans Finset.card_biUnion_le
  have mcap := Finset.sum_le_sum one
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at mcap
  omega
end PEqualNP.Outside.L_meta_9838.StarCredit
