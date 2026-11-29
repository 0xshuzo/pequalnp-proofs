import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9792.StarEnvelope
variable {V : Type} [DecidableEq V]

def near (E : Finset (V × V)) (T : Finset V) : Finset V :=
  ((E.filter fun e => e.1 ∈ T).image Prod.snd) ∪
  ((E.filter fun e => e.2 ∈ T).image Prod.fst)

theorem near_iff {E : Finset (V × V)} {T : Finset V} {y : V} :
    y ∈ near E T ↔ ∃ e ∈ E, (e.1 ∈ T ∧ e.2 = y) ∨ (e.2 ∈ T ∧ e.1 = y) := by
  simp only [near, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  aesop

def inside (E : Finset (V × V)) (T : Finset V) : Finset (V × V) :=
  let M := near E T
  E.filter fun e => e.1 ∉ T ∧ e.2 ∉ T ∧ e.1 ∉ M ∧ e.2 ∉ M

def bank (E : Finset (V × V)) (T : Finset V) : Nat :=
  let R := inside E T
  R.card + (near E T).card + min (R.image Prod.fst).card (R.image Prod.snd).card - 1

def Independent (E : Finset (V × V)) (B : Finset V) : Prop :=
  ∀ e ∈ E, e.1 ∈ B → e.2 ∉ B

theorem near_mono {E : Finset (V × V)} {A B : Finset V} (h : A ⊆ B) :
    near E A ⊆ near E B := by
  intro y hy
  obtain ⟨e,he,ab⟩ := near_iff.mp hy
  refine near_iff.mpr ⟨e,he,?_⟩
  rcases ab with ⟨u,v⟩ | ⟨u,v⟩
  · exact Or.inl ⟨h u,v⟩
  · exact Or.inr ⟨h u,v⟩

theorem bank_antitone {E : Finset (V × V)} {A B : Finset V}
    (h : A ⊆ B) (indep : Independent E B) : bank E B ≤ bank E A := by
  have nsub : near E A ⊆ near E B := near_mono h
  have far {y : V} (hy : y ∈ B) : y ∉ near E B := by
    intro hn
    obtain ⟨e,he,(⟨u,rfl⟩|⟨v,rfl⟩)⟩ := near_iff.mp hn
    · exact indep e he u hy
    · exact indep e he hy v
  have esub : inside E B ⊆ inside E A := by
    intro e he
    obtain ⟨em,bu,bv,nu,nv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨em,fun p=>bu (h p),fun p=>bv (h p),
      fun p=>nu (nsub p),fun p=>nv (nsub p)⟩
  let tip : V × V → V := fun e => if e.1 ∈ B then e.2 else e.1
  have hit : near E B \ near E A ⊆ (inside E A \ inside E B).image tip := by
    intro y hy
    obtain ⟨inB,outA⟩ := Finset.mem_sdiff.mp hy
    have yout : y ∉ B := fun hyB=>far hyB inB
    obtain ⟨e,he,side⟩ := near_iff.mp inB
    rcases side with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · have ua : e.1 ∉ A := fun ua=>outA (near_iff.mpr ⟨e,he,Or.inl ⟨ua,rfl⟩⟩)
      have eb : e ∉ inside E B := fun hb=>(Finset.mem_filter.mp hb).2.1 u
      exact Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨he,ua,fun p=>yout (h p),fun p=>far u (nsub p),outA⟩,eb⟩,by simp [tip,u]⟩
    · have va : e.2 ∉ A := fun va=>outA (near_iff.mpr ⟨e,he,Or.inr ⟨va,rfl⟩⟩)
      have eb : e ∉ inside E B := fun hb=>(Finset.mem_filter.mp hb).2.2.1 v
      exact Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨he,fun p=>yout (h p),va,outA,fun p=>far v (nsub p)⟩,eb⟩,by simp [tip,yout]⟩
  have moved : (near E B \ near E A).card ≤ (inside E A \ inside E B).card :=
    (Finset.card_le_card hit).trans Finset.card_image_le
  rw [Finset.card_sdiff_of_subset nsub,Finset.card_sdiff_of_subset esub] at moved
  have en := Finset.card_le_card esub
  have nn := Finset.card_le_card nsub
  have lp : ((inside E B).image Prod.fst).card ≤ ((inside E A).image Prod.fst).card :=
    Finset.card_le_card (Finset.image_subset_image esub)
  have rp : ((inside E B).image Prod.snd).card ≤ ((inside E A).image Prod.snd).card :=
    Finset.card_le_card (Finset.image_subset_image esub)
  have mp := min_le_min lp rp
  unfold bank
  omega

end PEqualNP.Outside.L_meta_9792.StarEnvelope
