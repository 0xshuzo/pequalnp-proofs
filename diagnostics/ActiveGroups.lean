import PEqualNP.Defs

namespace ActiveUnion
abbrev Lit (n : ℕ) := Fin n × Bool

theorem support {n A B l g : ℕ} (cl : Fin A → Fin B → Finset (Lit n))
    (f : Finset (Fin n) → Prop)
    (mono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (formula : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p ∈ cl a b, (p.1 ∈ S ↔ p.2=true)))
    (a : Fin A) (pos : Fin B → Prop) (H x y U : Finset (Fin n))
    (hy : y.card=l+g) (fy : ¬f y)
    (extra : (y \ x).card = g+1) (uy : U ⊆ y) (color : Disjoint H U)
    (good : ∀ b, pos b → ∃ i ∈ y, i ∈ H ∧ (i,true) ∈ cl a b)
    (negative : ∀ b, ¬pos b → (∃ i ∉ y, (i,false) ∈ cl a b) ∨
      ∃ i ∈ U, i ∉ x ∧ (i,false) ∈ cl a b) : y \ x ⊆ U := by
  classical
  by_contra sub
  have strict : ((y \ x) ∩ U).card < (y \ x).card := by
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset Finset.inter_subset_left).mpr
    obtain ⟨j,jd,ju⟩ : ∃ j ∈ y \ x, j ∉ U := by
      by_contra! allj
      exact sub allj
    exact ⟨j,jd,fun q => ju (Finset.mem_inter.mp q).2⟩
  let cut := (y \ x) ∩ U
  let z := y \ cut
  have cuty : cut ⊆ y := fun i hi => uy (Finset.mem_inter.mp hi).2
  have zc : z.card = y.card - cut.card := Finset.card_sdiff_of_subset cuty
  have small : cut.card < g+1 := strict.trans_eq extra
  have lo : l ≤ z.card := by omega
  have zy : z ⊆ y := Finset.sdiff_subset
  have up : z.card ≤ l+g := (Finset.card_le_card zy).trans hy.le
  apply fy
  apply mono z y zy lo hy.le
  apply (formula z lo up).mpr
  refine ⟨a,?_⟩
  intro b
  by_cases bp : pos b
  · obtain ⟨i,iy,ih,lit⟩ := good b bp
    have nu : i ∉ U := fun hu => Finset.disjoint_left.mp color ih hu
    have iz : i ∈ z := Finset.mem_sdiff.mpr ⟨iy,fun h => nu (Finset.mem_inter.mp h).2⟩
    exact ⟨(i,true),lit,by simpa using iz⟩
  · rcases negative b bp with ⟨i,iy,lit⟩|⟨i,iu,ix,lit⟩
    · exact ⟨(i,false),lit,by
        have nz : i ∉ z := fun hz => iy (zy hz)
        simpa using nz⟩
    · have ic : i ∈ cut := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨uy iu,ix⟩,iu⟩
      exact ⟨(i,false),lit,by
        have nz : i ∉ z := fun hz => (Finset.mem_sdiff.mp hz).2 ic
        simpa using nz⟩

theorem outside {n : ℕ} (x y U : Finset (Fin n)) {i : Fin n}
    (uy : U ⊆ y) (sub : y \ x ⊆ U) (missing : x \ y = {i}) :
    x \ U = insert i (y \ U) := by
  classical
  have hi : i ∈ x \ y := by rw [missing]; exact Finset.mem_singleton_self _
  obtain ⟨ix,iy⟩ := Finset.mem_sdiff.mp hi
  ext j
  constructor
  · intro hj
    obtain ⟨jx,ju⟩ := Finset.mem_sdiff.mp hj
    by_cases jy : j ∈ y
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨jy,ju⟩)
    · have jj := Finset.mem_sdiff.mpr ⟨jx,jy⟩
      rw [missing,Finset.mem_singleton] at jj
      exact Finset.mem_insert.mpr (Or.inl jj)
  · intro hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact Finset.mem_sdiff.mpr ⟨ix,fun hu => iy (uy hu)⟩
    · obtain ⟨jy,ju⟩ := Finset.mem_sdiff.mp h
      have jx : j ∈ x := by
        by_contra nx
        exact ju (sub (Finset.mem_sdiff.mpr ⟨jy,nx⟩))
      exact Finset.mem_sdiff.mpr ⟨jx,ju⟩

end ActiveUnion
namespace ActiveUnion

noncomputable def negatives (C : Finset (Lit n)) (H : Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun i : Fin n => (i,false) ∈ C ∧ i ∉ H)

noncomputable def rows (C : Fin B → Finset (Lit n)) (sgn : Fin B → Bool)
    (H y : Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun b : Fin B => sgn b = false ∧ negatives (C b) H ⊆ y)

noncomputable def unionOf (C : Fin B → Finset (Lit n)) (H : Finset (Fin n))
    (bits : Finset (Fin B)) := by
  classical
  exact bits.biUnion (fun b => negatives (C b) H)

theorem actual {n A B l g : ℕ} (cl : Fin A → Fin B → Finset (Lit n))
    (f : Finset (Fin n) → Prop)
    (mono : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (formula : ∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p ∈ cl a b, (p.1 ∈ S ↔ p.2=true)))
    (a : Fin A) (p : Fin B → Lit n) (H x y : Finset (Fin n))
    (hy : y.card=l+g) (fy : ¬f y) (extra : (y \ x).card = g+1)
    (pc : ∀ b, p b ∈ cl a b) (px : ∀ b, (p b).1 ∈ x ↔ (p b).2 = true)
    (agree : ∀ b, (p b).1 ∈ H ↔ (p b).1 ∈ x) :
    (∃ b, (p b).2 = true ∧ ¬∃ i ∈ y, i ∈ H ∧ (i,true) ∈ cl a b) ∨
    let R := rows (cl a) (fun b => (p b).2) H y
    let U := unionOf (cl a) H R
    U ⊆ y ∧ y \ x ⊆ U := by
  classical
  by_cases nope : ∃ b, (p b).2 = true ∧ ¬∃ i ∈ y, i ∈ H ∧ (i,true) ∈ cl a b
  · exact Or.inl nope
  right
  let N := fun b => negatives (cl a b) H
  let R := rows (cl a) (fun b => (p b).2) H y
  let U := unionOf (cl a) H R
  have inf (b : Fin B) : b ∈ R ↔ (p b).2 = false ∧ N b ⊆ y := by simp [R,rows,N]
  have inside : U ⊆ y := by
    intro i hu
    obtain ⟨b,br,bn⟩ := Finset.mem_biUnion.mp hu
    exact ((inf b).mp br).2 bn
  have dis : Disjoint H U := by
    apply Finset.disjoint_left.mpr
    intro i ih iu
    obtain ⟨b,_,ib⟩ := Finset.mem_biUnion.mp iu
    exact (Finset.mem_filter.mp ib).2.2 ih
  refine ⟨inside,support cl f mono formula a (fun b => (p b).2 = true)
    H x y U hy fy extra inside dis ?_ ?_⟩
  · intro b bp
    by_contra h
    exact nope ⟨b,bp,h⟩
  · intro b bp
    have sign : (p b).2 = false := by cases e : (p b).2 <;> simp_all
    have lit : ((p b).1,false) ∈ cl a b := by simpa [←sign] using pc b
    by_cases sub : N b ⊆ y
    · right
      have nx : (p b).1 ∉ x := fun t => bp ((px b).mp t)
      have nn : (p b).1 ∈ N b := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,lit,fun t => nx ((agree b).mp t)⟩
      exact ⟨(p b).1,Finset.mem_biUnion.mpr ⟨b,(inf b).mpr ⟨sign,sub⟩,nn⟩,nx,lit⟩
    · left
      obtain ⟨i,ine,iy⟩ : ∃ i ∈ N b, i ∉ y := by
        by_contra! incl
        exact sub incl
      exact ⟨i,iy,(Finset.mem_filter.mp ine).2.1⟩

end ActiveUnion
