import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605

theorem component_bits {V : Type} (edge : V → V → Prop)
    (symm : ∀ {u v}, edge u v → edge v u) (need : Bool → V → Prop) :
    (∃ flip : V → Bool, (∀ {u v}, edge u v → flip u = flip v) ∧
      ∀ b v, need b v → flip v = b) ↔
    ¬∃ u v, need true u ∧ need false v ∧ Relation.ReflTransGen edge u v := by
  classical
  constructor
  · rintro ⟨flip,same,agree⟩ ⟨u,v,hu,hv,path⟩
    have eq : flip u = flip v := by
      clear hv
      induction path with
      | refl => rfl
      | tail p e ih => exact ih.trans (same e)
    rw [agree true u hu,agree false v hv] at eq
    contradiction
  · intro no
    let zone (v : V) := ∃ u, need true u ∧ Relation.ReflTransGen edge u v
    let flip (v : V) := decide (zone v)
    have along : ∀ {u v}, edge u v → zone u → zone v := by
      rintro u v e ⟨s,hs,p⟩
      exact ⟨s,hs,p.tail e⟩
    refine ⟨flip,?_,?_⟩
    · intro u v e
      have eq : zone u ↔ zone v := ⟨along e, along (symm e)⟩
      simp [flip,eq]
    · intro b v h
      cases b with
      | true =>
        have hz : zone v := ⟨v,h,.refl⟩
        simp [flip,hz]
      | false =>
        have hz : ¬zone v := by
          rintro ⟨u,hu,p⟩
          exact no ⟨u,v,hu,h,p⟩
        simp [flip,hz]

def boundaryNeed {V : Type} (edge : V → V → Prop) (fixed active : V → Prop)
    (c base : V → Bool) (b : Bool) (v : V) :=
  active v ∧ ∃ u, fixed u ∧ edge u v ∧ xor (!c u) (base v) = b

theorem disjoint_compression {V : Type} (edge : V → V → Prop)
    (symm : ∀ {u v}, edge u v → edge v u) (fixed active : V → Prop)
    (apart : ∀ v, fixed v → ¬active v) (c base : V → Bool)
    (internal : ∀ u v, fixed u → fixed v → edge u v → c u ≠ c v)
    (bip : ∀ u v, active u → active v → edge u v → base u ≠ base v) :
    (∃ side : V → Bool, (∀ v, fixed v → side v = c v) ∧
      ∀ u v, (fixed u ∨ active u) → (fixed v ∨ active v) → edge u v → side u ≠ side v) ↔
    ¬∃ u v, boundaryNeed edge fixed active c base true u ∧
      boundaryNeed edge fixed active c base false v ∧
      Relation.ReflTransGen (fun i j => active i ∧ active j ∧ edge i j) u v := by
  classical
  let E := fun i j => active i ∧ active j ∧ edge i j
  have es : ∀ {u v}, E u v → E v u := fun h => ⟨h.2.1,h.1,symm h.2.2⟩
  rw [← component_bits E es (boundaryNeed edge fixed active c base)]
  constructor
  · rintro ⟨side,ag,proper⟩
    refine ⟨fun v => xor (side v) (base v),?_,?_⟩
    · rintro u v ⟨hu,hv,e⟩
      have h₁ := proper u v (.inr hu) (.inr hv) e
      have h₂ := bip u v hu hv e
      cases hsu : side u <;> cases hsv : side v <;> cases hbu : base u <;> cases hbv : base v <;> simp_all
    · rintro b v ⟨hv,u,hu,e,rfl⟩
      have h := proper u v (.inl hu) (.inr hv) e
      rw [ag u hu] at h
      cases hcu : c u <;> cases hsv : side v <;> simp_all
  · rintro ⟨flip,along,ag⟩
    let side (v : V) := if fixed v then c v else xor (flip v) (base v)
    have cross : ∀ u v, fixed u → active v → edge u v → side u ≠ side v := by
      intro u v hu hv e
      have hn : ¬fixed v := fun k => apart v k hv
      have h := ag (xor (!c u) (base v)) v ⟨hv,u,hu,e,rfl⟩
      simp only [side,if_pos hu,if_neg hn,h]
      cases c u <;> cases base v <;> decide
    refine ⟨side,fun v hv => by simp [side,hv],?_⟩
    intro u v hu hv e
    rcases hu with fu | au <;> rcases hv with fv | av
    · simpa [side,fu,fv] using internal u v fu fv e
    · exact cross u v fu av e
    · exact Ne.symm (cross v u fv au (symm e))
    · have nu : ¬fixed u := fun h => apart u h au
      have nv : ¬fixed v := fun h => apart v h av
      have ef := @along u v ⟨au,av,e⟩
      have h := bip u v au av e
      simp only [side,if_neg nu,if_neg nv,ef]
      cases hfv : flip v <;> cases hbu : base u <;> cases hbv : base v <;> simp_all


def oct {V : Type} (edge : V → V → Prop) (budget : Nat) :=
  ∃ (X : Finset V) (side : V → Bool), X.card ≤ budget ∧
    ∀ u v, u ∉ X → v ∉ X → edge u v → side u ≠ side v

theorem oct_compress {V : Type} [DecidableEq V] (edge : V → V → Prop)
    (symm : ∀ {u v}, edge u v → edge v u) (budget : Nat)
    (old : Finset V) (base : V → Bool)
    (hb : ∀ u v, u ∉ old → v ∉ old → edge u v → base u ≠ base v) :
    oct edge budget ↔
      ∃ (D H : Finset V) (c : V → Bool), D ⊆ old ∧ Disjoint old H ∧ D.card+H.card ≤ budget ∧
        let fixed := fun v => v ∈ old ∧ v ∉ D
        let active := fun v => v ∉ old ∧ v ∉ H
        (∀ u v, fixed u → fixed v → edge u v → c u ≠ c v) ∧
        ¬∃ u v, boundaryNeed edge fixed active c base true u ∧
          boundaryNeed edge fixed active c base false v ∧
          Relation.ReflTransGen (fun i j => active i ∧ active j ∧ edge i j) u v := by
  classical
  constructor
  · rintro ⟨X,c,small,proper⟩
    let D := X ∩ old
    let H := X \ old
    have dsub : D ⊆ old := Finset.inter_subset_right
    have sep : Disjoint old H := Finset.disjoint_left.mpr fun i hi h => (Finset.mem_sdiff.mp h).2 hi
    have dh : Disjoint D H := sep.mono_left dsub
    have uni : D ∪ H = X := by ext i; simp [D,H]; tauto
    have card : D.card+H.card ≤ budget := by rw [← Finset.card_union_of_disjoint dh,uni]; exact small
    refine ⟨D,H,c,dsub,sep,card,?_⟩
    let fixed := fun v => v ∈ old ∧ v ∉ D
    let active := fun v => v ∉ old ∧ v ∉ H
    have out : ∀ v, fixed v ∨ active v → v ∉ X := by
      intro v h hv
      rcases h with ⟨ho,hd⟩ | ⟨ho,hh⟩
      · exact hd (Finset.mem_inter.mpr ⟨hv,ho⟩)
      · exact hh (Finset.mem_sdiff.mpr ⟨hv,ho⟩)
    have internal : ∀ u v, fixed u → fixed v → edge u v → c u ≠ c v :=
      fun u v hu hv e => proper u v (out u (.inl hu)) (out v (.inl hv)) e
    refine ⟨internal,?_⟩
    apply (disjoint_compression edge symm fixed active (fun _ hf ha => ha.1 hf.1) c base internal
      (fun u v hu hv e => hb u v hu.1 hv.1 e)).mp
    exact ⟨c,fun _ _ => rfl,fun u v hu hv e => proper u v (out u hu) (out v hv) e⟩
  · rintro ⟨D,H,c,dsub,sep,small,internal,cut⟩
    let fixed := fun v => v ∈ old ∧ v ∉ D
    let active := fun v => v ∉ old ∧ v ∉ H
    have dh : Disjoint D H := sep.mono_left dsub
    obtain ⟨col,_,proper⟩ := (disjoint_compression edge symm fixed active (fun _ hf ha => ha.1 hf.1) c base internal
      (fun u v hu hv e => hb u v hu.1 hv.1 e)).mpr cut
    refine ⟨D ∪ H,col,by simpa [Finset.card_union_of_disjoint dh] using small,?_⟩
    have retained : ∀ v, v ∉ D ∪ H → fixed v ∨ active v := by
      intro v hv
      by_cases ho : v ∈ old
      · exact .inl ⟨ho,fun hd => hv (Finset.mem_union_left _ hd)⟩
      · exact .inr ⟨ho,fun hh => hv (Finset.mem_union_right _ hh)⟩
    exact fun u v hu hv => proper u v (retained u hu) (retained v hv)

theorem ternary_branches (V : Type) [Fintype V] : Fintype.card (V → Option Bool) = 3^Fintype.card V := by
  simp

end PEqualNP.Outside.L_meta_33605
