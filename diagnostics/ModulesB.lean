import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171441_aux.Modules
variable {V : Type*} [Fintype V] [DecidableEq V]
def Mod (g : V → V → Bool) (a : Finset V) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, ∀ t ∉ a, g x t = g y t
def Strong (g : V → V → Bool) (a : Finset V) : Prop :=
  Mod g a ∧ ∀ b : Finset V, Mod g b →
    (∃ t, t ∈ a ∧ t ∈ b) → a ⊆ b ∨ b ⊆ a
def Child (g : V → V → Bool) (a b : Finset V) : Prop :=
  Strong g b ∧ b ⊂ a ∧ ∀ d : Finset V, Strong g d → b ⊆ d → d ⊂ a → d = b

theorem singletonStrong (g : V → V → Bool) (v : V) : Strong g {v} := by
  constructor
  · intro x hx y hy t ht
    have ex := Finset.mem_singleton.mp hx
    have ey := Finset.mem_singleton.mp hy
    rw [ex,ey]
  · intro b h x
    obtain ⟨t, ht, hb⟩ := x
    exact Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp ht ▸ hb))

theorem cover (g : V → V → Bool) {a : Finset V} (ha : 2 ≤ a.card) {v : V} (hv : v ∈ a) :
    ∃ b : Finset V, Child g a b ∧ v ∈ b := by
  classical
  let c := Finset.univ.filter (fun b : Finset V => Strong g b ∧ b ⊂ a ∧ v ∈ b)
  have hc : ({v} : Finset V) ∈ c := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,singletonStrong _ _,?_,by simp⟩
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv,fun e => by
      have hcard := congrArg Finset.card e
      simp at hcard
      omega⟩
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image c Finset.card ⟨_,hc⟩
  obtain ⟨hs,hp,ht⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨b,⟨hs,hp,?_⟩,ht⟩
  intro d ds bd da
  have hd : d ∈ c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds,da,bd ht⟩
  exact (Finset.eq_of_subset_of_card_le bd (hm d hd)).symm

theorem unique (g : V → V → Bool) {a b c : Finset V} (hb : Child g a b) (hc : Child g a c)
    {x : V} (xb : x ∈ b) (xc : x ∈ c) : b = c := by
  rcases hb.1.2 c hc.1.1 ⟨x,xb,xc⟩ with h | h
  · exact (hb.2.2 c hc.1 h hc.2.1).symm
  · exact hc.2.2 b hb.1 h hb.2.1

theorem quotientEdge (g : V → V → Bool) (sym : ∀ x y, g x y = g y x)
    {a b c : Finset V} (hb : Child g a b) (hc : Child g a c) (ne : b ≠ c)
    {x u y v : V} (hx : x ∈ b) (hu : u ∈ b) (hy : y ∈ c) (hv : v ∈ c) :
    g x y = g u v := by
  have yb : y ∉ b := fun h => ne (unique g hb hc h hy)
  have uc : u ∉ c := fun h => ne (unique g hb hc hu h)
  calc
    g x y = g u y := hb.1.1 x hx u hu y yb
    _ = g y u := sym _ _
    _ = g v u := hc.1.1 y hy v hv u uc
    _ = g u v := sym _ _

theorem strongTransport (g h : V → V → Bool) (π : V ≃ V) (map : ∀ x y, h (π x) (π y) = g x y)
    {a : Finset V} (ha : Strong g a) : Strong h (a.map π.toEmbedding) := by
  classical
  have modMap (b : Finset V) (hb : Mod g b) : Mod h (b.map π.toEmbedding) := by
    intro x hx y hy t ht
    have pre (v : V) (hv : v ∈ b.map π.toEmbedding) : π.symm v ∈ b := by
      obtain ⟨u,hu,huv⟩ := Finset.mem_map.mp hv
      simpa only [← huv,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hu
    have ht' : π.symm t ∉ b := fun h => ht (Finset.mem_map.mpr ⟨_,h,π.apply_symm_apply _⟩)
    simpa only [Equiv.toEmbedding_apply,← map,Equiv.apply_symm_apply] using hb _ (pre x hx) _ (pre y hy) _ ht'
  refine ⟨modMap a ha.1,?_⟩
  intro b hb ov
  let c := b.map π.symm.toEmbedding
  have ec (x : V) : x ∈ c ↔ π x ∈ b := by simp [c]
  have sc : Mod g c := by
    intro x hx y hy t ht
    rw [← map,← map]
    exact hb _ ((ec _).mp hx) _ ((ec _).mp hy) _ (fun z => ht ((ec _).mpr z))
  obtain ⟨v,va,vb⟩ := ov
  obtain ⟨u,ua,rfl⟩ := Finset.mem_map.mp va
  rcases ha.2 c sc ⟨_,ua,(ec _).mpr vb⟩ with ab | ba
  · left
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    exact (ec _).mp (ab hu)
  · right
    intro x hx
    have h : π.symm x ∈ c := (ec _).mpr (by simpa using hx)
    exact Finset.mem_map.mpr ⟨_,ba h,π.apply_symm_apply _⟩

end PEqualNP.Outside.L_meta_171441_aux.Modules
