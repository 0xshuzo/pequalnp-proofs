import PEqualNP.Defs
namespace LocalPort
variable {V : Type}
def graph (F : V → V → Prop) (x : Set V) : Prop := ∃ a∈x, ∃ b∈x, F a b
def known (s : Set (Set V)) (x : Set V) : Prop := ∃ a∈s, a⊆x

theorem exactGuard (F : V → V → Prop) (A B : Set (Set V)) :
    (∀ x, known A x → known B x → graph F x) ↔
      (∀ a∈A, ∀ b∈B, graph F (a∪b)) := by
  constructor
  · intro h a ha b hb
    exact h (a∪b) ⟨a,ha,Set.subset_union_left⟩ ⟨b,hb,Set.subset_union_right⟩
  · rintro h x ⟨a,ha,ax⟩ ⟨b,hb,bx⟩
    obtain ⟨p,hp,l,hl,e⟩ := h a ha b hb
    exact ⟨p,hp.elim (fun h => ax h) (fun h => bx h),l,hl.elim (fun h => ax h) (fun h => bx h),e⟩

theorem physical (F : V → V → Prop) (a b : Set V → Prop)
    (ma : Monotone a) (mb : Monotone b) (safe : ∀ x,a x → b x → graph F x) :
    ∀ u v, a u → b v → graph F (u∪v) := by
  intro u v hu hv
  exact safe _ (ma Set.subset_union_left hu) (mb Set.subset_union_right hv)

theorem oppositePins (F : V → V → Prop) (sym : ∀ x y, F x y → F y x)
    (loopless : ∀ x, ¬F x x) {s t : V} (union : graph F (({s} : Set V)∪{t})) :
    F s t := by
  obtain ⟨p,hp,l,hl,e⟩ := union
  simp only [Set.mem_union,Set.mem_singleton_iff] at hp hl
  rcases hp with rfl|rfl <;> rcases hl with rfl|rfl
  · exact (loopless _ e).elim
  · exact e
  · exact sym _ _ e
  · exact (loopless _ e).elim
end LocalPort
namespace PortBoard
abbrev V := Fin 25
def mask : V → Nat := ![21037056,8527872,17063936,573440,1155072,2310144,4620288,9240576,18481152,3407872,6823936,13647872,27295744,1046,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]
def adjacent (p q : V) := (mask p).testBit q.val = true
instance (p q : V) : Decidable (adjacent p q) := by unfold adjacent; infer_instance
def nbr (p : V) := Finset.univ.filter (adjacent p)
theorem memNbr (p q : V) : q ∈ nbr p ↔ adjacent p q := by simp [nbr]
theorem degree : ∀ p, (nbr p).card ≤ 4 := by decide +kernel
set_option maxRecDepth 12000
theorem pair0 : ∀ q : V, (0:V)=q ∨ (nbr 0 ∩ nbr q).card≤1 := by decide +kernel
theorem pair1 : ∀ q : V, (1:V)=q ∨ (nbr 1 ∩ nbr q).card≤1 := by decide +kernel
theorem pair2 : ∀ q : V, (2:V)=q ∨ (nbr 2 ∩ nbr q).card≤1 := by decide +kernel
theorem pair3 : ∀ q : V, (3:V)=q ∨ (nbr 3 ∩ nbr q).card≤1 := by decide +kernel
theorem pair4 : ∀ q : V, (4:V)=q ∨ (nbr 4 ∩ nbr q).card≤1 := by decide +kernel
theorem pair5 : ∀ q : V, (5:V)=q ∨ (nbr 5 ∩ nbr q).card≤1 := by decide +kernel
theorem pair6 : ∀ q : V, (6:V)=q ∨ (nbr 6 ∩ nbr q).card≤1 := by decide +kernel
theorem pair7 : ∀ q : V, (7:V)=q ∨ (nbr 7 ∩ nbr q).card≤1 := by decide +kernel
theorem pair8 : ∀ q : V, (8:V)=q ∨ (nbr 8 ∩ nbr q).card≤1 := by decide +kernel
theorem pair9 : ∀ q : V, (9:V)=q ∨ (nbr 9 ∩ nbr q).card≤1 := by decide +kernel
theorem pair10 : ∀ q : V, (10:V)=q ∨ (nbr 10 ∩ nbr q).card≤1 := by decide +kernel
theorem pair11 : ∀ q : V, (11:V)=q ∨ (nbr 11 ∩ nbr q).card≤1 := by decide +kernel
theorem pair12 : ∀ q : V, (12:V)=q ∨ (nbr 12 ∩ nbr q).card≤1 := by decide +kernel
theorem pair13 : ∀ q : V, (13:V)=q ∨ (nbr 13 ∩ nbr q).card≤1 := by decide +kernel
theorem pair14 : ∀ q : V, (14:V)=q ∨ (nbr 14 ∩ nbr q).card≤1 := by decide +kernel
theorem pair15 : ∀ q : V, (15:V)=q ∨ (nbr 15 ∩ nbr q).card≤1 := by decide +kernel
theorem pair16 : ∀ q : V, (16:V)=q ∨ (nbr 16 ∩ nbr q).card≤1 := by decide +kernel
theorem pair17 : ∀ q : V, (17:V)=q ∨ (nbr 17 ∩ nbr q).card≤1 := by decide +kernel
theorem pair18 : ∀ q : V, (18:V)=q ∨ (nbr 18 ∩ nbr q).card≤1 := by decide +kernel
theorem pair19 : ∀ q : V, (19:V)=q ∨ (nbr 19 ∩ nbr q).card≤1 := by decide +kernel
theorem pair20 : ∀ q : V, (20:V)=q ∨ (nbr 20 ∩ nbr q).card≤1 := by decide +kernel
theorem pair21 : ∀ q : V, (21:V)=q ∨ (nbr 21 ∩ nbr q).card≤1 := by decide +kernel
theorem pair22 : ∀ q : V, (22:V)=q ∨ (nbr 22 ∩ nbr q).card≤1 := by decide +kernel
theorem pair23 : ∀ q : V, (23:V)=q ∨ (nbr 23 ∩ nbr q).card≤1 := by decide +kernel
theorem pair24 : ∀ q : V, (24:V)=q ∨ (nbr 24 ∩ nbr q).card≤1 := by decide +kernel
theorem common0 (p q : V) : p=q ∨ (nbr p ∩ nbr q).card≤1 := by
  fin_cases p <;> first
    | exact pair0 q
    | exact pair1 q
    | exact pair2 q
    | exact pair3 q
    | exact pair4 q
    | exact pair5 q
    | exact pair6 q
    | exact pair7 q
    | exact pair8 q
    | exact pair9 q
    | exact pair10 q
    | exact pair11 q
    | exact pair12 q
    | exact pair13 q
    | exact pair14 q
    | exact pair15 q
    | exact pair16 q
    | exact pair17 q
    | exact pair18 q
    | exact pair19 q
    | exact pair20 q
    | exact pair21 q
    | exact pair22 q
    | exact pair23 q
    | exact pair24 q
theorem symmetry : ∀ p q, adjacent p q → adjacent q p := by decide +kernel
theorem irreflexive : ∀ p, ¬adjacent p p := by decide +kernel

theorem trueStarPrice {s t : Finset V} (nonS : s.Nonempty) (nonT : t.Nonempty)
    (cross : ∀ p∈s,∀ q∈t,adjacent p q) : s.card+t.card≤5 := by
  obtain ⟨p,hp⟩ := nonS
  obtain ⟨q,hq⟩ := nonT
  have ds : s ⊆ nbr q := fun i hi => (memNbr _ _).2 (symmetry _ _ (cross _ hi _ hq))
  have dt : t ⊆ nbr p := fun j hj => (memNbr _ _).2 (cross _ hp _ hj)
  have c1 := (Finset.card_le_card ds).trans (degree _)
  have c2 := (Finset.card_le_card dt).trans (degree _)
  by_cases small : s.card≤1
  · omega
  have large : 1 < s.card := by omega
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp large
  have sub : t ⊆ nbr i ∩ nbr j := fun k hk => Finset.mem_inter.mpr
    ⟨(memNbr _ _).2 (cross _ hi _ hk),(memNbr _ _).2 (cross _ hj _ hk)⟩
  have cap := (Finset.card_le_card sub).trans ((common0 _ _).resolve_left ne)
  omega

theorem bothSides (a b : Set V → Prop) (ma : Monotone a) (mb : Monotone b)
    (safe : ∀ x, a x → b x → LocalPort.graph adjacent x)
    (s t : Finset V) (hs : s.Nonempty) (ht : t.Nonempty)
    (sp : ∀ i∈s,a {i}) (tp : ∀ j∈t,b {j}) : s.card+t.card≤5 := by
  apply trueStarPrice hs ht
  intro i hi j hj
  exact LocalPort.oppositePins adjacent symmetry irreflexive
    (LocalPort.physical adjacent a b ma mb safe _ _ (sp i hi) (tp j hj))
end PortBoard
