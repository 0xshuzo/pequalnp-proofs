import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.LeafDiamond

abbrev W := Bool × Bool
abbrev I := Bool × W
def standard (i : I) : W := (i.2.1 || (i.1 && i.2.2), i.2.2)
def rep (w : W) : I := (false,w.1,w.2)
theorem representative (w : W) : standard (rep w) = w := by rcases w with ⟨a,b⟩; simp [standard,rep]
def residual (w : W) (a b outside : Bool) : Bool :=
  outside || (w.1 && w.2) || (w.1 && a) || (w.2 && b)
theorem probes (w : W) : (residual w true false false,residual w false true false) = w := by
  rcases w with ⟨a,b⟩; cases a <;> cases b <;> rfl
def tab (a b c d : W) (w : W) : W :=
  match w with
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

theorem diamondTable : ∀ a b c d : W,
    (∀ u v : W, tab a b c d u = tab a b c d v → u = v) →
    ((∀ u v : W, u ≤ v → tab a b c d u ≤ tab a b c d v) ∨
     (∀ u v : W, tab a b c d u ≤ tab a b c d v → u ≤ v)) →
    (∀ w : W, tab a b c d w = w) ∨ (∀ w : W, tab a b c d w = w.swap) := by
  decide +kernel

theorem diamond (f : W → W) (inj : Function.Injective f)
    (order : Monotone f ∨ (∀ u v, f u ≤ f v → u ≤ v)) :
    (∀ w, f w = w) ∨ (∀ w, f w = Prod.swap w) := by
  let t := tab (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))
  have eq (w : W) : t w = f w := by rcases w with ⟨a,b⟩; cases a <;> cases b <;> rfl
  have hi (u v : W) (h : t u = t v) : u = v := inj (by simpa only [eq] using h)
  have ho : (∀ u v, u ≤ v → t u ≤ t v) ∨ (∀ u v, t u ≤ t v → u ≤ v) := by
    rcases order with a|b
    · exact Or.inl (fun u v h => by simpa only [eq] using (show f u ≤ f v from a h))
    · exact Or.inr (fun u v h => b _ _ (by simpa only [eq] using h))
  have k : (∀ w, t w = w) ∨ (∀ w, t w = Prod.swap w) := diamondTable _ _ _ _ hi ho
  simpa only [eq] using k

theorem forced (enc : I → W) (readout : W → W) (works : ∀ i, readout (enc i) = standard i)
    (oneSide : Monotone enc ∨ Monotone readout) :
    (∀ i, enc i = standard i) ∨ (∀ i, enc i = (standard i).swap) := by
  let f (w : W) := enc (rep w)
  have inv (w : W) : readout (f w) = w := (works _).trans (representative w)
  have inj : Function.Injective f := fun u v h => (inv u).symm.trans ((congrArg readout h).trans (inv v))
  have surj : Function.Surjective f := Finite.surjective_of_injective f inj
  have same (i : I) : enc i = f (standard i) := by
    obtain ⟨w,hw⟩ := surj (enc i)
    have h : w = standard i := (inv w).symm.trans ((congrArg readout hw).trans (works i))
    exact hw.symm.trans (congrArg f h)
  have ord : Monotone f ∨ (∀ u v, f u ≤ f v → u ≤ v) := by
    rcases oneSide with a|b
    · exact Or.inl (fun {_ _} h => a ⟨le_rfl,h⟩)
    · exact Or.inr (fun u v h => by simpa only [inv] using b h)
  rcases diamond f inj ord with a|b
  · exact Or.inl (fun i => (same i).trans (a _))
  · exact Or.inr (fun i => (same i).trans (b _))

end PEqualNP.Outside.L_meta_9806.LeafDiamond
