import PEqualNP.Outside.L_meta_9752

namespace PairedFold9815

open PEqualNP.Outside.L_meta_9752.Engine

theorem constantCorner {R S : Type} (f : S → R) (a b : Wire R) (d : Nat)
    (hd : allowed true d)
    (pair : restrictRows f b = (if d < 2 then inv (restrictRows f a) else restrictRows f a)) :
    Constant (restrictRows f (comb d a b)) := by
  rw [restrict_comb, pair]
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · refine ⟨false, ?_⟩
    funext x
    cases hx : (restrictRows f a) x <;> simp [comb, combine, inv, hx]
  · refine ⟨true, ?_⟩
    funext x
    cases hx : (restrictRows f a) x <;> simp [comb, combine, inv, hx]
  · refine ⟨false, ?_⟩
    funext x
    cases hx : (restrictRows f a) x <;> simp [comb, combine, inv, hx]
  · refine ⟨false, ?_⟩
    funext x
    cases hx : (restrictRows f a) x <;> simp [comb, combine, inv, hx]

theorem pairedPrice {R S : Type} (f : S → R) {a b goal : Wire R} {d s L : Nat}
    {rest : List (Wire R)} {roots : List (Wire S)}
    (hd : allowed true d)
    (pair : restrictRows f b = (if d < 2 then inv (restrictRows f a) else restrictRows f a))
    (run : Run true goal s (comb d a b :: rest))
    (prepared : supply true roots (rest.map (restrictRows f)))
    (nc : ¬ Constant (restrictRows f goal))
    (price : ∀ q bs, Reach true roots q bs → Available true bs (restrictRows f goal) → L ≤ q) :
    L + mass (rest.map (restrictRows f)) + 2 ≤ s + 1 := by
  have hc := constantCorner f a b d hd pair
  have allReady : supply true roots ((comb d a b :: rest).map (restrictRows f)) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hr
    · exact Or.inr (Or.inl hc)
    · exact prepared w hr
  have bound := projected_bound f run nc (p := 0) Reach.start allReady price
  have one : cost (restrictRows f (comb d a b)) = 1 := by simp [cost, hc]
  simp only [List.map_cons, mass_cons, one, Nat.zero_add] at bound
  omega

end PairedFold9815
