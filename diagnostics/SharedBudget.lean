import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.SharedPrice
universe u v w
variable {W : Type u} {Q : Type v} {L : Type w}
def part (a : Q → W → Bool) (s : Set W) (q : Q) (b : Bool) : Set W :=
  {x | x ∈ s ∧ a q x = b}

inductive Program (a : Q → W → Bool) (bank : L → Set W) (h : Set W) : Set W → Type (max u v w)
  | input {s : Set W} (j : L) (isInput : s ⊆ bank j) : Program a bank h s
  | saved {s : Set W} (stored : s ⊆ h) : Program a bank h s
  | query {s : Set W} (q : Q) (lo : Program a bank h (part a s q false))
      (hi : Program a bank h (part a s q true)) : Program a bank h s

def Program.leaves {a : Q → W → Bool} {bank : L → Set W} {h s : Set W} :
    Program a bank h s → Nat
  | .input _ _ => 1
  | .saved _ => 1
  | .query _ lo hi => lo.leaves + hi.leaves

structure Price (a : Q → W → Bool) (bank : L → Set W) where
  price : Set W → Nat
  gain : Set W → Nat
  noGain : gain ∅ = 0
  atInput : ∀ s j, s ⊆ bank j → price s ≤ 1
  atSaved : ∀ s, price s ≤ 1 + gain s
  priceSplit : ∀ s q, price s ≤ price (part a s q false) + price (part a s q true)
  gainSplit : ∀ (s f : Set W) q,
    gain (part a s q false ∩ f) + gain (part a s q true ∩ f) ≤ gain (s ∩ f)

theorem Program.local_bound {a : Q → W → Bool} {bank : L → Set W} {h s : Set W}
    (t : Program a bank h s) (p : Price a bank) :
    ∀ u ⊆ s, p.price u ≤ t.leaves + p.gain (u ∩ h) := by
  induction t with
  | input j hj =>
    intro u hu
    have k := p.atInput u j (fun ⦃_⦄ hx => hj (hu hx))
    simp only [Program.leaves]
    omega
  | saved hs =>
    intro u hu
    have huf : u ⊆ h := fun ⦃_⦄ hx => hs (hu hx)
    have he : u ∩ h = u := Set.ext (fun _ => ⟨fun hx => hx.1, fun hx => ⟨hx, huf hx⟩⟩)
    rw [he]
    exact p.atSaved u
  | query q lo hi il ir =>
    intro u hu
    have ll := il (part a u q false) (fun ⦃_⦄ hx => ⟨hu hx.1, hx.2⟩)
    have rr := ir (part a u q true) (fun ⦃_⦄ hx => ⟨hu hx.1, hx.2⟩)
    have cut := p.priceSplit u q
    have cost := p.gainSplit u h q
    simp only [Program.leaves]
    omega

theorem one_shared {a : Q → W → Bool} {bank : L → Set W} (p : Price a bank)
    {f : Set W} (prepare : Program a bank ∅ f) (finish : Program a bank f Set.univ)
    (exterior : Set W) (away : exterior ∩ f = ∅) (rootPrice : p.price Set.univ = 25)
    (budget : prepare.leaves + finish.leaves ≤ 19) :
    6 + p.price f ≤ p.gain f ∧ p.price f + p.price exterior ≤ 19 := by
  have prod := prepare.local_bound p f (fun ⦃_⦄ hx => hx)
  have cons := finish.local_bound p Set.univ (fun ⦃_⦄ hx => hx)
  have ext := finish.local_bound p exterior (Set.subset_univ _)
  simp only [Set.inter_empty, p.noGain, Nat.add_zero] at prod
  simp only [Set.univ_inter, rootPrice] at cons
  rw [away,p.noGain,Nat.add_zero] at ext
  omega
end PEqualNP.Outside.L_pcx_133.SharedPrice
