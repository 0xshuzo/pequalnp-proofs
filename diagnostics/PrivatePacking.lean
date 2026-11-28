import PEqualNP.Defs

namespace PEqualNP.Outside.PrivatePort9838

private theorem injBool {f : Bool → Bool} {a b : Bool} (h : f a ≠ f b) :
    Function.Injective f := by
  intro u v huv
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all

private theorem surjBool {f : Bool → Bool} (h : f false ≠ f true) :
    Function.Surjective f := by
  intro b
  cases a : f false <;> cases d : f true <;> cases b <;> first
    | exact ⟨false,a⟩
    | exact ⟨true,d⟩
    | simp_all

/-- One operand must change if a two-input node transmits a second independent
variable on both data rows but switches from ignoring the first to reading it.
The node and both external unary contexts may be arbitrary Boolean functions. -/
theorem distinguish (u₀ u₁ v₀ v₁ h₀ h₁ : Bool → Bool) (g : Bool → Bool → Bool)
    (minus : ∀ a b, h₀ (g (u₀ a) (v₀ b)) = b)
    (plus : ∀ a b, h₁ (g (u₁ a) (v₁ b)) = (a || b)) : u₀ ≠ u₁ := by
  rintro rfl
  have hj : h₀ (g (u₀ false) (v₀ false)) ≠ h₀ (g (u₀ false) (v₀ true)) := by
    simp [minus]
  have vi : v₀ false ≠ v₀ true := by
    intro hv
    apply hj
    rw [hv]
  have eq (d : Bool) : g (u₀ false) d = g (u₀ true) d := by
    obtain ⟨b,rfl⟩ := surjBool vi d
    apply injBool hj
    rw [minus,minus]
  have bad := congrArg h₁ (eq (v₁ false))
  rw [plus,plus] at bad
  contradiction

abbrev V := Fin 20
def rows : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]

def adj (p i : V) := ((rows[p.val]?).getD 0).testBit i.val
def base (i : V) (p : V) := !adj p i
def bump (i t : V) (p : V) := decide (p=t) || base i p
def coefficient (x : V → Bool) (i : V) := (List.finRange 20).any (fun p => x p && adj p i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem board : (∀ i j : V, i ≠ j → coefficient (base i) j = true) ∧
    (∀ i : V, coefficient (base i) i = false) ∧
    (∀ i t j : V, adj t i = true → coefficient (bump i t) j = true) ∧
    (∑ i : V, ((Finset.univ : Finset V).filter (fun p => adj p i)).card) = 95 := by
  decide +kernel


/-- Each selector has its own incoming operand at a two-controlled fork. The
sibling and the outer context may depend arbitrarily on all point inputs. -/
theorem privateLeaves
    (visible : V → Finset V) (u : V → (V → Bool) → Bool → Bool)
    (locality : ∀ i x y, (∀ t ∈ visible i, x t = y t) → u i x = u i y)
    (factor : ∀ i : V, ∃ j : V, j ≠ i ∧
      ∃ (v h : (V → Bool) → Bool → Bool) (g : Bool → Bool → Bool),
      ∀ x a b, h x (g (u i x a) (v x b)) =
        ((a && coefficient x i) || (b && coefficient x j))) :
    (∀ i t, adj t i = true → t ∈ visible i) ∧ 95 ≤ ∑ i, (visible i).card := by
  have privateInput (i t : V) (hit : adj t i = true) : t ∈ visible i := by
    obtain ⟨j,ne,v,h,g,model⟩ := factor i
    apply Classical.byContradiction
    intro ht
    apply distinguish (u i (base i)) (u i (bump i t))
        (v (base i)) (v (bump i t)) (h (base i)) (h (bump i t)) g
    · intro a b
      rw [model, board.2.1 i,board.1 i j (Ne.symm ne)]
      simp
    · intro a b
      rw [model,board.2.2.1 i t i hit,board.2.2.1 i t j hit]
      simp
    · apply locality
      intro p hp
      have different : p ≠ t := by
        rintro rfl
        exact ht hp
      simp [bump,different]
  refine ⟨privateInput,?_⟩
  rw [←board.2.2.2]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro t ht
  exact privateInput i t (Finset.mem_filter.mp ht).2

end PEqualNP.Outside.PrivatePort9838
