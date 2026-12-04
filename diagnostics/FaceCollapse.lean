import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755_aux.FaceCollapse

abbrev PairBits := Bool × Bool
def lit (i : Fin 6) (p : PairBits) : Bool :=
  match i.val with
  | 0 => false
  | 1 => true
  | 2 => p.1
  | 3 => p.2
  | 4 => !p.1
  | _ => !p.2

private theorem choices : ∀ a b : PairBits, ∀ f : PairBits → Bool,
    ∃ i : Fin 6, ∀ x : PairBits, (x = a ∨ x = b) → f x = lit i x := by
  decide +kernel

/-- On a restricted board presenting at most two patterns on a local pair,
every signal of a subcircuit over that pair becomes a literal or a constant. -/
theorem project_bank {X K : Type} (x : X → PairBits) (a b : PairBits)
    (face : ∀ z, x z = a ∨ x z = b) (bank : K → PairBits → Bool) :
    ∃ choose : K → Fin 6, ∀ k z, bank k (x z) = lit (choose k) (x z) := by
  classical
  let choose (k : K) := Classical.choose (choices a b (bank k))
  exact ⟨choose, fun k z => Classical.choose_spec (choices a b (bank k)) (x z) (face z)⟩

/-- Labeled fan-in-two AON programs with shared earlier sites. A function
is available after zero added gates if it is among the initial signals. -/
inductive Builds {X : Type} : List (X → Bool) → Nat → (X → Bool) → Prop where
  | input {W f} (h : f ∈ W) : Builds W 0 f
  | site {W n f} (g : X → Bool) (x y : X → Bool) (hx : x ∈ W) (hy : y ∈ W)
      (op : g = (fun z => x z && y z) ∨ g = (fun z => x z || y z) ∨ g = (fun z => !(x z)))
      (more : Builds (g :: W) n f) : Builds W (n+1) f

theorem transport {X Y : Type} {W : List (X → Bool)} {n f} (h : Builds W n f)
    (embed : Y → X) (V : List (Y → Bool))
    (available : ∀ w ∈ W, (fun z => w (embed z)) ∈ V) :
    Builds V n (fun z => f (embed z)) := by
  induction h generalizing V with
  | input h => exact .input (available _ h)
  | site g x y hx hy op more ih =>
    refine .site (fun z => g (embed z)) (fun z => x (embed z)) (fun z => y (embed z))
      (available _ hx) (available _ hy) ?_ ?_
    · rcases op with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · apply ih
      intro w hw
      rcases List.mem_cons.mp hw with rfl | old
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (available w old)

end PEqualNP.Outside.L_meta_9755_aux.FaceCollapse
