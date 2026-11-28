import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_119.Marginal

variable {X K : Type} [DecidableEq K]

inductive Hull (op : X → X → X → X) (seed : X → Prop) : X → Prop where
  | point {x} : seed x → Hull op seed x
  | close {x y z} : Hull op seed x → Hull op seed y → Hull op seed z →
      Hull op seed (op x y z)

theorem hull_le {op : X → X → X → X} {seed region : X → Prop}
    (pts : ∀ x, seed x → region x)
    (closed : ∀ x y z, region x → region y → region z → region (op x y z))
    {x} (hx : Hull op seed x) : region x := by
  induction hx with
  | point p => exact pts _ p
  | close _ _ _ ix iy iz => exact closed _ _ _ ix iy iz

def AllOwned (bad : X → K → Prop) (m : Finset K) (x : X) : Prop :=
  ∀ k, bad x k → k ∈ m

def Pay (bad : X → K → Prop) (m : Finset K) (x : X) : Prop :=
  ∃ k ∈ m, bad x k

def Envelope (op : X → X → X → X) (bad : X → K → Prop)
    (m : Finset K) (prior : X → Prop) (x : X) : Prop :=
  (prior x ∨ Pay bad m x) ∧ ∀ a b,
    Hull op (AllOwned bad m) a → Hull op (AllOwned bad m) b →
    prior (op x a b) ∨ Pay bad m (op x a b)

structure Site (op : X → X → X → X) (bad : X → K → Prop)
    (m : Finset K) (prior region : X → Prop) : Prop where
  mandatory : ∀ x, AllOwned bad m x → region x
  upper : ∀ x, region x → prior x ∨ Pay bad m x
  closed : ∀ x y z, region x → region y → region z → region (op x y z)
  proper : ∃ y, ¬ region y

theorem site_le {op : X → X → X → X} {bad : X → K → Prop}
    {m : Finset K} {prior region outer : X → Prop}
    (s : Site op bad m prior region) (inc : ∀ x, prior x → outer x)
    {x} (hx : region x) : Envelope op bad m outer x := by
  have up : ∀ y, region y → (outer y ∨ Pay bad m y) := fun y hy =>
    (s.upper y hy).elim (fun h => Or.inl (inc y h)) Or.inr
  exact ⟨up x hx, fun a b ha hb => up _ (s.closed _ _ _ hx
    (hull_le s.mandatory s.closed ha) (hull_le s.mandatory s.closed hb))⟩

inductive History (op : X → X → X → X) (bad : X → K → Prop) :
    Nat → Finset K → (X → Prop) → Prop where
  | start : History op bad 0 ∅ (fun _ => False)
  | add {d n m prior region} : History op bad d n prior → Disjoint n m →
      Site op bad m prior region →
      History op bad (d+1) (n ∪ m) (fun x => prior x ∨ region x)

theorem merge_histories {op : X → X → X → X} {bad : X → K → Prop}
    (table : Nat → Finset K → X → Prop)
    (insert : ∀ d n m, Disjoint n m → ∀ x,
      (table d n x ∨ Envelope op bad m (table d n) x) → table (d+1) (n ∪ m) x)
    {d n prior} (h : History op bad d n prior) : ∀ x, prior x → table d n x := by
  induction h with
  | start => exact fun _ h => h.elim
  | @add d n m prior region _ disj site ih =>
    intro x hx
    exact insert d n m disj x (hx.elim (fun p => Or.inl (ih _ p))
      (fun p => Or.inr (site_le site ih p)))

/-- All assignments that the root cannot route to an exterior raw leaf and the
previous table cannot cover must lie in the last actual flat. -/
theorem terminal_hull {op : X → X → X → X} {bad : X → K → Prop}
    {m : Finset K} {prior outer region rootNeed : X → Prop}
    (s : Site op bad m prior region) (inc : ∀ x, prior x → outer x)
    (route : ∀ x, rootNeed x → prior x ∨ region x) :
    let forced := fun x => AllOwned bad m x ∨ (rootNeed x ∧ ¬ outer x)
    (∃ y, ¬ Hull op forced y) ∧
      ∀ x, Hull op forced x → outer x ∨ Pay bad m x := by
  dsimp only
  have seed : ∀ x, (AllOwned bad m x ∨ (rootNeed x ∧ ¬ outer x)) → region x := by
    intro x h
    rcases h with h | ⟨h,hn⟩
    · exact s.mandatory x h
    · exact (route x h).resolve_left (fun p => hn (inc x p))
  obtain ⟨y,hy⟩ := s.proper
  exact ⟨⟨y,fun h => hy (hull_le seed s.closed h)⟩,fun x h =>
    (s.upper x (hull_le seed s.closed h)).elim (fun p => Or.inl (inc x p)) Or.inr⟩

end PEqualNP.Outside.L_pcx_119.Marginal
