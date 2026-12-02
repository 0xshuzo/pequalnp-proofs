import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_179.OwnerSyndrome

def mix {ι : Type} (x y : ι → Bool) : ι → Bool := fun i => x i != y i

/-- Toggle one designated forbidden owner versus one allowed owner in each active
hole. Any affine system whose zero fiber picks only the all-allowed corner
on this subcube uses at least one equation per active hole. -/
theorem rankFloor (k d : Nat) (f : (Fin k → Bool) → Fin d → Bool)
    (linear : ∀ a b, f (mix a b) = mix (f a) (f b))
    (isolated : ∀ a, f a = (fun _ => false) → a = (fun _ => false)) :
    k ≤ d := by
  have inj : Function.Injective f := by
    intro x y heq
    have hh : f (mix x y) = (fun _ => false) := by
      rw [linear,heq]
      funext i
      simp [mix]
    have hz := isolated _ hh
    funext j
    have hb := congrFun hz j
    simpa [mix] using hb
  have count := Fintype.card_le_of_injective f inj
  have powers : 2^k ≤ 2^d := by simpa using count
  by_contra! h
  exact (Nat.not_lt_of_ge powers) (Nat.pow_lt_pow_right (by decide : 1<2) h)

abbrev W := BitVec 4
def sum4 (a b c d : W) : W := a ^^^ b ^^^ c ^^^ d
def activePart (m u v : W) : W := if m &&& u = 0 then 0 else v
def completePart (m u v carry : W) : W := if m &&& u = 0 then carry &&& u else v
def total (m a b c d : W) : W :=
  sum4 (activePart m 1 a) (activePart m 2 b) (activePart m 4 c) (activePart m 8 d)

def Exact (A B C D : Set W) : Prop :=
  ∀ a∈A, ∀ b∈B, ∀ c∈C, ∀ d∈D, sum4 a b c d = 0 →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0

theorem singlePiece (u v : W) (unit : u=1 ∨ u=2 ∨ u=4 ∨ u=8) : v &&& u = 0 ∨ v &&& u = u := by
  revert u v
  decide +kernel

theorem available {S : Set W} {m u x v : W} (o : 0 ∈ S) (e : u ∈ S) (h : x ∈ S)
    (unit : u=1 ∨ u=2 ∨ u=4 ∨ u=8) : completePart m u x v ∈ S := by
  unfold completePart
  split
  · rcases singlePiece u v unit with hv|hv
    · simpa only [hv] using o
    · simpa only [hv] using e
  · exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cancels (m a b c d : W) (h : m &&& total m a b c d = 0) :
    let x := total m a b c d
    sum4 (completePart m 1 a x) (completePart m 2 b x)
      (completePart m 4 c x) (completePart m 8 d x) = 0 := by
  revert m a b c d
  decide +kernel

/-- With one reference forbidden owner's syndrome fixed to each unit vector,
every nonempty group of active nonzero choices has nonzero XOR *inside*
that group's coordinates. Outside coordinates can be cancelled by choosing
the corresponding unit-vector owners in the remaining holes. -/
theorem noBalancedSubset {A B C D : Set W} (ex : Exact A B C D)
    (hA : 0∈A ∧ 1∈A) (hB : 0∈B ∧ 2∈B)
    (hC : 0∈C ∧ 4∈C) (hD : 0∈D ∧ 8∈D)
    {a b c d : W} (ha : a∈A) (hb : b∈B) (hc : c∈C) (hd : d∈D) (m : W)
    (live : activePart m 1 a ≠ 0 ∨ activePart m 2 b ≠ 0 ∨
            activePart m 4 c ≠ 0 ∨ activePart m 8 d ≠ 0) :
    m &&& total m a b c d ≠ 0 := by
  intro hz
  let v := total m a b c d
  have hh := ex _ (available (m:=m) (v:=v) hA.1 hA.2 ha (by decide))
    _ (available (m:=m) (v:=v) hB.1 hB.2 hb (by decide))
    _ (available (m:=m) (v:=v) hC.1 hC.2 hc (by decide))
    _ (available (m:=m) (v:=v) hD.1 hD.2 hd (by decide)) (cancels _ _ _ _ _ hz)
  obtain ⟨zA,zB,zC,zD⟩ := hh
  have eqzero {u x : W} (q : completePart m u x v = 0) : activePart m u x = 0 := by
    by_cases e : m &&& u = 0 <;> simp_all [completePart,activePart]
  rcases live with h|h|h|h
  · exact h (eqzero zA)
  · exact h (eqzero zB)
  · exact h (eqzero zC)
  · exact h (eqzero zD)

end PEqualNP.Outside.L_pcx_179.OwnerSyndrome
