import PEqualNP.Defs

namespace KernelCount

abbrev Var (k : ℕ) := Fin k × Bool
def row (w : Fin k → Bool) : Finset (Var k) :=
  Finset.univ.image fun i => (i,w i)
def clause {k : ℕ} (i : Fin k) : Finset (Var k × Bool) :=
  {((i,false),true),((i,true),true)}
def live (w : Fin k → Bool) (i : Fin k) : Finset (Var k × Bool) :=
  (clause i).filter fun p => (p.1 ∈ row w ↔ p.2=true)

theorem member (w : Fin k → Bool) (i : Fin k) (b : Bool) :
    (i,b) ∈ row w ↔ w i=b := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    have e : j=i := congrArg Prod.fst hj
    have eb : w j=b := congrArg Prod.snd hj
    simpa only [e] using eb
  · rintro rfl; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem single (w : Fin k → Bool) (i : Fin k) :
    live w i = {((i,w i),true)} := by
  cases hb : w i <;> ext ⟨⟨j,b⟩,s⟩ <;> cases b <;> cases s <;>
    simp [live,clause,member,hb] <;> aesop

theorem exponential (book : Fin M → Finset (Var k × Bool))
    (kernel : ∀ w : Fin k → Bool, ∃ t : Fin M,
      (∀ p∈book t, (p.1∈row w ↔ p.2=true)) ∧
      ∀ i : Fin k, (live w i).card ≤ 2 → ∃ p∈book t, p∈live w i) : 2^k ≤ M := by
  classical
  choose label hold hit using kernel
  have inj : Function.Injective label := by
    intro w v e
    funext i
    obtain ⟨p,hp,hc⟩ := hit w i (by simp [single])
    rw [single,Finset.mem_singleton] at hc
    subst p
    rw [e] at hp
    have hv : (i,w i) ∈ row v := (hold v _ hp).mpr rfl
    exact ((member v i _).mp hv).symm
  simpa using Fintype.card_le_of_injective label inj

end KernelCount
