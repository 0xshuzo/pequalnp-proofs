import PEqualNP.Defs
namespace Grant1796044499.Sharp
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem needOverlap (x y z : V) (xy : x≠y) (zx : z≠x) (zy : z≠y)
    (P N : Clause V)
    (one : ∀ a : V→Bool, (a x=false ∨ a y=false) → a x=false ∨ ClauseSat a P)
    (two : ∀ a : V→Bool, (a x=false ∨ a y=false) → a y=false ∨ ClauseSat a P)
    (three : ∀ a : V→Bool, (a y=false ∨ a z=false) → a x=true ∨ ClauseSat a N ∨ a z=false) :
    ∃ a, ClauseSat a P ∧ ClauseSat a N := by
  let t : V→Bool := fun i => decide (i=z)
  have tx : t x=false := by simp [t,Ne.symm zx]
  have ty : t y=false := by simp [t,Ne.symm zy]
  have tz : t z=true := by simp [t]
  obtain h|hn|h := three t (Or.inl ty)
  · simp_all
  · obtain ⟨l,mem,hit⟩ := hn
    let a : V→Bool := fun i => decide (i=x)
    let b : V→Bool := fun i => !(a i)
    have ax : a x=true := by simp [a]
    have ay : a y=false := by simp [a,Ne.symm xy]
    have bx : b x=false := by simp [b,ax]
    have byy : b y=true := by simp [b,ay]
    have pa : ClauseSat a P := (one a (Or.inr ay)).resolve_left (by simp [ax])
    have pb : ClauseSat b P := (two b (Or.inl bx)).resolve_left (by simp [byy])
    by_cases u : a l.1=l.2
    · exact ⟨a,pa,l,mem,u⟩
    · have v : b l.1=l.2 := by
        change !(a l.1)=l.2
        cases h1 : a l.1 <;> cases h2 : l.2 <;> simp_all
      exact ⟨b,pb,l,mem,v⟩
  · simp_all

/-- The three actual XOR weakenings survive the replacement of parity one
    by x OR y and parity zero by z. The two incompatible signs then meet
    only on a physical hole collision. -/
theorem replacement (x y z : Bool) :
    ((x=false ∨ y=false) → x=false ∨ x=true ∨ y=true) ∧
    ((x=false ∨ y=false) → y=false ∨ x=true ∨ y=true) ∧
    ((y=false ∨ z=false) → x=true ∨ z=true ∨ z=false) ∧
    (((x || y) && z)=true → ((x && z)=true ∨ (y && z)=true)) := by
  cases x <;> cases y <;> cases z <;> decide

theorem realThree (x y z : Bool) :
    ((x=false ∨ y=false) → x=false ∨ (xor x y)=true) ∧
    ((x=false ∨ y=false) → y=false ∨ (xor x y)=true) ∧
    ((y=false ∨ z=false) → x=true ∨ (xor x y)=false ∨ z=false) := by
  cases x <;> cases y <;> cases z <;> decide
end Grant1796044499.Sharp
