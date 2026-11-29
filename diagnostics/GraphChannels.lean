import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9809.GraphChannels

variable {I Z V : Type} [DecidableEq V]
def output (inside : I → Prop) (shore : I → Finset V) (outer : Finset V → Prop)
    (i : I) (x : Finset V) : Prop := inside i ∨ outer x ∨ (shore i ∩ x).Nonempty

theorem exact (inside : I → Prop) (side : I → Finset V) (inner : Z → Prop)
    (bank : Z → Finset V) (outer : Finset V → Prop) (encode : I → Z)
    (zero : ¬ outer ∅) (single : ∀ v, ¬ outer {v}) :
    (∀ i x, output inside side outer i x ↔ output inner bank outer (encode i) x) ↔
    (∀ i, inside i ↔ inner (encode i)) ∧
    (∀ i, ¬ inside i → side i = bank (encode i)) := by
  classical
  constructor
  · intro h
    have base (i : I) : inside i ↔ inner (encode i) := by
      simpa [output,zero] using h i ∅
    refine ⟨base,?_⟩
    intro i hi
    have hz : ¬ inner (encode i) := fun hc => hi ((base i).mpr hc)
    ext v
    have meet (s : Finset V) : (s ∩ {v}).Nonempty ↔ v ∈ s := by
      constructor
      · rintro ⟨a,ha⟩
        obtain ⟨hs,hh⟩ := Finset.mem_inter.mp ha
        exact (Finset.mem_singleton.mp hh) ▸ hs
      · intro hv
        exact ⟨v,Finset.mem_inter.mpr ⟨hv,Finset.mem_singleton_self _⟩⟩
    simpa only [output,hi,hz,single, false_or,meet] using h i {v}
  · rintro ⟨p,q⟩ i x
    by_cases yes : inside i
    · exact ⟨fun _ => Or.inl ((p i).mp yes),fun _ => Or.inl yes⟩
    · simp only [output,p i,q i yes]

def allowed (z : Fin 8) : Bool := !(z.val.testBit 0 && z.val.testBit 1)

theorem sixCodes : Fintype.card {z : Fin 8 // allowed z = true} = 6 := by decide +kernel

theorem sixClean {T : Type} [Fintype T] (sig : T → Finset V) (different : Function.Injective sig)
    (encode : T → Fin 8) (safe : ∀ t, allowed (encode t) = true)
    (readout : Fin 8 → Finset V) (same : ∀ t, sig t = readout (encode t)) : Fintype.card T ≤ 6 := by
  let pick (t : T) : {z : Fin 8 // allowed z = true} := ⟨encode t,safe t⟩
  have inj : Function.Injective pick := by
    intro t u h
    have e : encode t = encode u := congrArg Subtype.val h
    apply different
    rw [same t,same u,e]
  exact (Fintype.card_le_of_injective pick inj).trans sixCodes.le
end PEqualNP.Outside.L_meta_9809.GraphChannels
