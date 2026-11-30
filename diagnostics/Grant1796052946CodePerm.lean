import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18855.MonotoneCode

variable {I : Type} [Fintype I] [DecidableEq I]

theorem rankLower (f : Finset I → Finset I) (inj : Function.Injective f)
    (mono : Monotone f) (S : Finset I) : S.card ≤ (f S).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hne : S ≠ insert i S := by
      intro he
      have hmem : i ∈ insert i S := Finset.mem_insert_self i S
      rw [← he] at hmem
      exact hi hmem
    have hlt : f S ⊂ f (insert i S) :=
      lt_of_le_of_ne (mono (Finset.subset_insert i S)) (fun e => hne (inj e))
    have hcard := Finset.card_lt_card hlt
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem codePermutes (e : Equiv.Perm (Finset I)) (mono : Monotone e) :
    ∃ p : Equiv.Perm I, ∀ S : Finset I, e S = S.image p := by
  classical
  have hin : ∀ S ∈ (Finset.univ : Finset (Finset I)), S.card ≤ (e S).card :=
    fun S _ => rankLower e e.injective mono S
  have he : (∑ S : Finset I, S.card) = ∑ S : Finset I, (e S).card :=
    (Equiv.sum_comp e (fun S : Finset I => S.card)).symm
  have rank (S : Finset I) : S.card = (e S).card :=
    (Finset.sum_eq_sum_iff_of_le hin).mp he S (Finset.mem_univ S)
  have ones (i : I) : ∃ j, e {i} = {j} := Finset.card_eq_one.mp (by simpa using (rank {i}).symm)
  choose r hr using ones
  have rinj : Function.Injective r := by
    intro i j same
    have h : ({i} : Finset I) = {j} := e.injective (by rw [hr i,hr j,same])
    simpa using h
  let p := Equiv.ofBijective r ⟨rinj,Finite.injective_iff_surjective.mp rinj⟩
  refine ⟨p,fun S => Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hsub : e {i} ⊆ e S := mono (Finset.singleton_subset_iff.mpr hi)
    rw [hr i] at hsub
    exact hsub (Finset.mem_singleton_self _)
  · rw [Finset.card_image_of_injective _ p.injective, rank S]

theorem decoderRigidity {G : Type} (coeff : G → Finset I)
    (onto : Function.Surjective coeff) (encode : G → Finset I)
    (decode : Finset I → Finset I) (mono : Monotone decode) (correct : ∀ g, decode (encode g) = coeff g) :
    ∃ p : Equiv.Perm I, ∀ g, coeff g = (encode g).image p := by
  classical
  have ds : Function.Surjective decode := by
    intro t
    obtain ⟨g,he⟩ := onto t
    exact ⟨encode g,(correct g).trans he⟩
  let e := Equiv.ofBijective decode ⟨Finite.injective_iff_surjective.mpr ds,ds⟩
  obtain ⟨p,hp⟩ := codePermutes e mono
  exact ⟨p,fun g => (correct g).symm.trans (hp (encode g))⟩


def pairs (i : Fin 5) : List Nat := (![[528, 288, 192],[514, 260, 136],[513, 68, 40],[257, 66, 24],[129, 34, 20]] : Fin 5 → List Nat) i
def coeff (a : Fin 1024) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => (pairs i).any fun m => (m &&& a.val) == m)
def reps : Array (Fin 1024) := #[0,192,136,200,40,196,168,204,24,194,152,202,56,198,184,206,20,193,137,201,42,197,169,205,28,195,153,203,58,199,185,207]
def mk (S : Finset (Fin 5)) := reps[(∑ i ∈ S, 2^i.val : Nat)]!

set_option maxRecDepth 8192 in
theorem coeffReps : ∀ S : Finset (Fin 5), coeff (mk S) = S := by decide +kernel

theorem exactFive (encode : Fin 1024 → Finset (Fin 5)) (decode : Finset (Fin 5) → Finset (Fin 5))
    (mono : Monotone decode) (correct : ∀ g, decode (encode g) = coeff g) :
    ∃ p : Equiv.Perm (Fin 5), ∀ g, coeff g = (encode g).image p :=
  decoderRigidity coeff (fun S => ⟨mk S,coeffReps S⟩) encode decode mono correct

end PEqualNP.Outside.L_meta_18855.MonotoneCode
