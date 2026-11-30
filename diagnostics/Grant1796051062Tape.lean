import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605

theorem finite_error_budget {I T : Type} [DecidableEq T]
    (S : Finset I) (bad : I → Finset T) (p N : Nat)
    (bounds : ∀ i ∈ S, (S.card*p)*(bad i).card ≤ N) :
    p * (S.biUnion bad).card ≤ N := by
  classical
  by_cases h : S.Nonempty
  · have hs := Finset.card_pos.mpr h
    suffices mul : S.card*(p*(S.biUnion bad).card) ≤ S.card*N by
      exact Nat.le_of_mul_le_mul_left mul hs
    calc
      S.card * (p * (S.biUnion bad).card) ≤ (S.card*p) * ∑ i ∈ S, (bad i).card := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i ∈ S, (S.card*p)*(bad i).card := Finset.mul_sum ..
      _ ≤ ∑ _i ∈ S, N := Finset.sum_le_sum bounds
      _ = S.card*N := by simp
  · have empty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [empty]

theorem simultaneous {I : Type} (ell a : Nat) (S : Finset I)
    (bad : I → Finset (Fin ell → Bool)) (ok : (Fin ell → Bool) → Prop)
    (safe : ∀ t, (∀ i ∈ S, t ∉ bad i) → ok t)
    (bounds : ∀ i ∈ S, (S.card*2^a)*(bad i).card ≤ 2^ell) :
    2^a * Nat.card {t // ok t} ≥ (2^a-1)*2^ell := by
  classical
  let good := (Finset.univ : Finset (Fin ell → Bool)).filter ok
  let missed := (Finset.univ : Finset (Fin ell → Bool)).filter fun t => ¬ok t
  have sub : missed ⊆ S.biUnion bad := by
    intro t ht
    by_contra absent
    apply (Finset.mem_filter.mp ht).2
    apply safe t
    intro i hi hb
    exact absent (Finset.mem_biUnion.mpr ⟨i,hi,hb⟩)
  have small := le_trans (Nat.mul_le_mul_left (2^a) (Finset.card_le_card sub))
    (finite_error_budget S bad (2^a) (2^ell) bounds)
  have partition : good.card + missed.card = 2^ell := by
    simpa [good,missed] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ell → Bool))) ok)
  have equal : Nat.card {t // ok t} = good.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [equal]
  have total : 2^a*good.card + 2^a*missed.card = 2^a*2^ell := by
    rw [← Nat.mul_add,partition]
  rw [Nat.sub_mul,one_mul]
  omega

abbrev Tape (n : Nat) := Fin n → Bool

def shortEnd {k ell : Nat} (h : k ≤ ell) (t : Tape ell) : Tape k :=
  fun i => t (Fin.castLE h i)

theorem prefix_count (k ell : Nat) (h : k ≤ ell) (B : Finset (Tape k)) :
    ((Finset.univ : Finset (Tape ell)).filter fun t => shortEnd h t ∈ B).card = B.card * 2^(ell-k) := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  let bad := {t : Tape (k+r) // shortEnd h t ∈ B}
  let e : bad ≃ (↥B × Tape r) := {
    toFun := fun t => (⟨shortEnd h t.val,t.property⟩,fun j => t.val (Fin.natAdd k j))
    invFun := fun w => ⟨Fin.append w.1.val w.2,by
      have pre : shortEnd h (Fin.append w.1.val w.2) = w.1.val := by
        funext i
        change Fin.append w.1.val w.2 (Fin.castAdd r i) = _
        exact Fin.append_left _ _ i
      simpa only [pre] using w.1.property⟩
    left_inv := by
      intro t
      apply Subtype.ext
      funext j
      induction j using Fin.addCases with
      | left i => exact Fin.append_left _ _ i
      | right i => exact Fin.append_right _ _ i
    right_inv := by
      rintro ⟨t,v⟩
      apply Prod.ext
      · apply Subtype.ext
        funext i
        change Fin.append t.val v (Fin.castAdd r i) = _
        exact Fin.append_left _ _ i
      · funext i
        exact Fin.append_right _ _ i }
  have count := Fintype.card_congr e
  simpa [bad,Fintype.card_subtype] using count

theorem shared_prefix_success {I : Type} (S : Finset I) (ell a : Nat)
    (k : I → Nat) (length_ok : ∀ i, k i ≤ ell) (bad : (i : I) → Finset (Tape (k i)))
    (success : Tape ell → Prop)
    (all_good : ∀ t, (∀ i ∈ S, shortEnd (length_ok i) t ∉ bad i) → success t)
    (at_call : ∀ i ∈ S, (S.card*2^a)*(bad i).card ≤ 2^(k i)) :
    2^a * Nat.card {t // success t} ≥ (2^a-1)*2^ell := by
  classical
  let B (i : I) := (Finset.univ : Finset (Tape ell)).filter (fun t => shortEnd (length_ok i) t ∈ bad i)
  apply simultaneous ell a S B success
  · intro t ht
    exact all_good t (fun i hi h => ht i hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · intro i hi
    rw [show (B i).card = (bad i).card * 2^(ell-k i) from prefix_count _ _ _ _,←Nat.mul_assoc]
    have e : k i + (ell-k i) = ell := by have := length_ok i; omega
    simpa [←Nat.pow_add,e] using Nat.mul_le_mul_right (2^(ell-k i)) (at_call i hi)

theorem grid_call_budget {V : Type} (X : Finset V) (n q a : Nat) (hX : X.card ≤ q) :
    ((n/2+1)*X.powerset.card) * 2^a ≤ 2^(a+q+n+1) := by
  rw [Finset.card_powerset]
  have h1 : n/2+1 ≤ 2^(n+1) := by
    have key : n+1 ≤ 2^(n+1) := Nat.le_of_lt (Nat.lt_two_pow_self _)
    omega
  have h2 : 2^X.card ≤ 2^q := Nat.pow_le_pow_right (by decide) hX
  calc
    _ ≤ (2^(n+1)*2^q)*2^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = 2^(a+q+n+1) := by rw [←Nat.pow_add,←Nat.pow_add]; congr 1 <;> omega

end PEqualNP.Outside.L_meta_33605
