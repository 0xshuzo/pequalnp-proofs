import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3084_aux

lemma fixes_all {q : ℕ} (S : Finset (Fin q)) (h : q ≤ S.card+1) (s : Equiv.Perm (Fin q))
    (hf : ∀ x ∈ S, s x = x) : ∀ x : Fin q, s x = x := by
  intro x
  by_contra bad
  have a : x ∉ S := fun hx => bad (hf x hx)
  have b : s x ∉ S := fun hx => bad (s.injective (hf (s x) hx))
  have no : x ∉ insert (s x) S := by simp [a,Ne.symm bad]
  have cap := Finset.card_le_card (Finset.subset_univ (insert x (insert (s x) S)))
  rw [Finset.card_insert_of_notMem no, Finset.card_insert_of_notMem b] at cap
  simp at cap
  omega

end PEqualNP.Outside.L_lib_3084_aux

theorem PEqualNP.Outside.L_lib_3084 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q n m : Nat, 2 ≤ q →
  let Q := Fin q
  let V := Fin n
  let J := Fin m
  ∀ (E : Finset (V × V)) (block : V → J) (c : V → Q),
    let verts := (Finset.univ : Finset V)
    let localOK := fun (i : J) (d : V → Q) =>
      ∀ e ∈ E, block e.1 = i → d e.1 ≠ d e.2
    let feasible := fun (h b : Nat) =>
      ∃ t : Nat, t ≤ h ∧ ∃ (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)),
        (∀ e ∈ H, e.1 < e.2) ∧ X.card ≤ b ∧ ∀ d : V → Q,
          ((∀ e ∈ E, d e.1 ≠ d e.2) ∧
            ∃ a : Fin t → Q, (∀ e ∈ H, a e.1 ≠ a e.2) ∧
              ∀ e ∈ X, d e.1 ≠ a e.2) ↔
          ∃ s : Equiv.Perm Q, ∀ v : V, d v = s (c v)
    (∀ e ∈ E, e.1 < e.2 ∧ block e.1 = block e.2 ∧ c e.1 ≠ c e.2) →
    (∀ i : J, q ≤ ((verts.filter (fun v => block v ≠ i)).image c).card + 1) →
    ∀ h b : Nat, (feasible h b ↔
      ∃ (D : Finset Q) (B : Finset (V × Q)), D.card ≤ h ∧ B.card ≤ b ∧
        (∀ e ∈ B, e.2 ∈ D ∧ c e.1 ≠ e.2) ∧
        ∀ (i : J) (d : V → Q), localOK i d →
          (∀ e ∈ B, block e.1 = i → d e.1 ≠ e.2) →
          ∀ v : V, block v = i → d v = c v) := by
  classical
  intro q n m _ Q V J E block c verts localOK feasible same outside h b
  constructor
  · rintro ⟨t, ht, H, X, _, hX, select⟩
    obtain ⟨_,a,properA,incA⟩ := (select c).mpr ⟨Equiv.refl Q,fun _ => rfl⟩
    let D : Finset Q := Finset.univ.image a
    let B : Finset (V × Q) := X.image (fun e => (e.1,a e.2))
    have cd : D.card ≤ t := by simpa [D] using (Finset.card_image_le (s := Finset.univ) (f := a))
    refine ⟨D,B,cd.trans ht,Finset.card_image_le.trans hX,?_,?_⟩
    · intro e he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),incA i hi⟩
    · intro i d loc bans
      let w (v : V) : Q := if block v = i then d v else c v
      have fitE (e : V × V) (he : e ∈ E) : w e.1 ≠ w e.2 := by
        have eq := (same e he).2.1
        by_cases hh : block e.1 = i
        · have hh' : block e.2 = i := eq.symm.trans hh
          simpa [w,hh,hh'] using loc e he hh
        · have hh' : block e.2 ≠ i := fun x => hh (eq.trans x)
          simpa [w,hh,hh'] using (same e he).2.2
      have fitX (e : V × Fin t) (he : e ∈ X) : w e.1 ≠ a e.2 := by
        by_cases hh : block e.1 = i
        · simpa [w,hh] using bans (e.1,a e.2) (Finset.mem_image_of_mem _ he) hh
        · simpa [w,hh] using incA e he
      obtain ⟨s,hs⟩ := (select w).mp ⟨fitE,a,properA,fitX⟩
      have fixed : ∀ u : Q, s u = u := by
        let U : Finset V := Finset.univ.filter (fun v => block v ≠ i)
        let L : Finset Q := U.image c
        have bound : q ≤ L.card+1 := by
          have hh := outside i
          dsimp [verts] at hh
          unfold L U
          convert! hh
        apply PEqualNP.Outside.L_lib_3084_aux.fixes_all L bound
        intro u hu
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        simpa [w,(Finset.mem_filter.mp hv).2] using (hs v).symm
      intro v hv
      simpa [w,hv,fixed] using hs v
  · rintro ⟨D,B,hD,hB,valid,unique⟩
    let t := D.card
    let index : Fin t ≃ D := Fintype.equivOfCardEq (by simp [t])
    let H : Finset (Fin t × Fin t) := Finset.univ.filter (fun e => e.1 < e.2)
    let encode (e : B) : V × Fin t := (e.1.1,index.symm ⟨e.1.2,(valid e.1 e.2).1⟩)
    let X := B.attach.image encode
    have cardX : X.card ≤ b := by
      exact (by simpa [X] using Finset.card_image_le (s := B.attach) (f := encode) : X.card ≤ B.card).trans hB
    refine ⟨t,hD,H,X,fun e he => (Finset.mem_filter.mp he).2,cardX,?_⟩
    intro d
    constructor
    · rintro ⟨properD,a,properA,properX⟩
      have injA : Function.Injective a := by
        intro i j eq
        rcases lt_trichotomy i j with lt | eq | lt
        · exact False.elim (properA (i,j) (by simp [H,lt]) eq)
        · exact eq
        · exact False.elim (properA (j,i) (by simp [H,lt]) eq.symm)
      obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair
        (fun i : Fin t => (index i).val) a (fun i j e => index.injective (Subtype.ext e)) injA
      let w (v : V) := s.symm (d v)
      have bans (e : V × Q) (he : e ∈ B) : w e.1 ≠ e.2 := by
        intro hh
        have hx := properX (encode ⟨e,he⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
        have ea : a (encode ⟨e,he⟩).2 = s e.2 := by
          simpa [encode] using (hs (index.symm ⟨e.2,(valid e he).1⟩)).symm
        exact hx (by rw [ea,← hh]; simp [w,encode])
      refine ⟨s,fun v => ?_⟩
      have hv := unique (block v) w (fun e he _ => fun eq => properD e he (s.symm.injective eq))
        (fun e he _ => bans e he) v rfl
      exact (s.apply_symm_apply (d v)).symm.trans (congrArg s hv)
    · rintro ⟨s,hs⟩
      refine ⟨fun e he hh => (same e he).2.2 (s.injective ((hs e.1).symm.trans (hh.trans (hs e.2)))),
        fun i => s (index i).val, ?_, ?_⟩
      · intro e he eq
        exact (Finset.mem_filter.mp he).2.ne (index.injective (Subtype.ext (s.injective eq)))
      · intro e he
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
        simpa [encode,hs] using (valid u.1 u.2).2
