import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_859

open PEqualNP.AndCount

private def hood : Fin 7 → ℕ := ![16, 32, 64, 64, 97, 82, 60]

private def adjB (u v : Fin 7) : Bool := (hood u).testBit v.val

private lemma adj_iff (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 4), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)})
    (u v : Fin 7) : G.Adj u v ↔ adjB u v = true := by
  rw [← SimpleGraph.mem_edgeSet, hG]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  revert u v
  decide +kernel

private def mcs : List ℕ := [112, 97, 82, 60]

private def misOfMask (m : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun v => !m.testBit v.val)

private lemma mcs_valid : ∀ m ∈ mcs,
    (∀ v ∈ misOfMask m, ∀ w ∈ misOfMask m, adjB v w = false) ∧
    (∀ u : Fin 7, u ∉ misOfMask m → ∃ v ∈ misOfMask m, adjB u v = true) := by
  decide +kernel

private lemma cover_all_verts : ∀ v : Fin 7, ∃ m ∈ mcs, v ∈ misOfMask m := by
  decide +kernel

private lemma outVars_empty (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 4), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)})
    (C : AndCountCircuit 7)
    (hC : ∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
      (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) →
      C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) :
    C.outVars = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  obtain ⟨m, hm, hvm⟩ := cover_all_verts v
  obtain ⟨hind, hmax⟩ := mcs_valid m hm
  have hI := (hC (misOfMask m)
    (fun a ha b hb hadj => by
      rw [adj_iff G hG] at hadj
      have := hind a ha b hb
      simp_all)
    (fun u hu => by
      obtain ⟨w, hw, hbw⟩ := hmax u hu
      exact ⟨w, hw, (adj_iff G hG u w).mpr hbw⟩)).1
  have ht : C.eval (misOfMask m) = true := decide_eq_true (Or.inl ⟨v, hv, hvm⟩)
  rw [hI] at ht
  cases ht

private lemma rowCover {n : ℕ} (E : AndCountCircuit n)
    (I : Finset (Fin n)) (hout : E.outVars = ∅) (hfl : E.eval I = false) :
    ∃ f : Fin E.size → Option Bool,
      (∀ g ∈ E.outGates, f g ≠ none) ∧
      (∀ v ∈ I, ∀ g : Fin E.size,
        (f g = some false → v ∉ E.leftVars g) ∧
        (f g = some true → v ∉ E.rightVars g)) ∧
      ∀ w ∉ I, E.eval (insert w I) = true →
        ∃ g : Fin E.size,
          (f g = some false ∧ w ∈ E.leftVars g) ∨
          (f g = some true ∧ w ∈ E.rightVars g) := by
  classical
  have sideTrue_def : ∀ {k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k) (val : Fin k → Bool),
      AndCountCircuit.sideTrue U B F i val =
        decide ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ val j = true) := fun _ _ _ _ _ => rfl
  have eval_def : ∀ (E : AndCountCircuit n) (U : Finset (Fin n)),
      E.eval U = decide ((∃ v ∈ E.outVars, v ∈ U) ∨ ∃ j ∈ E.outGates, E.gateVal U j = true) := fun _ _ => rfl
  have sideTrue_congr : ∀ {k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
      (val val' : Fin k → Bool), (∀ j : Fin k, j < i → val j = val' j) →
      AndCountCircuit.sideTrue U B F i val =
        AndCountCircuit.sideTrue U B F i val' := by
    intro k U B F i val val' h
    rw [sideTrue_def, sideTrue_def, decide_eq_decide]
    constructor
    · rintro (h1 | ⟨j, hj, hlt, hv⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨j, hj, hlt, by rw [← h j hlt]; exact hv⟩
    · rintro (h1 | ⟨j, hj, hlt, hv⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨j, hj, hlt, by rw [h j hlt]; exact hv⟩
  have fuel_indep : ∀ (E : AndCountCircuit n) (U : Finset (Fin n))
      (d d' : ℕ) (i : Fin E.size), i.val < d → i.val < d' →
      E.gateValFuel U d i = E.gateValFuel U d' i := by
    intro E U d
    induction d with
    | zero => intro d' i h; exact absurd h (Nat.not_lt_zero _)
    | succ e ih =>
      intro d' i h h'
      cases d' with
      | zero => exact absurd h' (Nat.not_lt_zero _)
      | succ e' =>
        have key : ∀ j : Fin E.size, j < i → E.gateValFuel U e j = E.gateValFuel U e' j := by
          intro j hj; exact ih e' j (by omega) (by omega)
        show (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateValFuel U e) &&
              AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateValFuel U e)) =
             (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateValFuel U e') &&
              AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateValFuel U e'))
        rw [sideTrue_congr U (E.leftVars i) (E.leftGates i) i _ _ key,
            sideTrue_congr U (E.rightVars i) (E.rightGates i) i _ _ key]
  have gateVal_eq : ∀ (E : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin E.size),
      E.gateVal U i =
        (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateVal U) &&
         AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateVal U)) := by
    intro E U i
    have hi : i.val < E.size := i.2
    obtain ⟨e, he⟩ : ∃ e, E.size = e + 1 := ⟨E.size - 1, by omega⟩
    have key : ∀ j : Fin E.size, j < i → E.gateValFuel U e j = E.gateVal U j := by
      intro j hj; exact fuel_indep E U e E.size j (by omega) j.2
    have h1 : E.gateVal U i = E.gateValFuel U (e + 1) i :=
      fuel_indep E U E.size (e + 1) i i.2 (by omega)
    rw [h1]
    show (AndCountCircuit.sideTrue U (E.leftVars i) (E.leftGates i) i (E.gateValFuel U e) &&
          AndCountCircuit.sideTrue U (E.rightVars i) (E.rightGates i) i (E.gateValFuel U e)) = _
    rw [sideTrue_congr U (E.leftVars i) (E.leftGates i) i _ _ key,
        sideTrue_congr U (E.rightVars i) (E.rightGates i) i _ _ key]
  let sideL (i : Fin E.size) : Bool :=
    AndCountCircuit.sideTrue I (E.leftVars i) (E.leftGates i) i (E.gateVal I)
  let sideR (i : Fin E.size) : Bool :=
    AndCountCircuit.sideTrue I (E.rightVars i) (E.rightGates i) i (E.gateVal I)
  let f : Fin E.size → Option Bool := fun i =>
    if sideL i = false then some false
    else if sideR i = false then some true
    else none
  refine ⟨f, ?_, ?_, ?_⟩
  · intro g hg hfg
    have hLR : sideL g = true ∧ sideR g = true := by
      cases hl : sideL g <;> cases hr : sideR g <;> simp [f, hl, hr] at hfg ⊢
    have hgv : E.gateVal I g = true := by
      rw [gateVal_eq E I g]
      change (sideL g && sideR g) = true
      rw [hLR.1, hLR.2]; rfl
    have het : E.eval I = true := decide_eq_true (Or.inr ⟨g, hg, hgv⟩)
    rw [hfl] at het; cases het
  · intro v hv g
    constructor
    · intro hf hvl
      have hsL : sideL g = true := decide_eq_true (Or.inl ⟨v, hvl, hv⟩)
      simp only [f, hsL, Bool.true_eq_false, ↓reduceIte] at hf
      split_ifs at hf; cases hf
    · intro hf hvr
      have hsR : sideR g = true := decide_eq_true (Or.inl ⟨v, hvr, hv⟩)
      simp only [f, hsR, Bool.true_eq_false, ↓reduceIte] at hf
      split_ifs at hf; cases hf
  · intro w hwI hev
    let S : Finset (Fin E.size) :=
      Finset.univ.filter (fun i => E.gateVal I i = false ∧ E.gateVal (insert w I) i = true)
    have hSne : S.Nonempty := by
      rw [eval_def, decide_eq_true_eq] at hev
      rcases hev with ⟨u, huO, _⟩ | ⟨i, hiO, hit⟩
      · rw [hout] at huO; exact (Finset.notMem_empty _ huO).elim
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hit⟩⟩
        rw [Bool.eq_false_iff]
        intro hti
        have het : E.eval I = true := decide_eq_true (Or.inr ⟨i, hiO, hti⟩)
        rw [hfl] at het; cases het
    let g := S.min' hSne
    have hgS : g ∈ S := S.min'_mem hSne
    have hgF : E.gateVal I g = false := (Finset.mem_filter.mp hgS).2.1
    have hgT : E.gateVal (insert w I) g = true := (Finset.mem_filter.mp hgS).2.2
    have hmin : ∀ j : Fin E.size, j < g → E.gateVal (insert w I) j = true → E.gateVal I j = true := by
      intro j hj hjt
      by_contra hnf
      have hjf : E.gateVal I j = false := Bool.eq_false_iff.mpr hnf
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjf, hjt⟩
      exact (not_le_of_gt hj) (S.min'_le j hjS)
    rw [gateVal_eq E (insert w I) g, Bool.and_eq_true] at hgT
    rw [gateVal_eq E I g] at hgF
    change (sideL g && sideR g) = false at hgF
    by_cases hL : sideL g = false
    · refine ⟨g, Or.inl ⟨by simp only [f, hL, ↓reduceIte], ?_⟩⟩
      have hLT := hgT.1
      rw [sideTrue_def, decide_eq_true_eq] at hLT
      rcases hLT with ⟨v, hv, hvI⟩ | ⟨j, hj, hji, hjt⟩
      · rcases Finset.mem_insert.mp hvI with rfl | hvi
        · exact hv
        · have ht : sideL g = true := decide_eq_true (Or.inl ⟨v, hv, hvi⟩)
          rw [hL] at ht; cases ht
      · have ht : sideL g = true := decide_eq_true (Or.inr ⟨j, hj, hji, hmin j hji hjt⟩)
        rw [hL] at ht; cases ht
    · have hLt : sideL g = true := by
        cases h' : sideL g
        · exact (hL h').elim
        · rfl
      have hR : sideR g = false := by rw [hLt, Bool.true_and] at hgF; exact hgF
      refine ⟨g, Or.inr ⟨by simp only [f, hLt, hR, Bool.true_eq_false, ↓reduceIte], ?_⟩⟩
      have hRT := hgT.2
      rw [sideTrue_def, decide_eq_true_eq] at hRT
      rcases hRT with ⟨v, hv, hvI⟩ | ⟨j, hj, hji, hjt⟩
      · rcases Finset.mem_insert.mp hvI with rfl | hvi
        · exact hv
        · have ht : sideR g = true := decide_eq_true (Or.inl ⟨v, hv, hvi⟩)
          rw [hR] at ht; cases ht
      · have ht : sideR g = true := decide_eq_true (Or.inr ⟨j, hj, hji, hmin j hji hjt⟩)
        rw [hR] at ht; cases ht

private lemma mcs_cover (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 4), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)})
    (C : AndCountCircuit 7)
    (hC : ∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
      (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) →
      C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true)
    (m : ℕ) (hm : m ∈ mcs) :
    ∃ f : Fin C.size → Option Bool,
      (∀ g ∈ C.outGates, f g ≠ none) ∧
      (∀ v : Fin 7, m.testBit v.val = false → ∀ g : Fin C.size,
        (f g = some false → v ∉ C.leftVars g) ∧
        (f g = some true → v ∉ C.rightVars g)) ∧
      ∀ w : Fin 7, m.testBit w.val = true →
        ∃ g : Fin C.size,
          (f g = some false ∧ w ∈ C.leftVars g) ∨
          (f g = some true ∧ w ∈ C.rightVars g) := by
  have hout := outVars_empty G hG C hC
  obtain ⟨hind, hmax⟩ := mcs_valid m hm
  have hI := hC (misOfMask m)
    (fun a ha b hb hadj => by
      rw [adj_iff G hG] at hadj
      have := hind a ha b hb
      simp_all)
    (fun u hu => by
      obtain ⟨w, hw, hbw⟩ := hmax u hu
      exact ⟨w, hw, (adj_iff G hG u w).mpr hbw⟩)
  obtain ⟨f, hf3, hf1, hf2⟩ := rowCover C (misOfMask m) hout hI.1
  refine ⟨f, hf3, ?_, ?_⟩
  · intro v hv
    exact hf1 v (by simp [misOfMask, hv])
  · intro w hw
    have hwI : w ∉ misOfMask m := by simp [misOfMask, hw]
    exact hf2 w hwI (hI.2 w hwI)

private lemma out_nonempty (G : SimpleGraph (Fin 7)) (hG : G.edgeSet = {s(0, 4), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)})
    (C : AndCountCircuit 7)
    (hC : ∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
      (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) →
      C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true)
    (m : ℕ) (hm : m ∈ mcs) (w : Fin 7) (hw : m.testBit w.val = true) :
    ∃ g : Fin C.size, g ∈ C.outGates := by
  have hout := outVars_empty G hG C hC
  obtain ⟨hind, hmax⟩ := mcs_valid m hm
  have hI := hC (misOfMask m)
    (fun a ha b hb hadj => by
      rw [adj_iff G hG] at hadj
      have := hind a ha b hb
      simp_all)
    (fun u hu => by
      obtain ⟨w, hw, hbw⟩ := hmax u hu
      exact ⟨w, hw, (adj_iff G hG u w).mpr hbw⟩)
  have hwI : w ∉ misOfMask m := by simp [misOfMask, hw]
  have hT := hI.2 w hwI
  have hT' : (∃ v ∈ C.outVars, v ∈ insert w (misOfMask m)) ∨
      ∃ j ∈ C.outGates, C.gateVal (insert w (misOfMask m)) j = true := by
    have : C.eval (insert w (misOfMask m)) = true := hT
    unfold AndCountCircuit.eval at this
    exact of_decide_eq_true this
  rcases hT' with ⟨u, hu, _⟩ | ⟨j, hj, _⟩
  · rw [hout] at hu; exact absurd hu (Finset.notMem_empty _)
  · exact ⟨j, hj⟩

-- the finite part: packed contribution words, search over at most SG gate vectors

private def Cov (need : ℕ) (L : List ℕ) : Prop := ∀ b, need.testBit b = true → ∃ x ∈ L, x.testBit b = true

private def dfs (cands : List ℕ) : ℕ → ℕ → Bool
  | 0, need => need == 0
  | d + 1, need => need == 0 || cands.any fun c => c.testBit need.log2 &&
      (if d = 0 then (need ^^^ (need &&& c)) == 0 else dfs cands d (need ^^^ (need &&& c)))

private lemma dfs_succ (cands : List ℕ) (d need : ℕ) :
    dfs cands (d + 1) need = (need == 0 || cands.any fun c => c.testBit need.log2 &&
      dfs cands d (need ^^^ (need &&& c))) := by
  rcases d with _ | d
  · simp [dfs]
  · simp [dfs]

private lemma clear_bit (need c : ℕ) (b : ℕ) :
    (need ^^^ (need &&& c)).testBit b = (need.testBit b && !c.testBit b) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases need.testBit b <;> cases c.testBit b <;> rfl

private lemma zero_of_no_bits (need : ℕ) (h : ∀ b, need.testBit b = false) : need = 0 :=
  Nat.eq_of_testBit_eq (fun i => by rw [h i, Nat.zero_testBit])

private lemma cov_remove (need c y : ℕ) (s t : List ℕ) (hyc : y &&& c = y)
    (hcov : Cov need (s ++ y :: t)) : Cov (need ^^^ (need &&& c)) (s ++ t) := by
  intro b hb
  rw [clear_bit] at hb
  have hb1 : need.testBit b = true := by
    cases h1 : need.testBit b <;> simp_all
  have hb2 : c.testBit b = false := by
    cases h2 : c.testBit b <;> simp_all
  obtain ⟨z, hz, hzb⟩ := hcov b hb1
  rcases List.mem_append.mp hz with h | h
  · exact ⟨z, List.mem_append_left _ h, hzb⟩
  · rcases List.mem_cons.mp h with rfl | h'
    · exfalso
      have : (z &&& c).testBit b = true := by rw [hyc]; exact hzb
      rw [Nat.testBit_and, hb2] at this
      simp at this
    · exact ⟨z, List.mem_append_right _ h', hzb⟩

private lemma dfs_sound (cands R : List ℕ) (hdom : ∀ x ∈ R, ∃ c ∈ cands, x &&& c = x) :
    ∀ (d need : ℕ), dfs cands d need = false → ∀ L : List ℕ, L.length ≤ d →
      (∀ x ∈ L, x ∈ R) → ¬ Cov need L := by
  intro d
  induction d with
  | zero =>
    intro need h L hL hR hcov
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL0
    have hne : need ≠ 0 := by
      intro h0; subst h0; simp [dfs] at h
    apply hne
    apply zero_of_no_bits
    intro b
    by_contra hb
    have hb' : need.testBit b = true := by simpa using hb
    obtain ⟨x, hx, _⟩ := hcov b hb'
    exact absurd hx (List.not_mem_nil)
  | succ d ih =>
    intro need h L hL hR hcov
    rw [dfs_succ] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false] at h
    obtain ⟨hne, hany⟩ := h
    have hb : need.testBit need.log2 = true := Nat.testBit_log2 hne
    obtain ⟨y, hy, hyb⟩ := hcov _ hb
    obtain ⟨s, t, hst⟩ := List.append_of_mem hy
    obtain ⟨c, hc, hyc⟩ := hdom y (hR y hy)
    have hcb : c.testBit need.log2 = true := by
      have : (y &&& c).testBit need.log2 = true := by rw [hyc]; exact hyb
      rw [Nat.testBit_and] at this
      exact ((Bool.and_eq_true _ _).mp this).2
    have hd := hany c hc
    have hd' : dfs cands d (need ^^^ (need &&& c)) = false := by simpa [hcb] using hd
    refine ih _ hd' (s ++ t) ?_ ?_ (cov_remove need c y s t hyc (by rw [hst] at hcov; exact hcov))
    · have := congrArg List.length hst
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
    · intro z hz
      apply hR
      rw [hst]
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

private lemma final_no (R RF cands candsF : List ℕ) (need d : ℕ)
    (hdom : R.all (fun x => cands.any (fun c => x &&& c == x)) = true)
    (hdomF : RF.all (fun x => candsF.any (fun c => x &&& c == x)) = true)
    (hno : candsF.all (fun c => !(dfs cands d (need ^^^ (need &&& c)))) = true) :
    ∀ L : List ℕ, L.length ≤ d + 1 → (∀ x ∈ L, x ∈ R) → (∃ x ∈ L, x ∈ RF) → ¬ Cov need L := by
  intro L hL hR ⟨x0, hx0, hx0F⟩ hcov
  have hdom' : ∀ x ∈ R, ∃ c ∈ cands, x &&& c = x := by
    intro x hx
    have := List.all_eq_true.mp hdom x hx
    obtain ⟨c, hc, hxc⟩ := List.any_eq_true.mp this
    exact ⟨c, hc, by simpa using hxc⟩
  obtain ⟨c0, hc0, hxc0⟩ : ∃ c ∈ candsF, x0 &&& c = x0 := by
    have := List.all_eq_true.mp hdomF x0 hx0F
    obtain ⟨c, hc, hxc⟩ := List.any_eq_true.mp this
    exact ⟨c, hc, by simpa using hxc⟩
  have hno0 := List.all_eq_true.mp hno c0 hc0
  have hno0' : dfs cands d (need ^^^ (need &&& c0)) = false := by simpa using hno0
  obtain ⟨s, t, hst⟩ := List.append_of_mem hx0
  refine dfs_sound cands R hdom' d _ hno0' (s ++ t) ?_ ?_ (cov_remove need c0 x0 s t hxc0 (by rw [hst] at hcov; exact hcov))
  · have := congrArg List.length hst
    simp only [List.length_append, List.length_cons] at this ⊢
    omega
  · intro y hy
    apply hR
    rw [hst]
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

-- the data of this graph

private def cm : List ℕ := [112, 97, 82, 60]

private def MM : ℕ := 4

private def SG : ℕ := 2

private def allV : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (allV m).flatMap fun l => [0 :: l, 1 :: l, 2 :: l]

private lemma mem_allV : ∀ (l : List ℕ), (∀ x ∈ l, x < 3) → l ∈ allV l.length := by
  intro l
  induction l with
  | nil => intro _; simp [allV]
  | cons a l ih =>
    intro h
    have ha : a < 3 := h a List.mem_cons_self
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [allV, List.mem_flatMap, List.length_cons]
    refine ⟨l, hl, ?_⟩
    interval_cases a <;> simp

private def contribK (v : List ℕ) (k : ℕ) : ℕ :=
  if v.getD k 0 = 0 then 0 else
    (List.range MM).foldl (fun a k' => if v.getD k' 0 = v.getD k 0 then a &&& cm.getD k' 0 else a)
      (cm.getD k 0)

private def pack : List ℕ → ℕ
  | [] => 0
  | x :: l => 2 ^ 8 * pack l + x

private def contribP (v : List ℕ) : ℕ := pack ((List.range MM).map (contribK v))

private def needP : ℕ := pack cm

private def fullB (v : List ℕ) : Bool := (List.range MM).all fun k => v.getD k 0 != 0

private def Rall : List ℕ := (allV MM).map contribP

private def Rfull : List ℕ := ((allV MM).filter fullB).map contribP

private def cands : List ℕ := [1011875920, 1006657632, 1012006912, 1006657792, 1006633072, 810680368, 1010843712, 5398624, 805331248, 5267792, 5398784, 5374064, 542253088, 269508704, 24944, 269508880, 542122064, 809517104, 269484144, 536879216, 4210800]

private def candsF : List ℕ := [1010843712, 542253088, 269508704, 269508880, 542122064, 809517104, 112]

private lemma testBit_pack : ∀ (l : List ℕ), (∀ x ∈ l, x < 2 ^ 8) → ∀ b,
    (pack l).testBit b = (l.getD (b / 8) 0).testBit (b % 8) := by
  intro l
  induction l with
  | nil => intro _ b; simp [pack]
  | cons x l ih =>
    intro h b
    have hx : x < 2 ^ 8 := h x List.mem_cons_self
    have hl : ∀ y ∈ l, y < 2 ^ 8 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [pack, Nat.testBit_two_pow_mul_add _ hx]
    split
    · next hb =>
      have h1 : b / 8 = 0 := by omega
      have h2 : b % 8 = b := by omega
      rw [h1, h2]; simp
    · next hb =>
      have h1 : b / 8 = (b - 8) / 8 + 1 := by omega
      have h2 : b % 8 = (b - 8) % 8 := by omega
      rw [ih hl (b - 8), h1, h2]; simp

private lemma cm_lt : ∀ x ∈ cm, x < 2 ^ 7 := by
  decide +kernel

private lemma cm_len : cm.length = MM := by
  decide +kernel

private lemma cm_sub : ∀ k < MM, cm.getD k 0 ∈ mcs := by
  decide +kernel

private lemma foldl_le (g : ℕ → ℕ → ℕ) (hg : ∀ a x, g a x ≤ a) :
    ∀ (l : List ℕ) (init : ℕ), l.foldl g init ≤ init := by
  intro l
  induction l with
  | nil => intro init; exact le_refl _
  | cons x l ih => intro init; exact le_trans (ih _) (hg _ _)

private lemma contribK_lt (v : List ℕ) (k : ℕ) (hk : k < MM) : contribK v k < 2 ^ 8 := by
  have hcm : cm.getD k 0 < 2 ^ 8 := by
    have hmem : cm.getD k 0 ∈ cm := by
      rw [List.getD_eq_getElem cm 0 (by rw [cm_len]; exact hk)]
      exact List.getElem_mem _
    exact lt_of_lt_of_le (cm_lt _ hmem) (Nat.pow_le_pow_right (by norm_num) (by decide))
  unfold contribK
  split_ifs with h
  · exact by norm_num
  · refine lt_of_le_of_lt (foldl_le _ (fun a x => ?_) _ _) hcm
    split_ifs
    · exact Nat.and_le_left
    · exact le_refl _

private lemma testBit_contribP (v : List ℕ) (hv : v ∈ allV MM) (k w : ℕ) (hk : k < MM) (hw : w < 8) :
    (contribP v).testBit (8 * k + w) = (contribK v k).testBit w := by
  have hb : ∀ x ∈ (List.range MM).map (contribK v), x < 2 ^ 8 := by
    intro x hx
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
    exact contribK_lt v k' (List.mem_range.mp hk')
  rw [contribP, testBit_pack _ hb]
  have h1 : (8 * k + w) / 8 = k := by omega
  have h2 : (8 * k + w) % 8 = w := by omega
  rw [h1, h2]
  simp [hk]

private lemma contribK_true (v : List ℕ) (k w : ℕ) (hk : k < MM) (hne : v.getD k 0 ≠ 0)
    (hw : (cm.getD k 0).testBit w = true)
    (hall : ∀ k' < MM, v.getD k' 0 = v.getD k 0 → (cm.getD k' 0).testBit w = true) :
    (contribK v k).testBit w = true := by
  unfold contribK
  rw [if_neg hne]
  have key : ∀ (l : List ℕ) (a : ℕ), a.testBit w = true → (∀ k' ∈ l, k' < MM) →
      (l.foldl (fun a k' => if v.getD k' 0 = v.getD k 0 then a &&& cm.getD k' 0 else a) a).testBit w
        = true := by
    intro l
    induction l with
    | nil => intro a ha _; exact ha
    | cons k' l ih =>
      intro a ha hl
      simp only [List.foldl_cons]
      apply ih
      · split
        · next h => rw [Nat.testBit_and, ha, hall k' (hl k' List.mem_cons_self) h]; rfl
        · exact ha
      · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)
  exact key (List.range MM) _ hw (fun k' hk' => List.mem_range.mp hk')

private def dOf : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private lemma dOf_lt (o : Option Bool) : dOf o < 3 := by cases o with
  | none => simp [dOf]
  | some b => cases b <;> simp [dOf]

private lemma dOf_ne (o : Option Bool) (h : o ≠ none) : dOf o ≠ 0 := by
  cases o with
  | none => exact absurd rfl h
  | some b => cases b <;> simp [dOf]

private lemma dOf_inj (a b : Option Bool) (ha : a ≠ none) (h : dOf a = dOf b) : a = b := by
  cases a with
  | none => exact absurd rfl ha
  | some x => cases b with
    | none => cases x <;> simp [dOf] at h
    | some y => cases x <;> cases y <;> simp [dOf] at h ⊢

-- one kernel call per top candidate (the kernel's memory grows with the work of a single call)
private lemma hno_0 : (!(dfs cands (SG - 1) (needP ^^^ (needP &&& 1010843712)))) = true := by
  decide +kernel

private lemma hno_1 : (!(dfs cands (SG - 1) (needP ^^^ (needP &&& 542253088)))) = true := by
  decide +kernel

private lemma hno_2 : (!(dfs cands (SG - 1) (needP ^^^ (needP &&& 269508704)))) = true := by
  decide +kernel

private lemma hno_3 : (!(dfs cands (SG - 1) (needP ^^^ (needP &&& 269508880)))) = true := by
  decide +kernel

private lemma hno_4 : (!(dfs cands (SG - 1) (needP ^^^ (needP &&& 542122064)))) = true := by
  decide +kernel

private lemma hno_5 : (!(dfs cands (SG - 1) (needP ^^^ (needP &&& 809517104)))) = true := by
  decide +kernel

private lemma hno_6 : (!(dfs cands (SG - 1) (needP ^^^ (needP &&& 112)))) = true := by
  decide +kernel

private lemma hno_all : candsF.all (fun c => !(dfs cands (SG - 1) (needP ^^^ (needP &&& c)))) = true := by
  rw [List.all_eq_true]
  intro c hc
  simp only [candsF, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hno_0
  · exact hno_1
  · exact hno_2
  · exact hno_3
  · exact hno_4
  · exact hno_5
  · exact hno_6


private lemma main_proof : ∀ G : SimpleGraph (Fin 7), G.edgeSet = {s(0, 4), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)} → ∀ C : PEqualNP.AndCount.AndCountCircuit 7, C.WellFormed → (∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) → (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) → 3 ≤ C.size := by
  intro G hG C _ hC
  by_contra hlt
  have hsz : C.size ≤ SG := by simp only [SG]; omega
  have hex : ∀ k : Fin MM, ∃ f : Fin C.size → Option Bool,
      (∀ g ∈ C.outGates, f g ≠ none) ∧
      (∀ v : Fin 7, (cm.getD k.val 0).testBit v.val = false → ∀ g : Fin C.size,
        (f g = some false → v ∉ C.leftVars g) ∧ (f g = some true → v ∉ C.rightVars g)) ∧
      ∀ w : Fin 7, (cm.getD k.val 0).testBit w.val = true → ∃ g : Fin C.size,
        (f g = some false ∧ w ∈ C.leftVars g) ∨ (f g = some true ∧ w ∈ C.rightVars g) :=
    fun k => mcs_cover G hG C hC _ (cm_sub k.val k.isLt)
  choose F hF3 hF1 hF2 using hex
  let dg : ℕ → Fin C.size → ℕ := fun k g => if h : k < MM then dOf (F ⟨k, h⟩ g) else 0
  let vec : Fin C.size → List ℕ := fun g => (List.range MM).map (fun k => dg k g)
  have hvecget : ∀ g k, k < MM → (vec g).getD k 0 = dg k g := by
    intro g k hk
    simp [vec, hk]
  have hvec : ∀ g, vec g ∈ allV MM := by
    intro g
    have h1 : ∀ x ∈ vec g, x < 3 := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hk' := List.mem_range.mp hk
      show dg k g < 3
      simp only [dg, dif_pos hk']
      exact dOf_lt _
    have := mem_allV (vec g) h1
    rwa [show (vec g).length = MM by simp [vec]] at this
  -- an output gate exists, and it is never `none` on any of the maximal independent sets
  have hk0 : 0 < MM := by decide
  obtain ⟨w0, hw0⟩ : ∃ w : Fin 7, (cm.getD 0 0).testBit w.val = true := by decide +kernel
  obtain ⟨g0, hg0⟩ := out_nonempty G hG C hC (cm.getD 0 0) (cm_sub 0 hk0) w0 hw0
  have hfull : fullB (vec g0) = true := by
    unfold fullB
    rw [List.all_eq_true]
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [hvecget g0 k hk']
    simp only [dg, dif_pos hk']
    simpa using dOf_ne _ (hF3 ⟨k, hk'⟩ g0 hg0)
  -- the gates' words cover the needed bits
  let L : List ℕ := List.ofFn fun g : Fin C.size => contribP (vec g)
  have hcov : Cov needP L := by
    intro b hb
    have hcmb : ∀ x ∈ cm, x < 2 ^ 8 := fun x hx =>
      lt_of_lt_of_le (cm_lt x hx) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [needP, testBit_pack cm hcmb b] at hb
    have hk : b / 8 < MM := by
      by_contra hk
      rw [List.getD_eq_default _ _ (by rw [cm_len]; omega)] at hb
      simp at hb
    set k := b / 8 with hkdef
    set w := b % 8 with hwdef
    have hw8 : w < 8 := by omega
    have hwN : w < 7 := by
      by_contra hwN
      have hlt' : cm.getD k 0 < 2 ^ 7 := by
        have hmem : cm.getD k 0 ∈ cm := by
          rw [List.getD_eq_getElem cm 0 (by rw [cm_len]; exact hk)]
          exact List.getElem_mem _
        exact cm_lt _ hmem
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 7 ≤ 2 ^ w))
      rw [this] at hb
      cases hb
    obtain ⟨g, hg⟩ := hF2 ⟨k, hk⟩ ⟨w, hwN⟩ hb
    have hdne : (vec g).getD k 0 ≠ 0 := by
      rw [hvecget g k hk]
      simp only [dg, dif_pos hk]
      rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp [dOf]
    refine ⟨contribP (vec g), List.mem_ofFn.mpr ⟨g, rfl⟩, ?_⟩
    have hbk : b = 8 * k + w := by omega
    rw [hbk, testBit_contribP (vec g) (hvec g) k w hk hw8]
    refine contribK_true (vec g) k w hk hdne hb ?_
    intro k' hk' heq
    by_contra hnot
    have hfalse : (cm.getD k' 0).testBit w = false := by simpa using hnot
    have hF1' := hF1 ⟨k', hk'⟩ ⟨w, hwN⟩ hfalse g
    rw [hvecget g k' hk', hvecget g k hk] at heq
    simp only [dg, dif_pos hk, dif_pos hk'] at heq
    rcases hg with ⟨h, hmem⟩ | ⟨h, hmem⟩
    · have hne : F ⟨k, hk⟩ g ≠ none := by rw [h]; simp
      have := dOf_inj _ _ hne heq.symm
      rw [h] at this
      exact hF1'.1 this.symm hmem
    · have hne : F ⟨k, hk⟩ g ≠ none := by rw [h]; simp
      have := dOf_inj _ _ hne heq.symm
      rw [h] at this
      exact hF1'.2 this.symm hmem
  have hdomR : Rall.all (fun x => cands.any (fun c => x &&& c == x)) = true := by decide +kernel
  have hdomF : Rfull.all (fun x => candsF.any (fun c => x &&& c == x)) = true := by decide +kernel
  have hno := hno_all
  refine final_no Rall Rfull cands candsF needP (SG - 1) hdomR hdomF hno L ?_ ?_ ?_ hcov
  · simp only [L, List.length_ofFn]
    have : SG - 1 + 1 = SG := by simp [SG]
    omega
  · intro x hx
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hx
    exact List.mem_map.mpr ⟨vec g, hvec g, rfl⟩
  · exact ⟨contribP (vec g0), List.mem_ofFn.mpr ⟨g0, rfl⟩,
      List.mem_map.mpr ⟨vec g0, List.mem_filter.mpr ⟨hvec g0, hfull⟩, rfl⟩⟩

end PEqualNP.Outside.L_meta_859

theorem PEqualNP.Outside.L_meta_859 : ∀ G : SimpleGraph (Fin 7), G.edgeSet = {s(0, 4), s(1, 5), s(2, 6), s(3, 6), s(4, 5), s(4, 6), s(5, 6)} → ∀ C : PEqualNP.AndCount.AndCountCircuit 7, C.WellFormed → (∀ I : Finset (Fin 7), (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) → (∀ u, u ∉ I → ∃ v ∈ I, G.Adj u v) → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) → 3 ≤ C.size :=
  PEqualNP.Outside.L_meta_859.main_proof
