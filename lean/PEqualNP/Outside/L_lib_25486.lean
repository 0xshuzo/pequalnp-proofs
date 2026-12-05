import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25486_aux

def Elim (A : ℕ → ℕ → Bool) (n : ℕ) (p : ℕ → ℕ) (b : Bool) : Prop :=
  (∀ u v, u < n → v < n → u ≠ v → p u ≠ p v) ∧
  ∀ v u w, v < n → u < n → w < n → u ≠ w →
    A v u = b → A v w = b → p v < p u → p v < p w → A u w = b

lemma no_two_edges {A : ℕ → ℕ → Bool} {n : ℕ} {q : ℕ → ℕ}
    (sym : ∀ u v, A u v = A v u) (loop : ∀ u, A u u = false) (hq : Elim A n q false)
    {a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (ab : A a b = true) (cd : A c d = true)
    (ac : A a c = false) (ad : A a d = false)
    (bc : A b c = false) (bd : A b d = false) : False := by
  have hab : a ≠ b := by intro e; rw [e, loop] at ab; contradiction
  have hcd : c ≠ d := by intro e; rw [e, loop] at cd; contradiction
  have hac : a ≠ c := by intro e; rw [e, cd] at ad; contradiction
  have had : a ≠ d := by intro e; rw [e, sym d c, cd] at ac; contradiction
  have hbc : b ≠ c := by intro e; rw [e, cd] at bd; contradiction
  have hbd : b ≠ d := by intro e; rw [e, sym d c, cd] at bc; contradiction
  have h₁ := hq.1 a c ha hc hac
  have h₂ := hq.1 a d ha hd had
  have h₃ := hq.1 b c hb hc hbc
  have h₄ := hq.1 b d hb hd hbd
  have pick : (q a < q c ∧ q a < q d) ∨ (q b < q c ∧ q b < q d) ∨
      (q c < q a ∧ q c < q b) ∨ (q d < q a ∧ q d < q b) := by omega
  rcases pick with h | h | h | h
  · have h' := hq.2 a c d ha hc hd hcd ac ad h.1 h.2
    rw [cd] at h'
    contradiction
  · have h' := hq.2 b c d hb hc hd hcd bc bd h.1 h.2
    rw [cd] at h'
    contradiction
  · have h' := hq.2 c a b hc ha hb hab ((sym c a).trans ac) ((sym c b).trans bc) h.1 h.2
    rw [ab] at h'
    contradiction
  · have h' := hq.2 d a b hd ha hb hab ((sym d a).trans ad) ((sym d b).trans bd) h.1 h.2
    rw [ab] at h'
    contradiction

def Uniform (A : ℕ → ℕ → Bool) (s : Finset ℕ) (C : Set ℕ) (b : Bool) : Prop :=
  ∀ ⦃u w⦄, u ∈ s → w ∈ s → u ≠ w → u ∈ C → w ∈ C → A u w = b

lemma split {A : ℕ → ℕ → Bool} {n : ℕ} {p q : ℕ → ℕ}
    (sym : ∀ u v, A u v = A v u) (loop : ∀ u, A u u = false)
    (hp : Elim A n p true) (hq : Elim A n q false) (s : Finset ℕ) :
    (∀ z ∈ s, z < n) →
    ∃ C : Set ℕ, (∀ z ∈ C, z ∈ s) ∧ Uniform A s C true ∧ Uniform A s Cᶜ false := by
  classical
  refine Finset.strongInductionOn s ?_
  · intro s ih hbound
    by_cases hne : s.Nonempty
    · obtain ⟨a, ha, amin⟩ := Finset.exists_min_image s p hne
      let t := s.erase a
      have toS {z : ℕ} (hz : z ∈ t) : z ∈ s := (Finset.mem_erase.mp hz).2
      have neA {z : ℕ} (hz : z ∈ t) : z ≠ a := (Finset.mem_erase.mp hz).1
      have toT {z : ℕ} (hz : z ∈ s) (hza : z ≠ a) : z ∈ t := Finset.mem_erase.mpr ⟨hza, hz⟩
      obtain ⟨C, csub, hc, hi⟩ := ih t (Finset.erase_ssubset ha) (fun z hz => hbound z (toS hz))
      have high {z : ℕ} (hz : z ∈ t) : p a < p z :=
        lt_of_le_of_ne (amin z (toS hz)) (hp.1 a z (hbound a ha) (hbound z (toS hz)) (neA hz).symm)
      have simpA {u w : ℕ} (hu : u ∈ t) (hw : w ∈ t) (huw : u ≠ w)
          (au : A a u = true) (aw : A a w = true) : A u w = true :=
        hp.2 a u w (hbound a ha) (hbound u (toS hu)) (hbound w (toS hw))
          huw au aw (high hu) (high hw)
      by_cases hx : ∃ x ∈ t, x ∉ C ∧ A a x = true
      · obtain ⟨x, xt, xnc, ax⟩ := hx
        have aIndependent {z : ℕ} (zt : z ∈ t) (znc : z ∉ C) (znx : z ≠ x) :
            A a z = false := by
          cases az : A a z
          · rfl
          · have bad := simpA zt xt znx az ax
            rw [hi zt xt znx znc xnc] at bad
            contradiction
        let B : Set ℕ := { z | z ∈ C ∧ A x z = false }
        have aBlock {z : ℕ} (hz : z ∈ B) : A a z = false := by
          change z ∈ C ∧ A x z = false at hz
          cases az : A a z
          · rfl
          · have bad := simpA xt (csub z hz.1) (fun h => xnc (h ▸ hz.1)) ax az
            rw [hz.2] at bad
            contradiction
        have impossible {u w : ℕ} (hu : u ∈ t) (hw : w ∈ t)
            (uw : A u w = true) (au : A a u = false) (aw : A a w = false)
            (xu : A x u = false) (xw : A x w = false) : False :=
          no_two_edges sym loop hq (hbound a ha) (hbound x (toS xt))
            (hbound u (toS hu)) (hbound w (toS hw)) ax uw au aw xu xw
        have blockPair {u w : ℕ} (bu : u ∈ B) (bw : w ∈ B) (huw : u ≠ w) : False :=
          impossible (csub u bu.1) (csub w bw.1)
            (hc (csub u bu.1) (csub w bw.1) huw bu.1 bw.1) (aBlock bu) (aBlock bw) bu.2 bw.2
        have blockInd {u w : ℕ} (bu : u ∈ B) (wt : w ∈ t) (wnc : w ∉ C) (wnx : w ≠ x) :
            A u w = false := by
          cases uw : A u w
          · rfl
          · exact False.elim (impossible (csub u bu.1) wt uw (aBlock bu)
              (aIndependent wt wnc wnx) bu.2 (hi xt wt wnx.symm xnc wnc))
        let D : Set ℕ := (C \ B) ∪ {x}
        have memD {z : ℕ} : z ∈ D ↔ (z ∈ C ∧ z ∉ B) ∨ z = x := Iff.rfl
        have nonD {z : ℕ} (zs : z ∈ s) (zD : z ∉ D) :
            z = a ∨ z ∈ B ∨ (z ∈ t ∧ z ∉ C ∧ z ≠ x) := by
          by_cases za : z = a
          · exact Or.inl za
          by_cases zc : z ∈ C
          · exact Or.inr (Or.inl (by
              by_contra zb
              exact zD (memD.mpr (Or.inl ⟨zc, zb⟩))))
          · exact Or.inr (Or.inr ⟨toT zs za, zc, fun zx => zD (memD.mpr (Or.inr zx))⟩)
        have joinX {z : ℕ} (zc : z ∈ C) (zb : z ∉ B) : A x z = true := by
          cases xz : A x z
          · exact False.elim (zb ⟨zc, xz⟩)
          · rfl
        refine ⟨D, ?_, ?_, ?_⟩
        · intro z hz
          rcases memD.mp hz with hz | rfl
          · exact toS (csub z hz.1)
          · exact toS xt
        · intro u w _ _ huw uD wD
          rcases memD.mp uD with uc | rfl <;> rcases memD.mp wD with wc | rfl
          · exact hc (csub u uc.1) (csub w wc.1) huw uc.1 wc.1
          · exact (sym _ _).trans (joinX uc.1 uc.2)
          · exact joinX wc.1 wc.2
          · exact False.elim (huw rfl)
        · intro u w us ws huw uD wD
          rcases nonD us uD with rfl | bu | ⟨ut, unc, unx⟩ <;>
            rcases nonD ws wD with rfl | bw | ⟨wt, wnc, wnx⟩
          · exact False.elim (huw rfl)
          · exact aBlock bw
          · exact aIndependent wt wnc wnx
          · exact (sym _ _).trans (aBlock bu)
          · exact False.elim (blockPair bu bw huw)
          · exact blockInd bu wt wnc wnx
          · exact (sym _ _).trans (aIndependent ut unc unx)
          · exact (sym _ _).trans (blockInd bw ut unc unx)
          · exact hi ut wt huw unc wnc
      · have indA {z : ℕ} (zt : z ∈ t) (znc : z ∉ C) : A a z = false := by
          cases az : A a z
          · rfl
          · exact False.elim (hx ⟨z, zt, znc, az⟩)
        refine ⟨C, fun z zc => toS (csub z zc), ?_, ?_⟩
        · intro u w _ _ huw uc wc
          exact hc (csub u uc) (csub w wc) huw uc wc
        · intro u w us ws huw uC wC
          rcases eq_or_ne u a with rfl | ua
          · exact indA (toT ws huw.symm) wC
          · rcases eq_or_ne w a with rfl | wa
            · exact (sym _ _).trans (indA (toT us ua) uC)
            · exact hi (toT us ua) (toT ws wa) huw uC wC
    · have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst s
      refine ⟨∅, ?_, ?_, ?_⟩
      · simp
      · intro u w hu
        simp at hu
      · intro u w hu
        simp at hu

end PEqualNP.Outside.L_lib_25486_aux

theorem PEqualNP.Outside.L_lib_25486 :
    ∀ n m : ℕ,
  (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true) →
  (∃ q : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → q u ≠ q v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → PEqualNP.UniformTemplate.adj m v u = false → PEqualNP.UniformTemplate.adj m v w = false → q v < q u → q v < q w → PEqualNP.UniformTemplate.adj m u w = false) →
  (∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
      (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false)) := by
  classical
  intro n m ⟨p, hp⟩ ⟨q, hq⟩
  have sym (u v : ℕ) : PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
    have hb : (u != v) = (v != u) := bne_comm
    simp [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx, min_comm u v,
      max_comm u v, hb]
  have loop (u : ℕ) : PEqualNP.UniformTemplate.adj m u u = false := by
    simp [PEqualNP.UniformTemplate.adj]
  obtain ⟨C, _, hc, hi⟩ :=
    PEqualNP.Outside.L_lib_25486_aux.split sym loop hp
      ⟨hq.1, fun a b c ha hb hc _ => hq.2 a b c ha hb hc⟩ (Finset.range n)
      (fun z hz => Finset.mem_range.mp hz)
  refine ⟨fun z => decide (z ∈ C), ?_⟩
  intro u v hu hv hn
  constructor
  · intro c1 c2
    exact hc (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) hn
      (of_decide_eq_true c1) (of_decide_eq_true c2)
  · intro c1 c2
    exact hi (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) hn
      (of_decide_eq_false c1) (of_decide_eq_false c2)
