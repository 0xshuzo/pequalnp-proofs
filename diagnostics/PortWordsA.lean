import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171441_aux

section FinitePorts
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem greedy {q : ℕ} (hq : 0 < q) (R : V → Finset V)
    (hs : ∀ x y, x ∈ R y → y ∈ R x) (hcard : ∀ x, (R x).card < q) :
    ∀ U : Finset V, ∃ color : V → Fin q,
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∈ R x → color x ≠ color y := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hq⟩, by simp⟩
  | @insert a U ha ih =>
    obtain ⟨c, hc⟩ := ih
    have hex : ∃ z : Fin q, z ∉ (R a).image c := by
      by_contra! allmem
      have hh : (Finset.univ : Finset (Fin q)) ⊆ (R a).image c := fun z _ => allmem z
      have h1 := Finset.card_le_card hh
      have h2 : ((R a).image c).card ≤ (R a).card := Finset.card_image_le
      simpa using (not_lt_of_ge (show q ≤ (R a).card by simpa using h1.trans h2) (hcard a))
    obtain ⟨z, hz⟩ := hex
    refine ⟨fun u => if u = a then z else c u, ?_⟩
    intro x hx y hy hxy hr
    rcases Finset.mem_insert.mp hx with rfl | xU
    · have ya : y ≠ a := Ne.symm hxy
      simp only [if_pos rfl, if_neg ya]
      intro h
      exact hz (Finset.mem_image.mpr ⟨y, hr, h.symm⟩)
    · have xa : x ≠ a := by intro h; subst x; exact ha xU
      rcases Finset.mem_insert.mp hy with rfl | yU
      · simp only [if_neg xa, if_pos rfl]
        intro h
        exact hz (Finset.mem_image.mpr ⟨x, hs a x hr, h⟩)
      · have ya : y ≠ a := by intro h; subst y; exact ha yU
        simpa only [if_neg xa, if_neg ya] using hc x xU y yU hxy hr

theorem portColor (nb : V → Finset V) (symm : ∀ u v, v ∈ nb u → u ∈ nb v)
    (D : ℕ) (degree : ∀ u, (nb u).card ≤ D) :
    ∃ col : V → Fin (D^2+1),
      ∀ u v w, v ∈ nb u → w ∈ nb u → col v = col w → v = w := by
  classical
  let R (v : V) := (nb v).biUnion nb
  have sy (x y : V) (h : x ∈ R y) : y ∈ R x := by
    obtain ⟨w, hw, hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨w,symm w x hx,symm y w hw⟩
  have hc (v : V) : (R v).card < D^2+1 := by
    have sumBound : (∑ w ∈ nb v, (nb w).card) ≤ (nb v).card * D := by
      calc
        _ ≤ ∑ _w ∈ nb v, D := Finset.sum_le_sum fun w _ => degree w
        _ = _ := by simp
    have union : (R v).card ≤ ∑ w ∈ nb v, (nb w).card := Finset.card_biUnion_le
    have bound := union.trans sumBound
    exact Nat.lt_succ_of_le (by simpa only [R,pow_two] using bound.trans (Nat.mul_le_mul_right D (degree v)))
  obtain ⟨col, H⟩ := greedy (q := D^2+1) (by omega) R sy hc Finset.univ
  refine ⟨col, ?_⟩
  intro u v w hv hw eq
  by_contra h
  exact H v (Finset.mem_univ _) w (Finset.mem_univ _) h
    (Finset.mem_biUnion.mpr ⟨u, symm u v hv, hw⟩) eq

end FinitePorts

inductive Follow {V K : Type} (adj : V → V → Prop) (col : V → K) : V → List K → V → Prop
| nil (u : V) : Follow adj col u [] u
| step {u v w : V} {k : K} {tail : List K} (uv : adj u v) (cv : col v = k) (vw : Follow adj col v tail w) :
    Follow adj col u (k :: tail) w

theorem uniqueTarget {V K : Type} {A : V → V → Prop} {col : V → K}
    (hinj : ∀ u v w, A u v → A u w → col v = col w → v = w)
    {u x : V} {l : List K} (first : Follow A col u l x) :
    ∀ y, Follow A col u l y → x = y := by
  induction first with
  | nil u => intro y h; cases h; rfl
  | @step u v x k t huv cv htail ih =>
    intro y h
    cases h with
    | step huq cq hqy =>
      have same := hinj _ _ _ huv huq (cv.trans cq.symm)
      cases same
      exact ih _ hqy

theorem walkWord {V K : Type} {A : V → V → Prop} (col : V → K)
    {u v : V} {p : List V} (h : Follow A id u p v) :
    Follow A col u (p.map col) v := by
  induction h with
  | nil => exact Follow.nil _
  | step uv cv htail ih => exact Follow.step uv (congrArg col cv) ih

theorem relabel {V W K : Type} {A : V → V → Prop} {B : W → W → Prop}
    {col : V → K} {tint : W → K} (e : V ≃ W)
    (adj : ∀ u v, B (e u) (e v) ↔ A u v) (color : ∀ v, tint (e v) = col v) :
    ∀ {u w q}, Follow A col u w q → Follow B tint (e u) w (e q) := by
  intro u w q h
  induction h with
  | nil => exact Follow.nil _
  | @step a b z k tail ab cb _ ih =>
    exact Follow.step ((adj _ _).mpr ab) ((color b).trans cb) ih

end PEqualNP.Outside.L_meta_171441_aux
