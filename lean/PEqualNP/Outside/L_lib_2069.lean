import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

namespace PEqualNP.Outside.L_lib_2069

abbrev X := Bool × Bool

def negVec (w : X → Bool) : X → Bool := fun a => !w a

def tBit (w : X → Bool) (p : X) : Bool := w (false, p.1) ^^ w (true, p.2)

def keyStd (w : X → Bool) (p : X) : X × Bool := (p, tBit w p)

def dotStd (u w : X → Bool) : ℤ :=
  ∑ a : X, (if u a = w a then (1 : ℤ) else -1)

lemma negVec_invol (w : X → Bool) : negVec (negVec w) = w := by
  funext a
  simp [negVec]

lemma negVec_ne_self (w : X → Bool) : negVec w ≠ w := by
  intro h
  have h0 := congrFun h (false, false)
  simp [negVec] at h0

lemma dotStd_expand (u w : X → Bool) :
    dotStd u w =
      (if u (false, false) = w (false, false) then (1 : ℤ) else -1) +
      (if u (false, true) = w (false, true) then (1 : ℤ) else -1) +
      (if u (true, false) = w (true, false) then (1 : ℤ) else -1) +
      (if u (true, true) = w (true, true) then (1 : ℤ) else -1) := by
  unfold dotStd
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  omega

lemma dotStd_self (u : X → Bool) : dotStd u u = 4 := by
  rw [dotStd_expand]
  simp

lemma dotStd_neg_right (u w : X → Bool) : dotStd u (negVec w) = - dotStd u w := by
  rw [dotStd_expand, dotStd_expand]
  unfold negVec
  have h1 : ∀ a b : Bool, (if a = !b then (1 : ℤ) else -1) = -(if a = b then (1 : ℤ) else -1) := by
    intro a b; cases a <;> cases b <;> rfl
  rw [h1, h1, h1, h1]
  omega

lemma dotStd_self_neg (u : X → Bool) : dotStd u (negVec u) = -4 := by
  rw [dotStd_neg_right, dotStd_self]

lemma dotStd_eq_four_iff (u w : X → Bool) : dotStd u w = 4 ↔ w = u := by
  constructor
  · intro h
    rw [dotStd_expand] at h
    funext ⟨a, b⟩
    cases a <;> cases b <;>
    · by_cases hff : u (false, false) = w (false, false) <;>
      by_cases hft : u (false, true) = w (false, true) <;>
      by_cases htf : u (true, false) = w (true, false) <;>
      by_cases htt : u (true, true) = w (true, true) <;>
      simp_all
  · rintro rfl
    exact dotStd_self w

lemma dotStd_eq_neg_four_iff (u w : X → Bool) : dotStd u w = -4 ↔ w = negVec u := by
  constructor
  · intro h
    have h4 : dotStd u (negVec w) = 4 := by
      rw [dotStd_neg_right, h]
      omega
    have heq : negVec w = u := (dotStd_eq_four_iff u (negVec w)).mp h4
    calc w = negVec (negVec w) := (negVec_invol w).symm
      _ = negVec u := by rw [heq]
  · rintro rfl
    exact dotStd_self_neg u

lemma v_eq_neg_of_u_eq {k : ℕ} {u v : Fin k → X → Bool} {G : Finset (Fin k)}
    (horth : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → dotStd (u c) (u d) + dotStd (v c) (v d) = 0)
    {c d : Fin k} (hc : c ∈ G) (hd : d ∈ G) (hcd : c ≠ d) (hu : u c = u d) :
    v d = negVec (v c) := by
  have h := horth c hc d hd hcd
  rw [hu, dotStd_self] at h
  have hv : dotStd (v c) (v d) = -4 := by omega
  exact (dotStd_eq_neg_four_iff (v c) (v d)).mp hv

lemma v_eq_of_u_neg {k : ℕ} {u v : Fin k → X → Bool} {G : Finset (Fin k)}
    (horth : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → dotStd (u c) (u d) + dotStd (v c) (v d) = 0)
    {c d : Fin k} (hc : c ∈ G) (hd : d ∈ G) (hcd : c ≠ d) (hu : u d = negVec (u c)) :
    v d = v c := by
  have h := horth c hc d hd hcd
  rw [hu, dotStd_self_neg] at h
  have hv : dotStd (v c) (v d) = 4 := by omega
  exact (dotStd_eq_four_iff (v c) (v d)).mp hv

lemma card_same_sign_le_two {k : ℕ} {u v : Fin k → X → Bool} {G : Finset (Fin k)}
    (horth : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → dotStd (u c) (u d) + dotStd (v c) (v d) = 0)
    (u0 : X → Bool) (A : Finset (Fin k)) (hAG : A ⊆ G)
    (hA : ∀ c ∈ A, u c = u0 ∨ u c = negVec u0) :
    A.card ≤ 2 := by
  by_contra hgt
  have h2 : 2 < A.card := by omega
  obtain ⟨c1, hc1, c2, hc2, c3, hc3, h12, h13, h23⟩ := Finset.two_lt_card.mp h2
  have hg1 : c1 ∈ G := hAG hc1
  have hg2 : c2 ∈ G := hAG hc2
  have hg3 : c3 ∈ G := hAG hc3
  rcases hA c1 hc1 with hu1 | hu1 <;> rcases hA c2 hc2 with hu2 | hu2 <;> rcases hA c3 hc3 with hu3 | hu3
  · have hv2 := v_eq_neg_of_u_eq horth hg1 hg2 h12 (hu1.trans hu2.symm)
    have hv3 := v_eq_neg_of_u_eq horth hg1 hg3 h13 (hu1.trans hu3.symm)
    have hv23 := v_eq_neg_of_u_eq horth hg2 hg3 h23 (hu2.trans hu3.symm)
    rw [hv2, hv3, negVec_invol] at hv23
    exact negVec_ne_self (v c1) hv23
  · have hv2 := v_eq_neg_of_u_eq horth hg1 hg2 h12 (hu1.trans hu2.symm)
    have hv3 := v_eq_of_u_neg horth hg1 hg3 h13 (by rw [hu1, hu3])
    have hv23 := v_eq_of_u_neg horth hg2 hg3 h23 (by rw [hu2, hu3])
    rw [hv2, hv3] at hv23
    exact negVec_ne_self (v c1) hv23.symm
  · have hv2 := v_eq_of_u_neg horth hg1 hg2 h12 (by rw [hu1, hu2])
    have hv3 := v_eq_neg_of_u_eq horth hg1 hg3 h13 (hu1.trans hu3.symm)
    have hv23 := v_eq_of_u_neg horth hg2 hg3 h23 (by rw [hu2, hu3, negVec_invol])
    rw [hv2, hv3] at hv23
    exact negVec_ne_self (v c1) hv23
  · have hv2 := v_eq_of_u_neg horth hg1 hg2 h12 (by rw [hu1, hu2])
    have hv3 := v_eq_of_u_neg horth hg1 hg3 h13 (by rw [hu1, hu3])
    have hv23 := v_eq_neg_of_u_eq horth hg2 hg3 h23 (hu2.trans hu3.symm)
    rw [hv2, hv3] at hv23
    exact negVec_ne_self (v c1) hv23.symm
  · have hv2 := v_eq_of_u_neg horth hg1 hg2 h12 (by rw [hu1, hu2, negVec_invol])
    have hv3 := v_eq_of_u_neg horth hg1 hg3 h13 (by rw [hu1, hu3, negVec_invol])
    have hv23 := v_eq_neg_of_u_eq horth hg2 hg3 h23 (hu2.trans hu3.symm)
    rw [hv2, hv3] at hv23
    exact negVec_ne_self (v c1) hv23.symm
  · have hv2 := v_eq_of_u_neg horth hg1 hg2 h12 (by rw [hu1, hu2, negVec_invol])
    have hv3 := v_eq_neg_of_u_eq horth hg1 hg3 h13 (hu1.trans hu3.symm)
    have hv23 := v_eq_of_u_neg horth hg2 hg3 h23 (by rw [hu2, hu3])
    rw [hv2, hv3] at hv23
    exact negVec_ne_self (v c1) hv23
  · have hv2 := v_eq_neg_of_u_eq horth hg1 hg2 h12 (hu1.trans hu2.symm)
    have hv3 := v_eq_of_u_neg horth hg1 hg3 h13 (by rw [hu1, hu3, negVec_invol])
    have hv23 := v_eq_of_u_neg horth hg2 hg3 h23 (by rw [hu2, hu3, negVec_invol])
    rw [hv2, hv3] at hv23
    exact negVec_ne_self (v c1) hv23.symm
  · have hv2 := v_eq_neg_of_u_eq horth hg1 hg2 h12 (hu1.trans hu2.symm)
    have hv3 := v_eq_neg_of_u_eq horth hg1 hg3 h13 (hu1.trans hu3.symm)
    have hv23 := v_eq_neg_of_u_eq horth hg2 hg3 h23 (hu2.trans hu3.symm)
    rw [hv2, hv3, negVec_invol] at hv23
    exact negVec_ne_self (v c1) hv23

lemma orth_of_same_sign {k : ℕ} {u v : Fin k → X → Bool} {G : Finset (Fin k)}
    (horth : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → dotStd (u c) (u d) + dotStd (v c) (v d) = 0)
    {c d e : Fin k} (hc : c ∈ G) (hd : d ∈ G) (he : e ∈ G)
    (hcd : c ≠ d) (hec : e ≠ c) (hed : e ≠ d)
    (hsign : u d = u c ∨ u d = negVec (u c)) :
    dotStd (u e) (u c) = 0 := by
  have h1 := horth e he c hc hec
  have h2 := horth e he d hd hed
  rcases hsign with hud | hud
  · have hvd := v_eq_neg_of_u_eq horth hc hd hcd hud.symm
    rw [hud, hvd, dotStd_neg_right] at h2
    omega
  · have hvd := v_eq_of_u_neg horth hc hd hcd hud
    rw [hud, hvd, dotStd_neg_right] at h2
    omega

def flipOther (p : X) (w : X → Bool) : X → Bool :=
  fun a => if a = (false, p.1) ∨ a = (true, p.2) then w a else !w a

lemma xor_eq_iff_pair (a1 a2 b1 b2 : Bool) (h : (a1 ^^ b1) = (a2 ^^ b2)) :
    (a2 = a1 ∧ b2 = b1) ∨ (a2 = !a1 ∧ b2 = !b1) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all

lemma bool_ne_not (a : Bool) : a ≠ !a := by
  cases a <;> decide

lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

lemma bool4_orth (a1 a2 b1 b2 c1 c2 d1 d2 : Bool)
    (hxor : (a1 ^^ b1) = (a2 ^^ b2))
    (hsum : (if a1 = a2 then (1 : ℤ) else -1) + (if b1 = b2 then 1 else -1) +
            (if c1 = c2 then 1 else -1) + (if d1 = d2 then 1 else -1) = 0) :
    (a2 = a1 ∧ b2 = b1 ∧ c2 = !c1 ∧ d2 = !d1) ∨
    (a2 = !a1 ∧ b2 = !b1 ∧ c2 = c1 ∧ d2 = d1) := by
  rcases xor_eq_iff_pair a1 a2 b1 b2 hxor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    simp only [↓reduceIte] at hsum
    have hc : c1 ≠ c2 := by
      intro h; rw [h] at hsum; by_cases hd : d1 = d2 <;> simp [hd] at hsum
    have hd : d1 ≠ d2 := by
      intro h; rw [h] at hsum; by_cases hc' : c1 = c2 <;> simp [hc'] at hsum
    exact ⟨rfl, rfl, bool_eq_not_of_ne hc, bool_eq_not_of_ne hd⟩
  · right
    have hna : a1 ≠ !a1 := bool_ne_not a1
    have hnb : b1 ≠ !b1 := bool_ne_not b1
    simp only [hna, hnb, ↓reduceIte] at hsum
    have hc : c1 = c2 := by
      by_contra h; by_cases hd : d1 = d2 <;> simp [h, hd] at hsum
    have hd : d1 = d2 := by
      by_contra h; by_cases hc' : c1 = c2 <;> simp [h, hc'] at hsum
    exact ⟨rfl, rfl, hc.symm, hd.symm⟩

lemma orth_unique_sign_of_const {p : X} {u1 u2 : X → Bool}
    (hbit : tBit u1 p = tBit u2 p) (hdot : dotStd u2 u1 = 0) :
    u2 = flipOther p u1 ∨ u2 = negVec (flipOther p u1) := by
  rw [dotStd_expand] at hdot
  unfold tBit at hbit
  rcases p with ⟨pa, pb⟩
  cases pa <;> cases pb
  · have h := bool4_orth (u1 (false, false)) (u2 (false, false))
      (u1 (true, false)) (u2 (true, false))
      (u1 (false, true)) (u2 (false, true))
      (u1 (true, true)) (u2 (true, true)) hbit (by
        have hsym : ∀ a b : Bool, (if b = a then (1 : ℤ) else -1) = (if a = b then 1 else -1) := by
          intro a b; cases a <;> cases b <;> rfl
        rw [hsym (u1 (false, false)), hsym (u1 (false, true)),
            hsym (u1 (true, false)), hsym (u1 (true, true))] at hdot
        omega)
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, h1, h2, h3, h4]
    · right; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, negVec, h1, h2, h3, h4]
  · have h := bool4_orth (u1 (false, false)) (u2 (false, false))
      (u1 (true, true)) (u2 (true, true))
      (u1 (false, true)) (u2 (false, true))
      (u1 (true, false)) (u2 (true, false)) hbit (by
        have hsym : ∀ a b : Bool, (if b = a then (1 : ℤ) else -1) = (if a = b then 1 else -1) := by
          intro a b; cases a <;> cases b <;> rfl
        rw [hsym (u1 (false, false)), hsym (u1 (false, true)),
            hsym (u1 (true, false)), hsym (u1 (true, true))] at hdot
        omega)
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, h1, h2, h3, h4]
    · right; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, negVec, h1, h2, h3, h4]
  · have h := bool4_orth (u1 (false, true)) (u2 (false, true))
      (u1 (true, false)) (u2 (true, false))
      (u1 (false, false)) (u2 (false, false))
      (u1 (true, true)) (u2 (true, true)) hbit (by
        have hsym : ∀ a b : Bool, (if b = a then (1 : ℤ) else -1) = (if a = b then 1 else -1) := by
          intro a b; cases a <;> cases b <;> rfl
        rw [hsym (u1 (false, false)), hsym (u1 (false, true)),
            hsym (u1 (true, false)), hsym (u1 (true, true))] at hdot
        omega)
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, h1, h2, h3, h4]
    · right; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, negVec, h1, h2, h3, h4]
  · have h := bool4_orth (u1 (false, true)) (u2 (false, true))
      (u1 (true, true)) (u2 (true, true))
      (u1 (false, false)) (u2 (false, false))
      (u1 (true, false)) (u2 (true, false)) hbit (by
        have hsym : ∀ a b : Bool, (if b = a then (1 : ℤ) else -1) = (if a = b then 1 else -1) := by
          intro a b; cases a <;> cases b <;> rfl
        rw [hsym (u1 (false, false)), hsym (u1 (false, true)),
            hsym (u1 (true, false)), hsym (u1 (true, true))] at hdot
        omega)
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, h1, h2, h3, h4]
    · right; funext ⟨x, y⟩; cases x <;> cases y <;> simp [flipOther, negVec, h1, h2, h3, h4]

def relTag (p : X) (w : X → Bool) : Bool × Bool :=
  (w (false, p.1) ^^ w (false, !p.1), w (false, p.1) ^^ w (true, !p.2))

lemma same_sign_of_relTag_eq {p : X} {u1 u2 : X → Bool}
    (hbit : tBit u1 p = tBit u2 p) (htag : relTag p u1 = relTag p u2) :
    u2 = u1 ∨ u2 = negVec u1 := by
  have h1 : (u1 (false, p.1) ^^ u1 (false, !p.1)) = (u2 (false, p.1) ^^ u2 (false, !p.1)) :=
    congrArg Prod.fst htag
  have h2 : (u1 (false, p.1) ^^ u1 (true, !p.2)) = (u2 (false, p.1) ^^ u2 (true, !p.2)) :=
    congrArg Prod.snd htag
  unfold tBit at hbit
  have hp0 := xor_eq_iff_pair _ _ _ _ hbit
  have hp1 := xor_eq_iff_pair _ _ _ _ h1
  have hp2 := xor_eq_iff_pair _ _ _ _ h2
  rcases hp0 with ⟨hb, htp⟩ | ⟨hb, htp⟩
  · have hfp : u2 (false, !p.1) = u1 (false, !p.1) := by
      rcases hp1 with ⟨_, h⟩ | ⟨hbad, _⟩
      · exact h
      · exact absurd (hb.symm.trans hbad) (bool_ne_not _)
    have htn : u2 (true, !p.2) = u1 (true, !p.2) := by
      rcases hp2 with ⟨_, h⟩ | ⟨hbad, _⟩
      · exact h
      · exact absurd (hb.symm.trans hbad) (bool_ne_not _)
    left
    funext ⟨a, b⟩
    cases a
    · by_cases hbp : b = p.1
      · rw [hbp]; exact hb
      · have hbn : b = !p.1 := bool_eq_not_of_ne (Ne.symm hbp)
        rw [hbn]; exact hfp
    · by_cases hbp : b = p.2
      · rw [hbp]; exact htp
      · have hbn : b = !p.2 := bool_eq_not_of_ne (Ne.symm hbp)
        rw [hbn]; exact htn
  · have hfp : u2 (false, !p.1) = !u1 (false, !p.1) := by
      rcases hp1 with ⟨hbad, _⟩ | ⟨_, h⟩
      · exact absurd (hbad.symm.trans hb) (bool_ne_not _)
      · exact h
    have htn : u2 (true, !p.2) = !u1 (true, !p.2) := by
      rcases hp2 with ⟨hbad, _⟩ | ⟨_, h⟩
      · exact absurd (hbad.symm.trans hb) (bool_ne_not _)
      · exact h
    right
    funext ⟨a, b⟩
    unfold negVec
    cases a
    · by_cases hbp : b = p.1
      · rw [hbp]; exact hb
      · have hbn : b = !p.1 := bool_eq_not_of_ne (Ne.symm hbp)
        rw [hbn]; exact hfp
    · by_cases hbp : b = p.2
      · rw [hbp]; exact htp
      · have hbn : b = !p.2 := bool_eq_not_of_ne (Ne.symm hbp)
        rw [hbn]; exact htn

lemma card_const_le_four {k : ℕ} {u v : Fin k → X → Bool} {G : Finset (Fin k)}
    (horth : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → dotStd (u c) (u d) + dotStd (v c) (v d) = 0)
    (p : X) (β : Bool) (hconst : ∀ c ∈ G, tBit (u c) p = β) :
    G.card ≤ 4 := by
  by_contra hgt
  have hlt : (Finset.univ : Finset (Bool × Bool)).card < G.card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    omega
  obtain ⟨c, hc, d, hd, hcd, htag⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ => Finset.mem_univ (relTag p (u x)))
  have hbit_cd : tBit (u c) p = tBit (u d) p := (hconst c hc).trans (hconst d hd).symm
  have hsign_cd : u d = u c ∨ u d = negVec (u c) := same_sign_of_relTag_eq hbit_cd htag
  let G1 := G.filter (fun e => u e = u c ∨ u e = negVec (u c))
  let G2 := G.filter (fun e => ¬ (u e = u c ∨ u e = negVec (u c)))
  have hG1 : G1.card ≤ 2 :=
    card_same_sign_le_two horth (u c) G1 (Finset.filter_subset _ G) (fun e he => (Finset.mem_filter.mp he).2)
  have hG2_sign : ∀ e ∈ G2, u e = flipOther p (u c) ∨ u e = negVec (flipOther p (u c)) := by
    intro e he
    have heG : e ∈ G := (Finset.mem_filter.mp he).1
    have heNot : ¬ (u e = u c ∨ u e = negVec (u c)) := (Finset.mem_filter.mp he).2
    have hec : e ≠ c := fun h => heNot (Or.inl (congrArg u h))
    have hed : e ≠ d := fun h => heNot (by rw [h]; exact hsign_cd)
    have hdot : dotStd (u e) (u c) = 0 := orth_of_same_sign horth hc hd heG hcd hec hed hsign_cd
    have hbit_ce : tBit (u c) p = tBit (u e) p := (hconst c hc).trans (hconst e heG).symm
    exact orth_unique_sign_of_const hbit_ce hdot
  have hG2 : G2.card ≤ 2 :=
    card_same_sign_le_two horth (flipOther p (u c)) G2 (Finset.filter_subset _ G) hG2_sign
  have hsum : G1.card + G2.card = G.card := by
    have hdisj : Disjoint G1 G2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).2
    have hunion : G1 ∪ G2 = G := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, G1, G2]
      by_cases h : u e = u c ∨ u e = negVec (u c) <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

lemma tBit_even_parity (w : X → Bool) :
    (tBit w (false, false) ^^ tBit w (false, true) ^^ tBit w (true, false) ^^ tBit w (true, true)) = false := by
  unfold tBit
  cases w (false, false) <;> cases w (false, true) <;> cases w (true, false) <;> cases w (true, true) <;> rfl

lemma xor_cancel_left (a1 a2 r : Bool) (h : (a1 ^^ r) = (a2 ^^ r)) : a1 = a2 := by
  cases a1 <;> cases a2 <;> cases r <;> simp_all

lemma tBit_eq_fourth (w1 w2 : X → Bool) (p0 : X)
    (h3 : ∀ p : X, p ≠ p0 → tBit w1 p = tBit w2 p) :
    tBit w1 p0 = tBit w2 p0 := by
  have hp1 := tBit_even_parity w1
  have hp2 := tBit_even_parity w2
  rcases p0 with ⟨a, b⟩
  cases a <;> cases b
  · have hft := h3 (false, true) (by decide)
    have htf := h3 (true, false) (by decide)
    have htt := h3 (true, true) (by decide)
    rw [hft, htf, htt] at hp1
    have heq := hp1.trans hp2.symm
    simp only [Bool.xor_assoc] at heq
    exact xor_cancel_left _ _ _ heq
  · have hff := h3 (false, false) (by decide)
    have htf := h3 (true, false) (by decide)
    have htt := h3 (true, true) (by decide)
    rw [hff, htf, htt] at hp1
    have heq := hp1.trans hp2.symm
    rw [Bool.xor_comm (tBit w2 (false, false)) (tBit w1 (false, true)),
        Bool.xor_comm (tBit w2 (false, false)) (tBit w2 (false, true))] at heq
    simp only [Bool.xor_assoc] at heq
    exact xor_cancel_left _ _ _ heq
  · have hff := h3 (false, false) (by decide)
    have hft := h3 (false, true) (by decide)
    have htt := h3 (true, true) (by decide)
    rw [hff, hft, htt] at hp1
    have heq := hp1.trans hp2.symm
    rw [Bool.xor_comm _ (tBit w1 (true, false)),
        Bool.xor_comm (tBit w2 (false, false) ^^ tBit w2 (false, true)) (tBit w2 (true, false))] at heq
    simp only [Bool.xor_assoc] at heq
    exact xor_cancel_left _ _ _ heq
  · have hff := h3 (false, false) (by decide)
    have hft := h3 (false, true) (by decide)
    have htf := h3 (true, false) (by decide)
    rw [hff, hft, htf] at hp1
    have heq := hp1.trans hp2.symm
    rw [Bool.xor_comm _ (tBit w1 (true, true)),
        Bool.xor_comm _ (tBit w2 (true, true))] at heq
    exact xor_cancel_left _ _ _ heq

lemma same_sign_of_tBit_eq {u1 u2 : X → Bool} (h : ∀ p : X, tBit u1 p = tBit u2 p) :
    u2 = u1 ∨ u2 = negVec u1 := by
  have hff := h (false, false)
  have hft := h (false, true)
  have htf := h (true, false)
  unfold tBit at hff hft htf
  have hp1 := xor_eq_iff_pair _ _ _ _ hff
  have hp2 := xor_eq_iff_pair _ _ _ _ hft
  have hp3 := xor_eq_iff_pair _ _ _ _ htf
  rcases hp1 with ⟨h00, h10⟩ | ⟨h00, h10⟩
  · have h11 : u2 (true, true) = u1 (true, true) := by
      rcases hp2 with ⟨_, hr⟩ | ⟨hbad, _⟩
      · exact hr
      · exact absurd (h00.symm.trans hbad) (bool_ne_not _)
    have h01 : u2 (false, true) = u1 (false, true) := by
      rcases hp3 with ⟨hl, _⟩ | ⟨_, hbad⟩
      · exact hl
      · exact absurd (h10.symm.trans hbad) (bool_ne_not _)
    left
    funext ⟨a, b⟩
    cases a <;> cases b <;> assumption
  · have h11 : u2 (true, true) = !u1 (true, true) := by
      rcases hp2 with ⟨hbad, _⟩ | ⟨_, hr⟩
      · exact absurd (hbad.symm.trans h00) (bool_ne_not _)
      · exact hr
    have h01 : u2 (false, true) = !u1 (false, true) := by
      rcases hp3 with ⟨_, hbad⟩ | ⟨hl, _⟩
      · exact absurd (hbad.symm.trans h10) (bool_ne_not _)
      · exact hl
    right
    funext ⟨a, b⟩
    unfold negVec
    cases a <;> cases b <;> assumption

lemma main_theorem (k : ℕ) (hk : k ≤ 8) (u v : Fin k → X → Bool)
    (exc : Finset (Fin k)) (hexc : exc.card ≤ 2)
    (horth_all : ∀ c ∉ exc, ∀ d ∉ exc, c ≠ d → dotStd (u c) (u d) + dotStd (v c) (v d) = 0) :
    ∃ choose : Fin k → X, Function.Injective (fun c => keyStd (u c) (choose c)) := by
  let fam : Fin k → Finset (X × Bool) := fun c => Finset.univ.image (fun p : X => keyStd (u c) p)
  have hhall : ∀ S : Finset (Fin k), S.card ≤ (S.biUnion fam).card := by
    intro S
    by_cases hSne : S.Nonempty
    · obtain ⟨c0, hc0⟩ := hSne
      let N := S.biUnion fam
      let C := Finset.univ.filter (fun p : X => ∀ c ∈ S, tBit (u c) p = tBit (u c0) p)
      have hcompl_eq : (Finset.univ : Finset (X × Bool)) \ N = C.image (fun p : X => (p, !tBit (u c0) p)) := by
        ext ⟨p, b⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, C, N, fam,
          Finset.mem_biUnion, Finset.mem_filter, keyStd]
        constructor
        · intro hnot
          refine ⟨p, ?_, ?_⟩
          · intro c hcS
            have hne : tBit (u c) p ≠ b := by
              intro heq
              exact hnot ⟨c, hcS, p, by rw [heq]⟩
            have hne0 : tBit (u c0) p ≠ b := by
              intro heq
              exact hnot ⟨c0, hc0, p, by rw [heq]⟩
            cases h1 : tBit (u c) p <;> cases h2 : tBit (u c0) p <;> cases b <;> simp_all
          · have hne0 : tBit (u c0) p ≠ b := by
              intro heq
              exact hnot ⟨c0, hc0, p, by rw [heq]⟩
            have hbeq : b = !tBit (u c0) p := bool_eq_not_of_ne hne0
            rw [hbeq]
        · rintro ⟨p', hp'C, hp'eq⟩
          rcases Prod.mk.inj hp'eq with ⟨rfl, rfl⟩
          rintro ⟨c, hcS, q, hqeq⟩
          rcases Prod.mk.inj hqeq with ⟨rfl, hbeq⟩
          have hceq : tBit (u c) q = tBit (u c0) q := hp'C c hcS
          exact bool_ne_not (tBit (u c0) q) (hceq.symm.trans hbeq)
      have hinj : Function.Injective (fun p : X => (p, !tBit (u c0) p)) := by
        intro p1 p2 h
        exact (Prod.mk.inj h).1
      have hcard_compl : ((Finset.univ : Finset (X × Bool)) \ N).card = C.card := by
        rw [hcompl_eq, Finset.card_image_of_injective C hinj]
      have hN_add_C : N.card + C.card = 8 := by
        have hsub : N ⊆ (Finset.univ : Finset (X × Bool)) := Finset.subset_univ N
        have hsdiff : ((Finset.univ : Finset (X × Bool)) \ N).card =
            (Finset.univ : Finset (X × Bool)).card - N.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have huniv8 : (Finset.univ : Finset (X × Bool)).card = 8 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
        have hNle8 : N.card ≤ 8 := by
          calc N.card ≤ (Finset.univ : Finset (X × Bool)).card := Finset.card_le_univ N
            _ = 8 := huniv8
        omega
      let G := S \ exc
      have hG_orth : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → dotStd (u c) (u d) + dotStd (v c) (v d) = 0 := by
        intro c hc d hd hcd
        exact horth_all c (Finset.mem_sdiff.mp hc).2 d (Finset.mem_sdiff.mp hd).2 hcd
      have hS_le_G : S.card ≤ G.card + 2 := by
        have hsdiff : G.card = S.card - (exc ∩ S).card := by
          dsimp only [G]
          rw [Finset.card_sdiff]
        have hint : (exc ∩ S).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans hexc
        omega
      have hSle8 : S.card ≤ 8 := by
        calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
          _ = k := by rw [Finset.card_univ, Fintype.card_fin]
          _ ≤ 8 := hk
      have hCle4 : C.card ≤ 4 := by
        calc C.card ≤ (Finset.univ : Finset X).card := Finset.card_le_univ C
          _ = 4 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
      have hC_ne_3 : C.card ≠ 3 := by
        intro hC3
        have hcompl1 : ((Finset.univ : Finset X) \ C).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C),
            Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
          omega
        obtain ⟨p0, hp0eq⟩ := Finset.card_eq_one.mp hcompl1
        have hp0_not : p0 ∉ C := by
          have hmem : p0 ∈ (Finset.univ : Finset X) \ C := by rw [hp0eq]; exact Finset.mem_singleton_self p0
          exact (Finset.mem_sdiff.mp hmem).2
        have hother : ∀ p : X, p ≠ p0 → p ∈ C := by
          intro p hpne
          by_contra hpnot
          have hmem : p ∈ (Finset.univ : Finset X) \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnot⟩
          rw [hp0eq, Finset.mem_singleton] at hmem
          exact hpne hmem
        have hp0_in : p0 ∈ C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ p0, ?_⟩
          intro c hcS
          exact tBit_eq_fourth (u c) (u c0) p0 (fun p hpne => (Finset.mem_filter.mp (hother p hpne)).2 c hcS)
        exact hp0_not hp0_in
      change S.card ≤ N.card
      by_cases hC0 : C.card = 0
      · omega
      · by_cases hC4 : C.card = 4
        · have hCuniv : C = Finset.univ := Finset.eq_univ_of_card C (by
            rw [Fintype.card_prod, Fintype.card_bool]; exact hC4)
          have hG_sign : ∀ c ∈ G, u c = u c0 ∨ u c = negVec (u c0) := by
            intro c hcG
            have hcS : c ∈ S := (Finset.mem_sdiff.mp hcG).1
            have hall_t : ∀ p : X, tBit (u c0) p = tBit (u c) p := by
              intro p
              have hpC : p ∈ C := by rw [hCuniv]; exact Finset.mem_univ p
              exact ((Finset.mem_filter.mp hpC).2 c hcS).symm
            exact same_sign_of_tBit_eq hall_t
          have hG_le2 : G.card ≤ 2 := card_same_sign_le_two hG_orth (u c0) G (Finset.Subset.refl G) hG_sign
          omega
        · have hC_pos : 0 < C.card := by omega
          obtain ⟨p, hpC⟩ := Finset.card_pos.mp hC_pos
          have hG_const : ∀ c ∈ G, tBit (u c) p = tBit (u c0) p := by
            intro c hcG
            exact (Finset.mem_filter.mp hpC).2 c (Finset.mem_sdiff.mp hcG).1
          have hG_le4 : G.card ≤ 4 := card_const_le_four hG_orth p (tBit (u c0) p) hG_const
          omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' fam).mp hhall
  refine ⟨fun c => (f c).1, ?_⟩
  have hkey_eq : ∀ c : Fin k, keyStd (u c) (f c).1 = f c := by
    intro c
    have hm := hfmem c
    simp only [fam, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨p, hp⟩
    have hp1 : (f c).1 = p := by rw [← hp]; rfl
    rw [hp1, hp]
  intro c1 c2 heq
  dsimp only at heq
  rw [hkey_eq c1, hkey_eq c2] at heq
  exact hfinj heq

end PEqualNP.Outside.L_lib_2069

theorem PEqualNP.Outside.L_lib_2069 : (
  ∀ k : Nat, k ≤ 8 →
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  let X := Bool × Bool
  let key := fun (u : X → Bool) (p : X) => (p, u (false,p.1) ^^ u (true,p.2))
  let dot := fun (u w : X → Bool) =>
    ∑ a : X, (if u a = w a then (1 : ℤ) else -1)
  ∀ u v : Fin k → X → Bool, ∀ exc : Finset (Fin k), exc.card ≤ 2 →
   (∀ c ∉ exc, ∀ d ∉ exc, c ≠ d → dot (u c) (u d) + dot (v c) (v d) = 0) →
   ∃ choose : Fin k → X, Function.Injective (fun c => key (u c) (choose c))
  ) := by
  intro k hk X key dot u v exc hexc horth
  have hdot : ∀ u1 w1 : Bool × Bool → Bool,
      dot u1 w1 = PEqualNP.Outside.L_lib_2069.dotStd u1 w1 := by
    intro u1 w1
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : u1 a = w1 a <;> simp [h]
  have horth' : ∀ c ∉ exc, ∀ d ∉ exc, c ≠ d →
      PEqualNP.Outside.L_lib_2069.dotStd (u c) (u d) +
      PEqualNP.Outside.L_lib_2069.dotStd (v c) (v d) = 0 := by
    intro c hc d hd hcd
    rw [← hdot, ← hdot]
    exact horth c hc d hd hcd
  exact PEqualNP.Outside.L_lib_2069.main_theorem k hk u v exc hexc horth'
