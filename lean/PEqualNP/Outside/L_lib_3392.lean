import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3392_aux

variable {m : ℕ}

abbrev W (m : ℕ) := Fin (2*m) ≃ Fin m × Bool
abbrev Perm := Equiv.Perm (Fin 3)

def mate (w : W m) (i : Fin (2*m)) : Fin (2*m) :=
  w.symm ((w i).1, !(w i).2)

theorem mate_val (w : W m) (i : Fin (2*m)) : w (mate w i) = ((w i).1, !(w i).2) := by
  simp [mate]

theorem mate_inv (w : W m) (i : Fin (2*m)) : mate w (mate w i) = i := by
  apply w.injective
  simp [mate_val]

def next (i j : Fin (2*m)) := i.val+1 = j.val

def proper (w : W m) (c : Fin (2*m) → Fin 3) :=
  ∀ i j, next i j → c i ≠ c j ∧ c (mate w i) ≠ c (mate w j)

abbrev Paintings (w : W m) := {c // proper w c}

def twist {w : W m} (c : Paintings w) : Paintings w :=
  ⟨fun i => c.val (mate w i),fun i j h => ⟨(c.property i j h).2,by simpa [mate_inv] using (c.property i j h).1⟩⟩

theorem twist_inv {w : W m} (c : Paintings w) : twist (twist c) = c := by
  apply Subtype.ext
  funext i
  change c.val (mate w (mate w i)) = c.val i
  rw [mate_inv]

def paintBy {w : W m} (s : Perm) (c : Paintings w) : Paintings w :=
  ⟨fun i => s (c.val i),fun i j h =>
    ⟨fun hg => (c.property i j h).1 (s.injective hg),fun hg => (c.property i j h).2 (s.injective hg)⟩⟩

theorem twist_paint {w : W m} (s : Perm) (c : Paintings w) :
    twist (paintBy s c) = paintBy s (twist c) := rfl

theorem paint_trans {w : W m} (s t : Perm) (c : Paintings w) :
    paintBy t (paintBy s c) = paintBy (s.trans t) c := rfl

theorem paint_inj {w : W m} (s : Perm) : Function.Injective (paintBy (w := w) s) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact s.injective (congrArg (fun c : Paintings w => c.val i) h)

def first (h : 0 < m) : Fin (2*m) := ⟨0,by omega⟩
def second (h : 0 < m) : Fin (2*m) := ⟨1,by omega⟩

theorem first_ne_second {w : W m} (h : 0 < m) (c : Paintings w) :
    c.val (first h) ≠ c.val (second h) :=
  (c.property (first h) (second h) rfl).1

theorem all_perms : ∀ a b : Fin 3, a ≠ b → ∃ s : Perm, s 0 = a ∧ s 1 = b := by
  decide +kernel

theorem determined_perm : ∀ s t : Perm, s 0 = t 0 → s 1 = t 1 → s = t := by
  decide +kernel

noncomputable def label {w : W m} (h : 0 < m) (c : Paintings w) : Perm :=
  (all_perms _ _ (first_ne_second h c)).choose

theorem label_first {w : W m} (h : 0 < m) (c : Paintings w) :
    label h c 0 = c.val (first h) :=
  (all_perms _ _ (first_ne_second h c)).choose_spec.1

theorem label_second {w : W m} (h : 0 < m) (c : Paintings w) :
    label h c 1 = c.val (second h) :=
  (all_perms _ _ (first_ne_second h c)).choose_spec.2

abbrev Normal (w : W m) (h : 0 < m) :=
  {c : Paintings w // c.val (first h) = 0 ∧ c.val (second h) = 1}

noncomputable def normalize {w : W m} (h : 0 < m) (c : Paintings w) : Normal w h :=
  ⟨paintBy (label h c).symm c,by
    constructor
    · change (label h c).symm (c.val (first h)) = 0
      rw [← label_first h c,Equiv.symm_apply_apply]
    · change (label h c).symm (c.val (second h)) = 1
      rw [← label_second h c,Equiv.symm_apply_apply]⟩

theorem label_paint {w : W m} (h : 0 < m) (c : Paintings w) (s : Perm) :
    label h (paintBy s c) = (label h c).trans s := by
  apply determined_perm
  · rw [label_first]
    change s (c.val (first h)) = s (label h c 0)
    rw [label_first]
  · rw [label_second]
    change s (c.val (second h)) = s (label h c 1)
    rw [label_second]

theorem norm_paint {w : W m} (h : 0 < m) (c : Paintings w) (s : Perm) :
    normalize h (paintBy s c) = normalize h c := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change (label h (paintBy s c)).symm (s (c.val i)) = (label h c).symm (c.val i)
  rw [label_paint]
  simp

theorem label_norm {w : W m} (h : 0 < m) (c : Normal w h) :
    label h c.val = Equiv.refl (Fin 3) := by
  apply determined_perm
  · exact (label_first ..).trans c.property.1
  · exact (label_second ..).trans c.property.2

theorem norm_norm {w : W m} (h : 0 < m) (c : Normal w h) : normalize h c.val = c := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change (label h c.val).symm (c.val.val i) = c.val.val i
  rw [label_norm]
  rfl

theorem reassemble {w : W m} (h : 0 < m) (c : Paintings w) :
    paintBy (label h c) (normalize h c).val = c := by
  apply Subtype.ext
  funext i
  exact (label h c).apply_symm_apply (c.val i)

noncomputable def coords (w : W m) (h : 0 < m) : Normal w h × Perm ≃ Paintings w :=
  ⟨fun a => paintBy a.2 a.1.val, fun c => (normalize h c,label h c),by
    rintro ⟨c,s⟩
    apply Prod.ext
    · exact (norm_paint h c.val s).trans (norm_norm h c)
    · change label h (paintBy s c.val) = s
      rw [label_paint,label_norm,Equiv.refl_trans],
    reassemble h⟩

noncomputable def turn {w : W m} (h : 0 < m) (z : Normal w h) := normalize h (twist z.val)

theorem turn_inv {w : W m} (h : 0 < m) (z : Normal w h) : turn h (turn h z) = z := by
  have he := congrArg (fun c : Paintings w => normalize h (twist c)) (reassemble h (twist z.val))
  rw [twist_inv,twist_paint,norm_paint,norm_norm] at he
  exact he

def same {w : W m} (c : Paintings w) := twist c = c

def opposite {w : W m} (c : Paintings w) := ∀ i, c.val (mate w i) = -(c.val i)

def norm_same {w : W m} {h : 0 < m} (z : Normal w h) := same z.val

def norm_opp {w : W m} {h : 0 < m} (z : Normal w h) := turn h z = z ∧ ¬ same z.val

theorem same_fixed {w : W m} {h : 0 < m} {z : Normal w h} (hz : norm_same z) :
    turn h z = z := by
  change twist z.val = z.val at hz
  rw [turn,hz,norm_norm]

theorem count_inv {A : Type} [Finite A] (f : A → A) (hf : Function.Involutive f) :
    ∃ k : ℕ, Nat.card A = Nat.card {a // f a = a} + 2*k := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let L : Finset A := Finset.univ.filter (fun a => e a < e (f a))
  let G : Finset A := Finset.univ.filter (fun a => e (f a) < e a)
  let S : Finset A := Finset.univ.filter (fun a => f a = a)
  have hLG : L.card = G.card := by
    apply Finset.card_bij (fun a _ => f a)
    · intro a ha
      simpa [L,G,hf a] using ha
    · intro a _ b _ he
      exact hf.injective he
    · intro b hb
      exact ⟨f b,by simpa [L,G,hf b] using hb,hf b⟩
  have hD : Disjoint L G := Finset.disjoint_left.mpr (by
    intro a ha hb
    simp only [L,G,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb
    exact (not_lt_of_gt ha) hb)
  have hDS : Disjoint S (L ∪ G) := Finset.disjoint_left.mpr (by
    intro a ha hb
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    simpa [L,G,ha] using hb)
  have hU : S ∪ (L ∪ G) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    rcases lt_trichotomy (e a) (e (f a)) with h | h | h
    · simp [L,h]
    · simp [S,(e.injective h).symm]
    · simp [G,h]
  have hC : S.card + (L.card+G.card) = Fintype.card A := by
    rw [← Finset.card_union_of_disjoint hD,← Finset.card_union_of_disjoint hDS,hU,Finset.card_univ]
  have hS : Nat.card {a // f a = a} = S.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  refine ⟨L.card,?_⟩
  rw [hS,Nat.card_eq_fintype_card,← hC,← hLG]
  omega

theorem fixed_count {w : W m} (h : 0 < m) :
    Nat.card {z : Normal w h // turn h z = z} =
      Nat.card {z : Normal w h // norm_same z} + Nat.card {z : Normal w h // norm_opp z} := by
  classical
  let F := {z : Normal w h // turn h z = z}
  let e₁ : {z : F // norm_same z.val} ≃ {z : Normal w h // norm_same z} :=
    ⟨fun z => ⟨z.val.val,z.property⟩,fun z => ⟨⟨z.val,same_fixed z.property⟩,z.property⟩,fun _ => rfl,fun _ => rfl⟩
  let e₂ : {z : F // ¬ norm_same z.val} ≃ {z : Normal w h // norm_opp z} :=
    ⟨fun z => ⟨z.val.val,z.val.property,z.property⟩,fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  change Nat.card F = _
  rw [← Nat.card_congr (Equiv.sumCompl (fun z : F => norm_same z.val)),Nat.card_sum,Nat.card_congr e₁,Nat.card_congr e₂]

def pairProper (w : W m) (c : Fin m → Fin 3) :=
  ∀ i j, next i j → c (w i).1 ≠ c (w j).1

def byPair (w : W m) (c : {k // pairProper w k}) : Paintings w :=
  ⟨fun i => c.val (w i).1,fun i j h => ⟨c.property i j h,by simpa [mate_val] using c.property i j h⟩⟩

theorem same_spec {w : W m} {c : Paintings w} :
    same c ↔ ∀ i, c.val (mate w i) = c.val i := by
  constructor
  · intro h i
    exact congrArg (fun z : Paintings w => z.val i) h
  · intro h
    exact Subtype.ext (funext h)

theorem of_pair {w : W m} (c : Paintings w) (hc : same c) (i : Fin (2*m)) :
    c.val (w.symm ((w i).1,false)) = c.val i := by
  obtain ⟨⟨v,b⟩,rfl⟩ := w.symm.surjective i
  cases b
  · simp
  · simpa [mate] using (same_spec.mp hc (w.symm (v,true)))

def pairEquiv (w : W m) : {c // pairProper w c} ≃ {c : Paintings w // same c} := by
  refine ⟨fun c => ⟨byPair w c,same_spec.mpr (by intro; simp [byPair,mate_val])⟩,
    fun c => ⟨fun v => c.val.val (w.symm (v,false)),?_⟩,?_,?_⟩
  · intro i j h
    change c.val.val (w.symm ((w i).1,false)) ≠ c.val.val (w.symm ((w j).1,false))
    rw [of_pair c.val c.property,of_pair c.val c.property]
    exact (c.val.property i j h).1
  · intro c
    apply Subtype.ext
    funext v
    simp [byPair]
  · intro c
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact of_pair c.val c.property i

theorem card_perm_three : Nat.card Perm = 6 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

theorem paint_count (w : W m) (h : 0 < m) : Nat.card (Paintings w) = 6*Nat.card (Normal w h) := by
  rw [← Nat.card_congr (coords w h),Nat.card_prod,card_perm_three,Nat.mul_comm]

theorem pair_count (w : W m) (h : 0 < m) :
    Nat.card {c // pairProper w c} = 6*Nat.card {z : Normal w h // norm_same z} := by
  have hs : ∀ a : Normal w h × Perm, norm_same a.1 ↔ same (coords w h a) := by
    rintro ⟨z,s⟩
    change twist z.val = z.val ↔ twist (paintBy s z.val) = paintBy s z.val
    rw [twist_paint]
    exact ⟨fun h' => congrArg (paintBy s) h',fun h' => paint_inj s h'⟩
  rw [Nat.card_congr (pairEquiv w),← Nat.card_congr (Equiv.subtypeEquiv (coords w h) hs),
    Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd,Nat.card_prod,card_perm_three,Nat.mul_comm]

def negPerm : Perm :=
  ⟨Neg.neg,Neg.neg,(show ∀ i : Fin 3, -(-i) = i by decide +kernel),
    (show ∀ i : Fin 3, -(-i) = i by decide +kernel)⟩

abbrev conj (s t : Perm) := ∀ u : Fin 3, s (t u) = -(s u)

theorem equiv_conj (s t : Perm) : conj s t ↔ t.trans s = s.trans negPerm := by
  constructor
  · intro h
    exact Equiv.ext h
  · intro h x
    exact congrArg (fun e : Perm => e x) h

theorem conj_card : ∀ t : Perm, (∀ u : Fin 3, t (t u) = u) → t ≠ Equiv.refl (Fin 3) →
    (Finset.univ.filter (fun s : Perm => conj s t)).card = 2 := by
  decide +kernel

theorem refl_conj_no (s : Perm) : ¬ conj s (Equiv.refl (Fin 3)) := by
  intro h
  have h' := h (s.symm 1)
  change s (s.symm 1) = -s (s.symm 1) at h'
  rw [s.apply_symm_apply] at h'
  exact (show (1 : Fin 3) ≠ -1 by decide) h'

noncomputable def permAt {w : W m} {h : 0 < m} (z : Normal w h) : Perm :=
  label h (twist z.val)

theorem fixed_twist {w : W m} {h : 0 < m} {z : Normal w h} (hz : turn h z = z) :
    twist z.val = paintBy (permAt z) z.val := by
  have ht := reassemble h (twist z.val)
  change paintBy (permAt z) (turn h z).val = twist z.val at ht
  rw [hz] at ht
  exact ht.symm

theorem normal_paint_inj {w : W m} {h : 0 < m} (z : Normal w h) :
    Function.Injective (fun s : Perm => paintBy s z.val) := by
  intro s t he
  apply determined_perm
  · simpa only [paintBy,z.property.1] using congrArg (fun c : Paintings w => c.val (first h)) he
  · simpa only [paintBy,z.property.2] using congrArg (fun c : Paintings w => c.val (second h)) he

theorem permAt_add {w : W m} {h : 0 < m} {z : Normal w h} (hz : turn h z = z) :
    (∀ u : Fin 3, permAt z (permAt z u) = u) ∧
      (permAt z = Equiv.refl (Fin 3) ↔ norm_same z) := by
  have ht := fixed_twist hz
  have hf : (permAt z).trans (permAt z) = Equiv.refl (Fin 3) := by
    apply normal_paint_inj z
    change paintBy ((permAt z).trans (permAt z)) z.val = z.val
    rw [← paint_trans,← ht,← twist_paint,← ht,twist_inv]
  refine ⟨fun u => congrArg (fun s : Perm => s u) hf,?_⟩
  change permAt z = Equiv.refl (Fin 3) ↔ twist z.val = z.val
  rw [ht]
  exact ⟨fun h' => congrArg (fun s : Perm => paintBy s z.val) h',fun h' => normal_paint_inj z h'⟩

theorem opp_iff {w : W m} {h : 0 < m} (z : Normal w h) (s : Perm) :
    opposite (paintBy s z.val) ↔ turn h z = z ∧ conj s (permAt z) := by
  have he : opposite (paintBy s z.val) ↔
      twist (paintBy s z.val) = paintBy negPerm (paintBy s z.val) := by
    exact ⟨fun h' => Subtype.ext (funext h'),fun h' i => congrArg (fun c : Paintings w => c.val i) h'⟩
  rw [he,twist_paint]
  have next {hf : turn h z = z} :
      paintBy s (twist z.val) = paintBy negPerm (paintBy s z.val) ↔ conj s (permAt z) := by
    rw [fixed_twist hf,paint_trans,paint_trans, equiv_conj]
    exact ⟨fun h' => normal_paint_inj z h',fun h' => congrArg (fun p : Perm => paintBy p z.val) h'⟩
  constructor
  · intro hh
    have hh' := congrArg (normalize h) hh
    rw [norm_paint,norm_paint,norm_paint,norm_norm] at hh'
    exact ⟨hh',(next (hf := hh')).mp hh⟩
  · rintro ⟨hf,hc⟩
    exact (@next hf).mpr hc

theorem opp_count (w : W m) (h : 0 < m) :
    Nat.card {c : Paintings w // opposite c} = 2*Nat.card {z : Normal w h // norm_opp z} := by
  classical
  let N := Normal w h
  let R (z : N) (s : Perm) := opposite (paintBy s z.val)
  have hR (z : N) : Nat.card {s // R z s} = if norm_opp z then 2 else 0 := by
    by_cases hf : turn h z = z
    · have he : Nat.card {s // R z s} = Nat.card {s : Perm // conj s (permAt z)} :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun s => (opp_iff z s).trans (and_iff_right hf)))
      by_cases hs : norm_same z
      · rw [if_neg (fun h' => h'.2 hs),he,(permAt_add hf).2.mpr hs]
        haveI : IsEmpty {s : Perm // conj s (Equiv.refl (Fin 3))} :=
          ⟨fun s => refl_conj_no s.val s.property⟩
        exact Nat.card_of_isEmpty
      · have hc := conj_card (permAt z) (permAt_add hf).1 (fun h' => hs ((permAt_add hf).2.mp h'))
        rw [if_pos ⟨hf,hs⟩,he,Nat.card_eq_fintype_card,Fintype.card_subtype]
        convert hc using 2
    · haveI : IsEmpty {s // R z s} := ⟨fun s => hf ((opp_iff z s.val).mp s.property).1⟩
      rw [if_neg (fun h' => hf h'.1)]
      exact Nat.card_of_isEmpty
  rw [← Nat.card_congr (Equiv.subtypeEquiv (coords w h) (fun _ => Iff.rfl))]
  change Nat.card {a : N × Perm // R a.1 a.2} = _
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype R),Nat.card_sigma]
  simp only [hR,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]
  apply congrArg Finset.card
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem orbit_eq (w : W m) (h : 0 < m) :
    (∃ f : ℕ, Nat.card (Paintings w) = Nat.card {c // pairProper w c} +
      3*Nat.card {c : Paintings w // opposite c} + 12*f) ∧
    Nat.card {c // pairProper w c} % 6 = 0 := by
  obtain ⟨f,hf⟩ := count_inv (turn (w := w) h) (turn_inv h)
  rw [fixed_count h] at hf
  refine ⟨⟨f,?_⟩,?_⟩
  · rw [paint_count w h,pair_count w h,opp_count w h,hf]
    ring
  · rw [pair_count w h]; omega

def edge (w : W m) (u v : Fin m) :=
  ∃ i j, next i j ∧ (w i).1 = u ∧ (w j).1 = v

def independent (w : W m) (Z : Finset (Fin m)) :=
  ∀ u ∈ Z, ∀ v ∈ Z, ¬ edge w u v

def signed (w : W m) (Z : Finset (Fin m)) (b : Fin m → Bool) :=
  ∀ i j, next i j → (w i).1 ∉ Z → (w j).1 ∉ Z →
      xor (b (w i).1) (w i).2 ≠ xor (b (w j).1) (w j).2

def allowed (w : W m) (Z : Finset (Fin m)) := independent w Z ∧ ∃ b, signed w Z b

abbrev Solutions (w : W m) (Z : Finset (Fin m)) :=
  {b : Fin m → Bool // independent w Z ∧ signed w Z b ∧ ∀ u ∈ Z, b u = false}

def tint (b : Bool) : Fin 3 := if b then 1 else 2
def untint (a : Fin 3) : Bool := a == 1

theorem tint_ne : ∀ b, tint b ≠ 0 := by decide +kernel
theorem tint_inj : Function.Injective tint := by decide +kernel
theorem tint_flip : ∀ a b, tint (xor a (!b)) = -(tint (xor a b)) := by decide +kernel
theorem tint_untint : ∀ a : Fin 3, a ≠ 0 → tint (untint a) = a := by decide +kernel
theorem neg_inj : Function.Injective (Neg.neg : Fin 3 → Fin 3) := negPerm.injective

def fill (w : W m) (Z : Finset (Fin m)) (b : Fin m → Bool) (i : Fin (2*m)) : Fin 3 :=
  if (w i).1 ∈ Z then 0 else tint (xor (b (w i).1) (w i).2)

theorem fill_opp (w : W m) (Z : Finset (Fin m)) (b : Fin m → Bool) (i : Fin (2*m)) :
    fill w Z b (mate w i) = -(fill w Z b i) := by
  simp only [fill,mate_val]
  by_cases h : (w i).1 ∈ Z
  · simp [h]
  · simpa only [h,ite_false] using tint_flip (b (w i).1) (w i).2

theorem fill_rules (w : W m) (Z : Finset (Fin m)) {b : Fin m → Bool} :
    proper w (fill w Z b) ↔ independent w Z ∧ signed w Z b := by
  constructor
  · intro hp
    refine ⟨fun u hu v hv ⟨i,j,h,hi,hj⟩ => ?_,fun i j h hi hj => ?_⟩
    · exact (hp i j h).1 (by simp [fill,hi,hj,hu,hv])
    · intro heq
      exact (hp i j h).1 (by simp [fill,hi,hj,heq])
  · rintro ⟨hind,hs⟩ i j h
    suffices hd : fill w Z b i ≠ fill w Z b j from
      ⟨hd,by simpa only [fill_opp] using fun he => hd (neg_inj he)⟩
    by_cases hi : (w i).1 ∈ Z <;> by_cases hj : (w j).1 ∈ Z
    · exact (hind _ hi _ hj ⟨i,j,h,rfl,rfl⟩).elim
    · simpa [fill,hi,hj] using (tint_ne (xor (b (w j).1) (w j).2)).symm
    · simp [fill,hi,hj,tint_ne]
    · exact fun hg => hs i j h hi hj (tint_inj (by simpa [fill,hi,hj] using hg))

def base (w : W m) (v : Fin m) := w.symm (v,false)

theorem at_base (w : W m) (Z : Finset (Fin m)) (b : Fin m → Bool) (v : Fin m) :
    fill w Z b (base w v) = if v ∈ Z then 0 else tint (b v) := by
  simp [fill,base]

def paintSol (w : W m) (x : Σ Z : Finset (Fin m), Solutions w Z) :
    {c : Paintings w // opposite c} :=
  ⟨⟨fill w x.1 x.2.val,(fill_rules w x.1).mpr ⟨x.2.property.1,x.2.property.2.1⟩⟩,
    fill_opp w x.1 x.2.val⟩

theorem sol_inj (w : W m) : Function.Injective (paintSol w) := by
  rintro ⟨Z,b⟩ ⟨Y,c⟩ h
  have he (v : Fin m) : (if v ∈ Z then 0 else tint (b.val v)) =
      (if v ∈ Y then 0 else tint (c.val v)) := by
    rw [← at_base w Z b.val v,← at_base w Y c.val v]
    exact congrArg (fun x : {c : Paintings w // opposite c} => x.val.val (base w v)) h
  have hZ : Z = Y := by
    ext v
    have hv := he v
    by_cases hz : v ∈ Z <;> by_cases hy : v ∈ Y
    · simp [hz,hy]
    · exact (tint_ne (c.val v) (by simpa [hz,hy] using hv.symm)).elim
    · exact (tint_ne (b.val v) (by simpa [hz,hy] using hv)).elim
    · simp [hz,hy]
  subst Y
  have hb : b = c := by
    apply Subtype.ext
    funext v
    by_cases hz : v ∈ Z
    · exact (b.property.2.2 v hz).trans (c.property.2.2 v hz).symm
    · exact tint_inj (by simpa [hz] using he v)
  subst c
  rfl

theorem sol_surj (w : W m) : Function.Surjective (paintSol w) := by
  classical
  intro c
  let Z := Finset.univ.filter (fun v => c.val.val (base w v) = 0)
  let b (v : Fin m) := untint (c.val.val (base w v))
  have hb (v : Fin m) : fill w Z b (base w v) = c.val.val (base w v) := by
    rw [at_base]
    by_cases he : c.val.val (base w v) = 0
    · simp [Z,he]
    · simp [Z,he,b,tint_untint]
  have he (i : Fin (2*m)) : fill w Z b i = c.val.val i := by
    obtain ⟨⟨v,d⟩,rfl⟩ := w.symm.surjective i
    cases d
    · exact hb v
    · have hm : mate w (base w v) = w.symm (v,true) := by simp [mate,base]
      rw [← hm,fill_opp,hb,c.property (base w v)]
  have hp : proper w (fill w Z b) := by
    rw [funext he]
    exact c.val.property
  have rules := (fill_rules w Z).mp hp
  have hz (v : Fin m) (hv : v ∈ Z) : b v = false := by
    have hx : c.val.val (base w v) = 0 := by simpa [Z] using hv
    simp [b,hx,untint]
  exact ⟨⟨Z,b,rules.1,rules.2,hz⟩,Subtype.ext (Subtype.ext (funext he))⟩

noncomputable def live {m : ℕ} (Z : Finset (Fin m)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ \ Z

def activeRel (w : W m) (Z : Finset (Fin m)) (a b : Fin m) :=
  a ∉ Z ∧ b ∉ Z ∧ edge w a b

abbrev joined (w : W m) (Z : Finset (Fin m)) := Relation.EqvGen (activeRel w Z)

noncomputable def region (w : W m) (Z : Finset (Fin m)) (u : Fin m) : Finset (Fin m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (live Z).filter (fun v => joined w Z u v)

noncomputable def regions (w : W m) (Z : Finset (Fin m)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (live Z).image (region w Z)

noncomputable def comp (w : W m) (Z : Finset (Fin m)) := (regions w Z).card

abbrev Alive (Z : Finset (Fin m)) := {u : Fin m // u ∉ Z}

def components (w : W m) (Z : Finset (Fin m)) : Setoid (Alive Z) where
  r u v := joined w Z u.val v.val
  iseqv := ⟨fun _ => .refl _,fun h => .symm _ _ h,fun h h' => .trans _ _ _ h h'⟩

abbrev Classes (w : W m) (Z : Finset (Fin m)) := Quotient (components w Z)

def cl (w : W m) (Z : Finset (Fin m)) (u : Alive Z) : Classes w Z :=
  Quotient.mk (components w Z) u

theorem live_mem {Z : Finset (Fin m)} {v : Fin m} : v ∈ live Z ↔ v ∉ Z := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp [live]

theorem region_same (w : W m) (Z : Finset (Fin m)) {u v : Fin m} (h : joined w Z u v) :
    region w Z u = region w Z v := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ext a
  simp only [region,Finset.mem_filter]
  exact and_congr_right (fun _ => ⟨fun h' => .trans _ _ _ (.symm _ _ h) h',fun h' => .trans _ _ _ h h'⟩)

noncomputable def toRegion (w : W m) (Z : Finset (Fin m)) : Classes w Z → ↥(regions w Z) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Quotient.lift (fun u : Alive Z => ⟨region w Z u.val,Finset.mem_image.mpr ⟨u.val,live_mem.mpr u.property,rfl⟩⟩)
    (fun _ _ h => Subtype.ext (region_same w Z h))

theorem class_cards (w : W m) (Z : Finset (Fin m)) : Nat.card (Classes w Z) = comp w Z := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hi : Function.Injective (toRegion w Z) := by
    intro a b
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective b
    intro he
    have h' : region w Z u.val = region w Z v.val := congrArg Subtype.val he
    have hm : v.val ∈ region w Z v.val :=
      Finset.mem_filter.mpr ⟨live_mem.mpr v.property,.refl _⟩
    rw [← h'] at hm
    exact Quotient.sound (Finset.mem_filter.mp hm).2
  have hs : Function.Surjective (toRegion w Z) := by
    intro a
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp a.property
    exact ⟨cl w Z ⟨u,live_mem.mp hu⟩,Subtype.ext he⟩
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem xor_clause : ∀ a b c d x y : Bool, xor a x ≠ xor b y →
    (xor c x ≠ xor d y ↔ xor c a = xor d b) := by
  decide +kernel

theorem xor_cancel_tail : ∀ a b : Bool, xor (xor a b) b = a := by
  decide +kernel

theorem diff_eq (w : W m) (Z : Finset (Fin m)) (b c : Solutions w Z) {u v : Fin m}
    (h : joined w Z u v) : xor (b.val u) (c.val u) = xor (b.val v) (c.val v) := by
  induction h with
  | rel a b' h =>
    obtain ⟨ha,hb,i,j,hij,hi,hj⟩ := h
    have h₁ := b.property.2.1 i j hij (by simpa [hi] using ha) (by simpa [hj] using hb)
    have h₂ := c.property.2.1 i j hij (by simpa [hi] using ha) (by simpa [hj] using hb)
    have hh := (xor_clause _ _ _ _ _ _ h₂).mp h₁
    simpa [hi,hj] using hh
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def labelClass (w : W m) (Z : Finset (Fin m)) (b c : Solutions w Z) : Classes w Z → Bool :=
  Quotient.lift (fun u : Alive Z => xor (b.val u) (c.val u))
    (fun _ _ h => diff_eq w Z b c h)

noncomputable def shift (w : W m) (Z : Finset (Fin m)) (b : Solutions w Z)
    (f : Classes w Z → Bool) : Fin m → Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  fun u => if hu : u ∉ Z then xor (f (cl w Z ⟨u,hu⟩)) (b.val u) else false

theorem shift_out (w : W m) (Z : Finset (Fin m)) (b : Solutions w Z)
    (f : Classes w Z → Bool) {u : Fin m} (hu : u ∉ Z) :
    shift w Z b f u = xor (f (cl w Z ⟨u,hu⟩)) (b.val u) := by simp [shift,hu]

theorem shift_sol (w : W m) (Z : Finset (Fin m)) (b : Solutions w Z)
    (f : Classes w Z → Bool) :
    independent w Z ∧ signed w Z (shift w Z b f) ∧ ∀ u ∈ Z, shift w Z b f u = false := by
  refine ⟨b.property.1,?_,fun u hu => by simp [shift,hu]⟩
  intro i j h hi hj
  have he : cl w Z ⟨(w i).1,hi⟩ = cl w Z ⟨(w j).1,hj⟩ :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨hi,hj,i,j,h,rfl,rfl⟩)
  apply (xor_clause _ _ _ _ _ _ (b.property.2.1 i j h hi hj)).mpr
  rw [shift_out w Z b f hi,shift_out w Z b f hj,xor_cancel_tail,xor_cancel_tail,he]

noncomputable def solutionEq (w : W m) (Z : Finset (Fin m)) (b : Solutions w Z) :
    Solutions w Z ≃ (Classes w Z → Bool) :=
  ⟨fun c => labelClass w Z c b,fun f => ⟨shift w Z b f,shift_sol w Z b f⟩,by
    intro c
    apply Subtype.ext
    funext u
    by_cases hu : u ∉ Z
    · change shift w Z b (labelClass w Z c b) u = c.val u
      rw [shift_out w Z b _ hu]
      exact xor_cancel_tail _ _
    · have he : u ∈ Z := not_not.mp hu
      simp [shift,hu,c.property.2.2 u he],
    by
      intro f
      funext v
      obtain ⟨u,rfl⟩ := Quotient.mk_surjective v
      change xor (shift w Z b f u.val) (b.val u.val) = f (cl w Z u)
      rw [shift_out _ _ _ _ u.property,xor_cancel_tail]⟩

theorem solutions_card (w : W m) (Z : Finset (Fin m)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Nat.card (Solutions w Z) = if allowed w Z then 2^comp w Z else 0 := by
  classical
  by_cases h : allowed w Z
  · rw [if_pos h]
    obtain ⟨hind,a,ha⟩ := h
    let b (v : Fin m) := if v ∈ Z then false else a v
    have hb : signed w Z b := by
      intro i j hp hi hj
      simpa [b,hi,hj] using ha i j hp hi hj
    let b' : Solutions w Z := ⟨b,hind,hb,fun v hv => by simp [b,hv]⟩
    rw [Nat.card_congr (solutionEq w Z b'),Nat.card_fun,class_cards]
    simp [Nat.card_eq_fintype_card]
  · rw [if_neg h]
    haveI : IsEmpty (Solutions w Z) := ⟨fun b => h ⟨b.property.1,b.val,b.property.2.1⟩⟩
    exact Nat.card_of_isEmpty

theorem comp_pos (w : W m) (h : 0 < m) (Z : Finset (Fin m)) (hz : allowed w Z) :
    0 < comp w Z := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hn : ∃ u : Fin m, u ∉ Z := by
    by_contra! hZ
    exact hz.1 _ (hZ _) _ (hZ _) ⟨first h,second h,rfl,rfl,rfl⟩
  obtain ⟨v,hv⟩ := hn
  exact Finset.card_pos.mpr ⟨region w Z v,Finset.mem_image.mpr ⟨v,live_mem.mpr hv,rfl⟩⟩

theorem double_entry (w : W m) (h : 0 < m) (Z : Finset (Fin m)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (if allowed w Z then 2^comp w Z else 0) =
      2*(if allowed w Z then 2^(comp w Z-1) else 0) := by
  classical
  by_cases ha : allowed w Z
  · rw [if_pos ha,if_pos ha]
    have hp := comp_pos w h Z ha
    conv_lhs => rw [show comp w Z = (comp w Z-1)+1 by omega,pow_succ,mul_comm]
  · simp [ha]

theorem parity_entry (w : W m) (h : 0 < m) (Z : Finset (Fin m)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (if allowed w Z then 2^(comp w Z-1) else 0) ≡
      (if allowed w Z ∧ comp w Z = 1 then 1 else 0) [MOD 2] := by
  classical
  by_cases hc : comp w Z = 1
  · by_cases ha : allowed w Z <;> simp [hc,ha,Nat.ModEq]
  by_cases ha : allowed w Z
  · have hp := comp_pos w h Z ha
    simp only [if_pos ha,hc,and_false,ite_false]
    have hp' : 0 < comp w Z-1 := by omega
    change (2 : ℕ) ^ (comp w Z-1) % 2 = 0
    rw [show comp w Z-1 = (comp w Z-2)+1 by omega,pow_succ,mul_comm,Nat.mul_mod_right]
  · simp [ha,Nat.ModEq]

noncomputable def totalHalf (w : W m) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ Z : Finset (Fin m), if allowed w Z then 2^(comp w Z-1) else 0

theorem opp_double (w : W m) (h : 0 < m) :
    Nat.card {c : Paintings w // opposite c} = 2*totalHalf w := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (paintSol w) ⟨sol_inj w,sol_surj w⟩),Nat.card_sigma,totalHalf,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Z _
  exact (solutions_card w Z).trans (double_entry w h Z)

theorem parity_sum (w : W m) (h : 0 < m) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    totalHalf w ≡ (Finset.univ.filter (fun Z => allowed w Z ∧ comp w Z = 1)).card [MOD 2] := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hh (D : Finset (Finset (Fin m))) :
      (∑ Z ∈ D, if allowed w Z then 2^(comp w Z-1) else 0) ≡
        (∑ Z ∈ D, if allowed w Z ∧ comp w Z = 1 then 1 else 0) [MOD 2] := by
    induction D using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert Z D hn ih =>
      rw [Finset.sum_insert hn,Finset.sum_insert hn]
      exact (parity_entry w h Z).add ih
  simpa only [totalHalf,Finset.sum_boole,Nat.cast_id] using hh Finset.univ

abbrev CountOpp (w : W m) := {c : Fin (2*m) → Fin 3 // proper w c ∧ ∀ i, c (mate w i) = -(c i)}

def flattenOpp (w : W m) : {c : Paintings w // opposite c} ≃ CountOpp w :=
  ⟨fun c => ⟨c.val.val,c.val.property,c.property⟩,fun c => ⟨⟨c.val,c.property.1⟩,c.property.2⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem parity_arith (C I T f D A : ℕ)
    (hc : C = I+3*T+12*f) (hi : I%6=0) (ht : T=2*D) (hm : D%2=A%2) :
    (C/6)%2 = (I/6+A)%2 := by omega

theorem result (w : W m) (h : 0 < m) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∃ f : ℕ, Nat.card (Paintings w) = Nat.card {c // pairProper w c} + 3*Nat.card (CountOpp w) + 12*f) ∧
    (Nat.card (Paintings w) / 6) % 2 =
      (Nat.card {c // pairProper w c} / 6 + (Finset.univ.filter
        (fun Z : Finset (Fin m) => allowed w Z ∧ comp w Z = 1)).card) % 2 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  rw [← Nat.card_congr (flattenOpp w)]
  obtain ⟨⟨f,he⟩,hI⟩ := orbit_eq w h
  refine ⟨⟨f,he⟩,?_⟩
  have hT := opp_double w h
  have hh := parity_sum w h
  change totalHalf w % 2 =
    ((Finset.univ.filter (fun Z => allowed w Z ∧ comp w Z = 1)).card) % 2 at hh
  exact parity_arith _ _ _ _ _ _ he hI hT hh

end PEqualNP.Outside.L_lib_3392_aux

theorem PEqualNP.Outside.L_lib_3392 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : ℕ), 0 < m → ∀ w : Fin (2*m) ≃ Fin m × Bool,
  let mate := fun i => w.symm ((w i).1, !(w i).2)
  let next := fun (i j : Fin (2*m)) => i.val+1 = j.val
  let proper := fun c : Fin (2*m) → Fin 3 =>
    ∀ i j, next i j → c i ≠ c j ∧ c (mate i) ≠ c (mate j)
  let C := Nat.card {c : Fin (2*m) → Fin 3 // proper c}
  let I := Nat.card {k : Fin m → Fin 3 //
    ∀ i j, next i j → k (w i).1 ≠ k (w j).1}
  let T := Nat.card {c : Fin (2*m) → Fin 3 // proper c ∧ ∀ i, c (mate i) = -(c i)}
  let edge := fun (u v : Fin m) =>
    ∃ i j, next i j ∧ (w i).1 = u ∧ (w j).1 = v
  let live := fun (Z : Finset (Fin m)) => Finset.univ \ Z
  let comp := fun (Z : Finset (Fin m)) =>
    ((live Z).image (fun u => (live Z).filter (fun v =>
      Relation.EqvGen (fun a b => a ∉ Z ∧ b ∉ Z ∧ edge a b) u v))).card
  let allowed := fun Z : Finset (Fin m) =>
    (∀ u ∈ Z, ∀ v ∈ Z, ¬ edge u v) ∧
    ∃ b : Fin m → Bool, ∀ i j, next i j → (w i).1 ∉ Z → (w j).1 ∉ Z →
      xor (b (w i).1) (w i).2 ≠ xor (b (w j).1) (w j).2
  (∃ f : ℕ, C = I + 3*T + 12*f) ∧
  (C / 6) % 2 = (I / 6 + (Finset.univ.filter
    (fun Z : Finset (Fin m) => allowed Z ∧ comp Z = 1)).card) % 2 := by
  intro m h w
  exact PEqualNP.Outside.L_lib_3392_aux.result w h
