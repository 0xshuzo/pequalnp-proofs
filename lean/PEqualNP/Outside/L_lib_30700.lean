import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30700_aux

open PEqualNP.UniformTemplate

abbrev Block (k : ℕ) := Fin k × Fin k
abbrev Arc (k : ℕ) := Block k ⊕ Block k
abbrev Bits := Fin 4 → Bool
abbrev V (k : ℕ) :=
  Fin 3 ⊕ ((Arc k × Bool) ⊕ ((Block k × Bits × Fin 2 × Bool) ⊕ (Block k × Bits × Fin 3 × Fin 3)))

variable {k : ℕ}

abbrev anchor (i : Fin 3) : V k := .inl i
abbrev literal (e : Arc k) (t : Bool) : V k := .inr (.inl (e, t))
abbrev internal (v : Block k) (p : Bits) (i : Fin 2) (t : Bool) : V k :=
  .inr (.inr (.inl (v, p, i, t)))
abbrev triangle (v : Block k) (p : Bits) (i j : Fin 3) : V k :=
  .inr (.inr (.inr (v, p, i, j)))

def incoming (v : Block k) : Block k := (v.1, (finRotate k).symm v.2)
def transpose (v : Block k) : Block k := (v.2, v.1)

def incidence (v : Block k) (i : Fin 4) : Arc k :=
  if i = 0 then .inl v else if i = 1 then .inl (incoming v)
  else if i = 2 then .inr v else .inr (transpose v)

def parity (p : Bits) : Bool := xor (xor (p 0) (p 1)) (xor (p 2) (p 3))

def moved (x : Arc k → Bool) (v : Block k) (p : Bits) : Bits := fun i => xor (p i) (x (incidence v i))
def charge (x : Arc k → Bool) (v : Block k) : Bool := parity (fun i => x (incidence v i))

def forbidden (c : Block k → Bool) (v : Block k) (p : Bits) : Prop := parity p ≠ c v

def tie (v : Block k) (p : Bits) (i j : Fin 3) : V k :=
  if i = 0 then
    if j = 0 then literal (incidence v 0) (p 0)
    else if j = 1 then literal (incidence v 1) (p 1) else internal v p 0 false
  else if i = 1 then
    if j = 0 then internal v p 0 true
    else if j = 1 then literal (incidence v 2) (p 2) else internal v p 1 false
  else
    if j = 0 then internal v p 1 true
    else if j = 1 then literal (incidence v 3) (p 3) else anchor 0

def forward (c : Block k → Bool) : V k → V k → Prop
  | .inl i, .inl j => i ≠ j
  | .inr (.inl _), .inl j => j = 2
  | .inr (.inr (.inl _)), .inl j => j = 2
  | .inr (.inl (e,t)), .inr (.inl (e',t')) => e = e' ∧ t ≠ t'
  | .inr (.inr (.inl (v,p,i,t))), .inr (.inr (.inl (v',p',i',t'))) =>
      v = v' ∧ p = p' ∧ i = i' ∧ t ≠ t'
  | .inr (.inr (.inr (v,p,i,j))), .inr (.inr (.inr (v',p',i',j'))) =>
      v = v' ∧ p = p' ∧ i = i' ∧ j ≠ j'
  | .inr (.inr (.inr (v,p,i,j))), y => forbidden c v p ∧ y = tie v p i j
  | _, _ => False

abbrev Adj (c : Block k → Bool) (u v : V k) := forward c u v ∨ forward c v u
abbrev Proper (c : Block k → Bool) (col : V k → Fin 3) := ∀ u v, Adj c u v → col u ≠ col v

lemma adj_loopless (c : Block k → Bool) (u : V k) : ¬ Adj c u u := by
  rcases u with u | (⟨e,t⟩ | (⟨v,p,i,t⟩ | ⟨v,p,i,t⟩)) <;> simp [forward]

lemma tie_adj (c : Block k → Bool) (v : Block k) (p : Bits) (i j : Fin 3) (h : forbidden c v p) :
    Adj c (triangle v p i j) (tie v p i j) := by
  fin_cases i <;> fin_cases j <;> exact Or.inl ⟨h, rfl⟩

def palette (t : Bool) : Fin 3 := if t then 1 else 0

def read (a : Fin 3) : Bool := decide (a = 1)

lemma read_color : ∀ a : Fin 3, a ≠ 2 → palette (read a) = a := by decide +kernel
lemma palette_injective : Function.Injective palette := by
  intro x y h
  cases x <;> cases y <;> first | rfl | contradiction
lemma palette_avoid : ∀ t : Bool, palette t ≠ 2 := by decide +kernel
lemma read_not : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → a ≠ b → read b = !read a := by decide +kernel
lemma palette_pair : ∀ a b : Bool, palette (xor a b) ≠ palette (xor a (!b)) := by decide +kernel

abbrev NAE (a b c : Bool) := ¬ (a = b ∧ b = c)

lemma split_nae : ∀ a b c d : Bool,
    (a = true ∨ b = true ∨ c = true ∨ d = true) ↔
       ∃ x y : Bool, NAE a b x ∧ NAE (!x) c y ∧ NAE (!y) d false := by decide +kernel

def inputs (a b c : Bool) (j : Fin 3) : Bool := if j = 0 then a else if j = 1 then b else c

lemma triangle_nae : ∀ a b c : Bool,
    (∃ d : Fin 3 → Fin 3, (∀ i j, i ≠ j → d i ≠ d j) ∧ ∀ i, d i ≠ palette (inputs a b c i)) ↔ NAE a b c := by
  decide +kernel

def localInputs (x : Arc k → Bool) (v : Block k) (p : Bits) (u w : Bool) (i : Fin 3) : Fin 3 → Bool :=
  if i = 0 then inputs (xor (x (incidence v 0)) (p 0)) (xor (x (incidence v 1)) (p 1)) u
  else if i = 1 then inputs (!u) (xor (x (incidence v 2)) (p 2)) w
  else inputs (!w) (xor (x (incidence v 3)) (p 3)) false

noncomputable def configuration (c : Block k → Bool) (x : Arc k → Bool)
    (hx : ∀ v, charge x v = c v) (v : Block k) (p : Bits) :
    {q : Bool × Bool // forbidden c v p →
      NAE ((localInputs x v p q.1 q.2 0) 0) ((localInputs x v p q.1 q.2 0) 1) ((localInputs x v p q.1 q.2 0) 2) ∧
      NAE ((localInputs x v p q.1 q.2 1) 0) ((localInputs x v p q.1 q.2 1) 1) ((localInputs x v p q.1 q.2 1) 2) ∧
      NAE ((localInputs x v p q.1 q.2 2) 0) ((localInputs x v p q.1 q.2 2) 1) ((localInputs x v p q.1 q.2 2) 2)} := by
  classical
  by_cases h : forbidden c v p
  · have hb : xor (x (incidence v 0)) (p 0) = true ∨ xor (x (incidence v 1)) (p 1) = true ∨
        xor (x (incidence v 2)) (p 2) = true ∨ xor (x (incidence v 3)) (p 3) = true := by
      by_contra hh
      push_neg at hh
      have bx : ∀ a b : Bool, ¬ xor a b = true → a = b := by decide +kernel
      apply h
      rw [← hx v]
      simp only [charge, parity, bx _ _ hh.1, bx _ _ hh.2.1, bx _ _ hh.2.2.1, bx _ _ hh.2.2.2]
    have h' := (split_nae _ _ _ _).mp hb
    refine ⟨(Classical.choose h', Classical.choose (Classical.choose_spec h')), ?_⟩
    intro _
    exact Classical.choose_spec (Classical.choose_spec h')
  · exact ⟨(false, false), fun h' => (h h').elim⟩

lemma localInputs_repr (x : Arc k → Bool) (v : Block k) (p : Bits) (u w : Bool) (i : Fin 3) :
    (fun j => localInputs x v p u w i j) =
      inputs (localInputs x v p u w i 0) (localInputs x v p u w i 1) (localInputs x v p u w i 2) := by
  funext j
  fin_cases j <;> rfl

noncomputable def fills (c : Block k → Bool) (x : Arc k → Bool) (hx : ∀ v, charge x v = c v)
    (v : Block k) (p : Bits) (i : Fin 3) :
    {d : Fin 3 → Fin 3 // (∀ j l, j ≠ l → d j ≠ d l) ∧
      (forbidden c v p → ∀ j, d j ≠ palette (localInputs x v p (configuration c x hx v p).val.1
        (configuration c x hx v p).val.2 i j))} := by
  classical
  by_cases h : forbidden c v p
  · let q := (configuration c x hx v p).val
    let f := localInputs x v p q.1 q.2 i
    have hb : NAE (f 0) (f 1) (f 2) := by
      have hq := (configuration c x hx v p).property h
      fin_cases i
      · exact hq.1
      · exact hq.2.1
      · exact hq.2.2
    have he := (triangle_nae _ _ _).mpr hb
    refine ⟨Classical.choose he, (Classical.choose_spec he).1, fun _ j => ?_⟩
    have hw := (Classical.choose_spec he).2 j
    have hrel := congrFun (localInputs_repr x v p q.1 q.2 i) j
    rw [← hrel] at hw
    exact hw
  · exact ⟨id, fun _ _ h => h, fun h' => (h h').elim⟩

noncomputable def coloring (c : Block k → Bool) (x : Arc k → Bool) (hx : ∀ v, charge x v = c v) : V k → Fin 3
  | .inl i => i
  | .inr (.inl (e,t)) => palette (xor (x e) t)
  | .inr (.inr (.inl (v,p,i,t))) =>
      palette (xor (if i = 0 then (configuration c x hx v p).val.1 else (configuration c x hx v p).val.2) t)
  | .inr (.inr (.inr (v,p,i,j))) => (fills c x hx v p i).val j

lemma coloring_tie (c : Block k → Bool) (x : Arc k → Bool) (hx : ∀ v, charge x v = c v)
    (v : Block k) (p : Bits) (i j : Fin 3) :
    coloring c x hx (tie v p i j) =
      palette (localInputs x v p (configuration c x hx v p).val.1 (configuration c x hx v p).val.2 i j) := by
  fin_cases i <;> fin_cases j <;> simp [tie, coloring, localInputs, inputs, palette]

lemma proper_coloring (c : Block k → Bool) (x : Arc k → Bool) (hx : ∀ v, charge x v = c v) :
    Proper c (coloring c x hx) := by
  have pstep : ∀ u v, forward c u v → coloring c x hx u ≠ coloring c x hx v := by
    intro u v
    rcases u with i | (⟨e,t⟩ | (⟨b,p,i,t⟩ | ⟨b,p,i,j⟩)) <;>
      rcases v with i' | (⟨e',t'⟩ | (⟨b',p',i',t'⟩ | ⟨b',p',i',j'⟩))
    all_goals first
      | (simp only [forward, coloring]; exact id)
      | (intro he; exact (False.elim he))
      | (intro he; change _ = 2 at he; subst i'; exact palette_avoid _)
      | (simp only [forward]; rintro ⟨rfl, ht⟩
         have ht' : t' = !t := by cases t <;> cases t' <;> simp_all
         subst t'; exact palette_pair _ _)
      | (simp only [forward]; rintro ⟨rfl, rfl, rfl, ht⟩
         have ht' : t' = !t := by cases t <;> cases t' <;> simp_all
         subst t'; exact palette_pair _ _)
      | (simp only [forward]; rintro ⟨rfl, rfl, rfl, hj⟩
         exact (fills c x hx b p i).property.1 j j' hj)
      | (intro he
         have hp : forbidden c b p := he.1
         have he' : _ = tie b p i j := he.2
         rw [he', coloring_tie]
         exact (fills c x hx b p i).property.2 hp j)
  intro u v h
  exact h.elim (pstep u v) (fun h => Ne.symm (pstep v u h))

lemma literal_avoid {c : Block k → Bool} {d : V k → Fin 3} (hd : Proper c d)
    (hn : ∀ j, d (anchor j) = j) (e : Arc k) (t : Bool) : d (literal e t) ≠ 2 := by
  simpa only [hn 2] using hd (literal e t) (anchor 2) (Or.inl rfl)

lemma aux_avoid {c : Block k → Bool} {d : V k → Fin 3} (hd : Proper c d)
    (hn : ∀ j, d (anchor j) = j) (b : Block k) (p : Bits) (i : Fin 2) (t : Bool) :
    d (internal b p i t) ≠ 2 := by
  simpa only [hn 2] using hd (internal b p i t) (anchor 2) (Or.inl rfl)

lemma two_bits (f : Bool → Fin 3) (h : ∀ b, f b ≠ 2) (he : f false ≠ f true) (t : Bool) :
    f t = palette (xor (read (f false)) t) := by
  cases t
  · simpa only [Bool.xor_false] using (read_color _ (h false)).symm
  · rw [Bool.xor_true, ← read_not _ _ (h false) (h true) he, read_color _ (h true)]

lemma normalize {c : Block k → Bool} {d : V k → Fin 3} (hd : Proper c d) :
    ∃ d' : V k → Fin 3, Proper c d' ∧ ∀ i, d' (anchor i) = i := by
  classical
  let g (i : Fin 3) := d (anchor i)
  have hg : Function.Injective g := by
    intro i j he
    by_contra h
    exact hd (anchor i) (anchor j) (Or.inl h) he
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
  refine ⟨fun v => σ.symm (d v), fun u v h he => hd u v h (σ.symm.injective he), fun i => ?_⟩
  exact σ.symm_apply_apply i

lemma assignment_from_proper {c : Block k → Bool} {d : V k → Fin 3} (hd : Proper c d) :
    ∃ x : Arc k → Bool, ∀ b, charge x b = c b := by
  obtain ⟨g, hg, hanchor⟩ := normalize hd
  let x (e : Arc k) := read (g (literal e false))
  have litc (e t) : g (literal e t) = palette (xor (x e) t) := by
    apply two_bits _ (literal_avoid hg hanchor e)
    exact hg (literal e false) (literal e true) (Or.inl ⟨rfl, by decide⟩)
  have auxc (b : Block k) (p : Bits) (i : Fin 2) (t : Bool) :
      g (internal b p i t) = palette (xor (read (g (internal b p i false))) t) := by
    apply two_bits _ (aux_avoid hg hanchor b p i)
    exact hg (internal b p i false) (internal b p i true) (Or.inl ⟨rfl, rfl, rfl, by decide⟩)
  refine ⟨x, fun b => ?_⟩
  by_contra hn
  let p : Bits := fun i => x (incidence b i)
  have hp : forbidden c b p := hn
  let u := read (g (internal b p 0 false))
  let v := read (g (internal b p 1 false))
  have ties (i j : Fin 3) :
      g (tie b p i j) = palette (localInputs x b p u v i j) := by
    fin_cases i <;> fin_cases j
    · exact litc _ _
    · exact litc _ _
    · change g (internal b p 0 false) = palette u
      simpa only [Bool.xor_false] using auxc b p 0 false
    · change g (internal b p 0 true) = palette (!u)
      simpa only [Bool.xor_true] using auxc b p 0 true
    · exact litc _ _
    · change g (internal b p 1 false) = palette v
      simpa only [Bool.xor_false] using auxc b p 1 false
    · change g (internal b p 1 true) = palette (!v)
      simpa only [Bool.xor_true] using auxc b p 1 true
    · exact litc _ _
    · exact hanchor 0
  have tri (i : Fin 3) :
      NAE (localInputs x b p u v i 0) (localInputs x b p u v i 1) (localInputs x b p u v i 2) := by
    apply (triangle_nae _ _ _).mp
    refine ⟨fun j => g (triangle b p i j), fun j k h => hg _ _ (Or.inl ⟨rfl, rfl, rfl, h⟩), fun j => ?_⟩
    have h := hg _ _ (tie_adj c b p i j hp)
    rw [ties] at h
    rwa [← congrFun (localInputs_repr x b p u v i) j]
  have he := (split_nae false false false false).mpr ⟨u,v, ⟨?_, ?_, ?_⟩⟩
  · simp at he
  · simpa [localInputs, inputs, p] using tri 0
  · simpa [localInputs, inputs, p] using tri 1
  · simpa [localInputs, inputs, p] using tri 2

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bit_xor : ∀ a b : Bool, bit (xor a b) = bit a + bit b := by decide +kernel
lemma bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

lemma no_isolates (c : Block k → Bool) (u : V k) : ∃ v, Adj c u v := by
  have diff : ∀ a : Fin 3, ∃ b, a ≠ b := by decide +kernel
  rcases u with i | (⟨e,t⟩ | (⟨b,p,i,t⟩ | ⟨b,p,i,j⟩))
  · obtain ⟨j, h⟩ := diff i
    exact ⟨anchor j, Or.inl h⟩
  · exact ⟨anchor 2, Or.inl rfl⟩
  · exact ⟨anchor 2, Or.inl rfl⟩
  · obtain ⟨l, h⟩ := diff j
    exact ⟨triangle b p i l, Or.inl ⟨rfl, rfl, rfl, h⟩⟩

lemma charge_expr (x : Arc k → Bool) (v : Block k) :
    bit (charge x v) = bit (x (.inl v)) + bit (x (.inl (incoming v))) +
      bit (x (.inr v)) + bit (x (.inr (transpose v))) := by
  simp [charge, parity, incidence, bit_xor, add_assoc]

lemma zero_charge_sum (x : Arc k → Bool) : (∑ b : Block k, bit (charge x b)) = 0 := by
  let e : Equiv.Perm (Block k) := (Equiv.refl (Fin k)).prodCongr (finRotate k).symm
  let f : Equiv.Perm (Block k) := Equiv.prodComm _ _
  have hin : ∑ b : Block k, bit (x (.inl (incoming b))) = ∑ b : Block k, bit (x (.inl b)) :=
    Equiv.sum_comp e (fun b => bit (x (.inl b)))
  have htr : ∑ b : Block k, bit (x (.inr (transpose b))) = ∑ b : Block k, bit (x (.inr b)) :=
    Equiv.sum_comp f (fun b => bit (x (.inr b)))
  simp_rw [charge_expr, Finset.sum_add_distrib]
  rw [hin, htr]
  have twice (a : ZMod 2) : a + a = 0 := by
    have hz : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
    exact hz a
  rw [twice, zero_add, twice]

def defect (b : Block k) (v : Block k) : Bool := decide (b = v)

lemma charged_uncolorable (b : Block k) : ¬ ∃ d, Proper (defect b) d := by
  rintro ⟨d, hd⟩
  obtain ⟨x, hx⟩ := assignment_from_proper hd
  have h := zero_charge_sum x
  simp_rw [hx, defect] at h
  have he (v : Block k) : bit (decide (b = v)) = if b = v then 1 else 0 := by
    by_cases h : b = v <;> simp [bit, h]
  simp_rw [he] at h
  simp at h

lemma zero_colorable (k : ℕ) : ∃ d : V k → Fin 3, Proper (fun _ => false) d := by
  have hx : ∀ b : Block k, charge (fun _ => false) b = false := fun _ => rfl
  exact ⟨coloring _ _ hx, proper_coloring _ _ hx⟩

lemma parity_xor (p q : Bits) : parity (fun i => xor (p i) (q i)) = xor (parity p) (parity q) := by
  apply bit_inj
  simp only [parity, bit_xor]
  abel

lemma charge_xor (x y : Arc k → Bool) (v : Block k) :
    charge (fun e => xor (x e) (y e)) v = xor (charge x v) (charge y v) :=
  parity_xor _ _

lemma xor_twice : ∀ a b : Bool, xor (xor a b) b = a := by decide +kernel
lemma xor_diagonal : ∀ a b : Bool, (xor a b = false) ↔ a = b := by decide +kernel
lemma xor_ne : ∀ a b z : Bool, (xor a z ≠ xor b z) ↔ a ≠ b := by decide +kernel
lemma xor_mixture : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by decide +kernel
lemma xor_switch : ∀ a b c : Bool, xor (xor a b) (xor b c) = xor a c := by decide +kernel

lemma moved_inj (x : Arc k → Bool) (v : Block k) : Function.Injective (moved x v) := by
  intro p q h
  funext i
  have he : xor (p i) (x (incidence v i)) = xor (q i) (x (incidence v i)) := congrFun h i
  by_contra hn
  exact ((xor_ne _ _ _).mpr hn) he

def spin (x : Arc k → Bool) : V k → V k
  | .inl i => anchor i
  | .inr (.inl (e,t)) => literal e (xor t (x e))
  | .inr (.inr (.inl (b,p,i,t))) => internal b (moved x b p) i t
  | .inr (.inr (.inr (b,p,i,j))) => triangle b (moved x b p) i j

lemma spin_square (x : Arc k → Bool) (u : V k) : spin x (spin x u) = u := by
  have hm (v : Block k) (p : Bits) : moved x v (moved x v p) = p := by
    funext i
    exact xor_twice _ _
  rcases u with i | (⟨e,t⟩ | (⟨v,p,i,t⟩ | ⟨v,p,i,t⟩))
  · rfl
  · simp only [spin, xor_twice]
  · simp only [spin, hm]
  · simp only [spin, hm]

lemma spin_join (x y : Arc k → Bool) (u : V k) :
    spin (fun e => xor (x e) (y e)) u = spin y (spin x u) := by
  have hm (v : Block k) (p : Bits) :
      moved (fun e => xor (x e) (y e)) v p = moved y v (moved x v p) := by
    funext i
    exact (xor_mixture _ _ _).symm
  rcases u with i | (⟨e,t⟩ | (⟨v,p,i,t⟩ | ⟨v,p,i,t⟩)) <;> simp only [spin, hm, xor_mixture]

lemma spin_inj (x : Arc k → Bool) : Function.Injective (spin x) := by
  have h : Function.LeftInverse (spin x) (spin x) := spin_square x
  exact h.injective

def raised (c : Block k → Bool) (x : Arc k → Bool) : Block k → Bool := fun v => xor (c v) (charge x v)

lemma shifted_forbidden (c : Block k → Bool) (x : Arc k → Bool) (v : Block k) (p : Bits) :
    forbidden (raised c x) v (moved x v p) ↔ forbidden c v p := by
  unfold forbidden raised moved
  rw [parity_xor]
  exact xor_ne _ _ _

lemma tie_spin (x : Arc k → Bool) (v : Block k) (p : Bits) (i j : Fin 3) :
    spin x (tie v p i j) = tie v (moved x v p) i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma forward_spin (c : Block k → Bool) (x : Arc k → Bool) (u v : V k) :
    forward c u v ↔ forward (raised c x) (spin x u) (spin x v) := by
  rcases u with a | (⟨e,t⟩ | (⟨b,p,i,t⟩ | ⟨b,p,i,j⟩)) <;>
    rcases v with a' | (⟨e',t'⟩ | (⟨b',p',i',t'⟩ | ⟨b',p',i',j'⟩))
  all_goals try rfl
  · change (e = e' ∧ t ≠ t') ↔ (e = e' ∧ xor t (x e) ≠ xor t' (x e'))
    by_cases h : e = e'
    · subst e'
      simp [xor_ne]
    · simp [h]
  · change (b = b' ∧ p = p' ∧ i = i' ∧ t ≠ t') ↔
      (b = b' ∧ moved x b p = moved x b' p' ∧ i = i' ∧ t ≠ t')
    by_cases h : b = b'
    · subst b'
      simp [(moved_inj x b).eq_iff]
    · simp [h]
  · change (forbidden c b p ∧ anchor a' = tie b p i j) ↔
      (forbidden (raised c x) b (moved x b p) ∧ spin x (anchor a') = tie b (moved x b p) i j)
    rw [shifted_forbidden, ← tie_spin, (spin_inj x).eq_iff]
  · change (forbidden c b p ∧ literal e' t' = tie b p i j) ↔
      (forbidden (raised c x) b (moved x b p) ∧ spin x (literal e' t') = tie b (moved x b p) i j)
    rw [shifted_forbidden, ← tie_spin, (spin_inj x).eq_iff]
  · change (forbidden c b p ∧ internal b' p' i' t' = tie b p i j) ↔
      (forbidden (raised c x) b (moved x b p) ∧ spin x (internal b' p' i' t') = tie b (moved x b p) i j)
    rw [shifted_forbidden, ← tie_spin, (spin_inj x).eq_iff]
  · change (b = b' ∧ p = p' ∧ i = i' ∧ j ≠ j') ↔
      (b = b' ∧ moved x b p = moved x b' p' ∧ i = i' ∧ j ≠ j')
    by_cases h : b = b'
    · subst b'
      simp [(moved_inj x b).eq_iff]
    · simp [h]

lemma adj_spin (c : Block k → Bool) (x : Arc k → Bool) (u v : V k) :
    Adj c u v ↔ Adj (raised c x) (spin x u) (spin x v) :=
  or_congr (forward_spin c x u v) (forward_spin c x v u)

def touchedArc : Arc k → Finset (Fin k)
  | .inl u => {u.1}
  | .inr u => {u.1, u.2}

def touched : V k → Finset (Fin k)
  | .inl _ => ∅
  | .inr (.inl (e,_)) => touchedArc e
  | .inr (.inr (.inl (b,_,_,_))) => {b.1}
  | .inr (.inr (.inr (b,_,_,_))) => {b.1}

lemma touched_spin (x : Arc k → Bool) (u : V k) : touched (spin x u) = touched u := by
  rcases u with i | (⟨e,t⟩ | (⟨b,p,i,t⟩ | ⟨b,p,i,j⟩)) <;> rfl

lemma touched_bound (u : V k) : (touched u).card ≤ 2 := by
  rcases u with i | (⟨e,t⟩ | (⟨b,p,i,t⟩ | ⟨b,p,i,j⟩))
  · simp [touched]
  · cases e with
    | inl e => simp [touched, touchedArc]
    | inr e =>
      change ({e.1,e.2} : Finset (Fin k)).card ≤ 2
      rcases Finset.card_pair_eq_one_or_two (a := e.1) (b := e.2) with h | h <;> omega
  · simp [touched]
  · simp [touched]

lemma touched_incidence (v : Block k) (i : Fin 4) : v.1 ∈ touchedArc (incidence v i) := by
  fin_cases i <;> simp [incidence, incoming, transpose, touchedArc]

lemma spin_fixed (x : Arc k → Bool) (u : V k) :
    (∀ e : Arc k, x e = true → Disjoint (touched u) (touchedArc e)) → spin x u = u := by
  intro hg
  have he (e : Arc k) (hd : ∃ i ∈ touched u, i ∈ touchedArc e) : x e = false := by
    cases hx : x e
    · rfl
    · obtain ⟨i, h₁, h₂⟩ := hd
      exact False.elim (Finset.disjoint_left.mp (hg e hx) h₁ h₂)
  cases u with
  | inl i => rfl
  | inr u =>
    rcases u with ⟨e,t⟩ | (⟨b,p,i,t⟩ | ⟨b,p,i,j⟩)
    · have hh : x e = false := by
        apply he
        cases e with
        | inl a => exact ⟨a.1, by simp [touched, touchedArc], by simp [touchedArc]⟩
        | inr a => exact ⟨a.1, by simp [touched, touchedArc], by simp [touchedArc]⟩
      simp [spin, hh]
    · have hm : moved x b p = p := by
        funext i
        have hh := he (incidence b i) ⟨b.1, by simp [touched], touched_incidence b i⟩
        simp [moved, hh]
      simp [spin, hm]
    · have hm : moved x b p = p := by
        funext i
        have hh := he (incidence b i) ⟨b.1, by simp [touched], touched_incidence b i⟩
        simp [moved, hh]
      simp [spin, hm]

def between {k : ℕ} (u v z : Fin k) : Bool := xor (decide (z < u)) (decide (z < v))

lemma predecessor_delta {k : ℕ} (u v z : Fin (k + 1)) :
    xor (between u v z) (between u v ((finRotate (k + 1)).symm z)) =
      xor (decide (u = z)) (decide (v = z)) := by
  have hup (p : Fin (k + 1)) : xor (decide (z < p)) (decide ((finRotate (k + 1)).symm z < p)) =
      xor (decide (p = z)) (decide (z = 0)) := by
    by_cases h : z = 0
    · subst z
      have hr : (finRotate (k + 1)).symm 0 = Fin.last k :=
        (Equiv.symm_apply_eq _).mpr (finRotate_last (n := k)).symm
      have hn : ¬ Fin.last k < p := by
        have h := p.isLt
        change ¬ k < p.val
        omega
      by_cases hp : p = 0
      · subst p
        simp [hr, hn]
      · have hn' : (0 : Fin (k + 1)) < p := Fin.pos_iff_ne_zero.mpr hp
        simp [hr, hn, hn', hp]
    · let y : Fin (k + 1) := ⟨z.val - 1, by have hz := z.isLt; omega⟩
      have hzp : 0 < z.val := Fin.pos_iff_ne_zero.mpr h
      have hy : y.val < k := by dsimp [y]; have hz := z.isLt; omega
      have he : (finRotate (k + 1)).symm z = y := by
        apply (finRotate (k + 1)).injective
        rw [Equiv.apply_symm_apply]
        symm
        apply Fin.ext
        rw [coe_finRotate_of_ne_last (fun h => by
          have he : y.val = k := congrArg Fin.val h
          omega)]
        dsimp [y]
        omega
      rw [he]
      by_cases hp : p = z
      · subst p
        have hlt : y < z := by change z.val - 1 < z.val; omega
        simp [h, hlt]
      · have h' : z < p ↔ y < p := by
          have hf : p.val ≠ z.val := fun h => hp (Fin.ext h)
          change z.val < p.val ↔ z.val - 1 < p.val
          omega
        simp [h', h, hp]
  apply bit_inj
  have h₁ := congrArg bit (hup u)
  have h₂ := congrArg bit (hup v)
  simp only [bit_xor] at h₁ h₂
  simp only [between, bit_xor]
  have hh : bit (decide (z = 0)) + bit (decide (z = 0)) = 0 := by
    have h : ∀ x : ZMod 2, x + x = 0 := by decide +kernel
    exact h _
  calc
    _ = (bit (decide (z < u)) + bit (decide ((finRotate (k + 1)).symm z < u))) +
        (bit (decide (z < v)) + bit (decide ((finRotate (k + 1)).symm z < v))) := by abel
    _ = bit (decide (u = z)) + bit (decide (v = z)) +
        (bit (decide (z = 0)) + bit (decide (z = 0))) := by rw [h₁, h₂]; abel
    _ = _ := by rw [hh, add_zero]

def changer (b : Block k) (g : Fin k) : Arc k → Bool
  | .inl v => decide (v.1 = b.1) && between b.2 g v.2
  | .inr v => decide (v = (b.1, g))

lemma changer_charge {k : ℕ} (b : Block (k + 1)) (g : Fin (k + 1)) (v : Block (k + 1)) :
    charge (changer b g) v = xor (defect b v) (defect (g, b.1) v) := by
  have hi : xor (changer b g (.inl v)) (changer b g (.inl (incoming v))) =
      xor (defect b v) (defect (b.1,g) v) := by
    rcases b with ⟨a,b⟩
    rcases v with ⟨u,v⟩
    by_cases h : u = a
    · subst u
      simpa [changer, incoming, defect, Prod.mk.injEq] using predecessor_delta b g v
    · have h' := Ne.symm h
      simp [changer, incoming, defect, Prod.mk.injEq, h, h']
  have hc : xor (changer b g (.inr v)) (changer b g (.inr (transpose v))) =
      xor (defect (b.1,g) v) (defect (g,b.1) v) := by
    rcases b with ⟨a,b⟩
    rcases v with ⟨u,v⟩
    apply congrArg₂ xor
    · apply Bool.eq_iff_iff.mpr
      change decide ((u,v) = (a,g)) = true ↔ decide ((a,g) = (u,v)) = true
      simp only [decide_eq_true_eq]
      exact eq_comm
    · apply Bool.eq_iff_iff.mpr
      change decide ((v,u) = (a,g)) = true ↔ decide ((g,a) = (u,v)) = true
      simp only [decide_eq_true_eq, Prod.mk.injEq]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂.symm,h₁.symm⟩, fun ⟨h₁,h₂⟩ => ⟨h₂.symm,h₁.symm⟩⟩
  have hex : charge (changer b g) v =
      xor (xor (changer b g (.inl v)) (changer b g (.inl (incoming v))))
        (xor (changer b g (.inr v)) (changer b g (.inr (transpose v)))) := by
    simp [charge, parity, incidence]
  rw [hex, hi, hc, xor_switch]

lemma changed_touches (b : Block k) (g : Fin k) {e : Arc k} (h : changer b g e = true) :
    touchedArc e ⊆ ({b.1, g} : Finset (Fin k)) := by
  cases e with
  | inl v =>
    have he : v.1 = b.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    simp [touchedArc, he]
  | inr v =>
    have he : v = (b.1, g) := of_decide_eq_true h
    simp [touchedArc, he]

lemma changer_fixed (b : Block k) (g : Fin k) (u : V k)
    (h₁ : b.1 ∉ touched u) (h₂ : g ∉ touched u) : spin (changer b g) u = u := by
  apply spin_fixed
  intro e he
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  have hh := changed_touches b g he hw'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact h₁ hw
  · exact h₂ hw

lemma forward_loc {c d : Block k → Bool} (u v : V k)
    (h : ∀ b, b.1 ∈ touched u → c b = d b) : forward c u v ↔ forward d u v := by
  rcases u with i | (⟨e,t⟩ | (⟨b,p,i,t⟩ | ⟨b,p,i,j⟩)) <;>
    rcases v with i' | (⟨e',t'⟩ | (⟨b',p',i',t'⟩ | ⟨b',p',i',j'⟩))
  all_goals first | rfl | simp [forward, forbidden, h b (by simp [touched])]

lemma spin_defect {d b : Block k} {f : Arc k → Bool}
    (h : ∀ v, defect d v = xor (charge f v) (defect b v))
    {u v : V k} (hu : b.1 ∉ touched u) (hv : b.1 ∉ touched v) :
    Adj (fun _ => false) u v ↔ Adj (defect d) (spin f u) (spin f v) := by
  have localEq (w : V k) (hw : b.1 ∉ touched w) (z : Block k) (hz : z.1 ∈ touched (spin f w)) :
      raised (fun _ => false) f z = defect d z := by
    have hne : b ≠ z := by
      intro h
      subst z
      exact hw ((touched_spin f w) ▸ hz)
    have hh : defect b z = false := by simp [defect, hne]
    rw [h z]
    simp [raised, hh]
  exact (adj_spin _ f u v).trans
    (or_congr (forward_loc _ _ (localEq u hu)) (forward_loc _ _ (localEq v hv)))

abbrev U (k a b : ℕ) := V k ⊕ (Fin a ⊕ (Fin b × Fin 3))

variable {a b a' b' : ℕ}

abbrev coreP (x : V k) : U k a b := .inl x
abbrev isoP (x : Fin a) : U k a b := .inr (.inl x)
abbrev triP (x : Fin b) (t : Fin 3) : U k a b := .inr (.inr (x,t))

def network (c : Block k → Bool) : U k a b → U k a b → Prop
  | .inl x, .inl y => Adj c x y
  | .inr (.inr (x,t)), .inr (.inr (y,s)) => x = y ∧ t ≠ s
  | _, _ => False

lemma network_sym (c : Block k → Bool) (u v : U k a b) : network c u v ↔ network c v u := by
  rcases u with u | (u | ⟨u,t⟩) <;> rcases v with v | (v | ⟨v,s⟩) <;>
    first | rfl | exact or_comm | simp [network, eq_comm]

lemma network_loop (c : Block k → Bool) (u : U k a b) : ¬ network c u u := by
  rcases u with u | (u | ⟨u,t⟩)
  · exact adj_loopless c u
  · simp [network]
  · simp [network]

def supports : U k a b → Finset (Fin k)
  | .inl x => touched x
  | .inr _ => ∅

lemma support_size (u : U k a b) : (supports u).card ≤ 2 := by
  rcases u with u | u
  · exact touched_bound u
  · simp [supports]

def groupId : U k a b → Option (Fin a ⊕ Fin b)
  | .inl _ => none
  | .inr (.inl u) => some (.inl u)
  | .inr (.inr (u,_)) => some (.inr u)

def aligns (f : Arc k → Bool) : U k a b → U k a' b' → Prop
  | .inl x, .inl y => spin f x = y
  | .inr (.inl _), .inr (.inl _) => True
  | .inr (.inr (_,t)), .inr (.inr (_,s)) => t = s
  | _, _ => False

lemma aligns_symm {f : Arc k → Bool} {u : U k a b} {v : U k a' b'} (h : aligns f u v) :
    aligns f v u := by
  rcases u with u | (u | ⟨u,t⟩) <;> rcases v with v | (v | ⟨v,s⟩)
  all_goals try (first | exact h | exact Eq.symm h | exact (False.elim h))
  change spin f u = v at h
  change spin f v = u
  rw [← h, spin_square]

lemma aligns_support {f : Arc k → Bool} {u : U k a b} {v : U k a' b'} (h : aligns f u v) :
    supports u = supports v := by
  rcases u with u | (u | ⟨u,t⟩) <;> rcases v with v | (v | ⟨v,s⟩)
  all_goals try (first | rfl | exact (False.elim h))
  change spin f u = v at h
  change touched u = touched v
  rw [← h, touched_spin]

lemma aligned_ids_eq {f : Arc k → Bool} {u w : U k a b} {v z : U k a' b'}
    (hu : aligns f u v) (hw : aligns f w z)
    (h : groupId u = groupId w ↔ groupId v = groupId z) : u = w ↔ v = z := by
  rcases u with u | (u | ⟨u,t⟩) <;> rcases v with v | (v | ⟨v,t'⟩) <;>
    (try exact False.elim hu)
  all_goals
    rcases w with w | (w | ⟨w,s⟩) <;> rcases z with z | (z | ⟨z,s'⟩) <;>
      (try exact False.elim hw)
  all_goals try simp only [aligns] at hu hw
  · change spin f u = v at hu
    change spin f w = z at hw
    rw [← hu, ← hw]
    simp [(spin_inj f).eq_iff]
  all_goals try simp only [groupId, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
  all_goals try simp [hu, hw, h]

lemma aligned_graph {d e : Block k} {f : Arc k → Bool} {u w : U k a b} {v z : U k a' b'}
    (hg : ∀ v, defect d v = xor (charge f v) (defect e v))
    (hu : aligns f u v) (hw : aligns f w z)
    (h₁ : e.1 ∉ supports u) (h₂ : e.1 ∉ supports w)
    (h : groupId u = groupId w ↔ groupId v = groupId z) :
    network (fun _ => false) u w ↔ network (defect d) v z := by
  rcases u with u | (u | ⟨u,t⟩) <;> rcases v with v | (v | ⟨v,t'⟩) <;>
    (try exact False.elim hu)
  all_goals
    rcases w with w | (w | ⟨w,s⟩) <;> rcases z with z | (z | ⟨z,s'⟩) <;>
      (try exact False.elim hw)
  all_goals try rfl
  · change spin f u = v at hu
    change spin f w = z at hw
    rw [← hu, ← hw]
    exact spin_defect hg h₁ h₂
  · change t = t' at hu
    change s = s' at hw
    have h' : u = w ↔ v = z := by simpa [groupId] using h
    simp [network, hu, hw, h']

lemma fresh_index {α : Type} [DecidableEq α] (s : Finset α) {n : ℕ} (h : s.card < n)
    (f : Fin n → α) (hf : Function.Injective f) : ∃ v, f v ∉ s := by
  by_contra hn
  have hm : ∀ i : Fin n, f i ∈ s := fun i => by by_contra h'; exact hn ⟨i,h'⟩
  have hle := Finset.card_le_card_of_injOn f (fun i _ => hm i) (s := Finset.univ) (t := s)
    hf.injOn
  simpa using (not_le_of_gt h) (by simpa using hle)

lemma group_match {f : Arc k → Bool} {u u' : U k a b} {w : U k a' b'}
    (h : aligns f u' w) (hi : groupId u = groupId u') :
    ∃ v : U k a' b', aligns f u v ∧ groupId v = groupId w := by
  rcases u with u | (u | ⟨u,t⟩) <;>
    rcases u' with u' | (u' | ⟨u',s⟩) <;>
    (try simp [groupId] at hi)
  all_goals rcases w with w | (w | ⟨w,l⟩) <;> try (exact (False.elim h))
  · exact ⟨coreP (spin f u), rfl, rfl⟩
  · exact ⟨isoP w, trivial, rfl⟩
  · exact ⟨triP w t, rfl, rfl⟩

lemma select_image {r : ℕ} (f : Arc k → Bool) (p : Fin r → U k a b) (q : Fin r → U k a' b')
    (hv : ∀ i, aligns f (p i) (q i))
    (hpq : ∀ i j, groupId (p i) = groupId (p j) ↔ groupId (q i) = groupId (q j))
    (ha : r < a') (hb : r < b') (u : U k a b) :
    ∃ v : U k a' b', aligns f u v ∧
      (∀ i, groupId u = groupId (p i) ↔ groupId v = groupId (q i)) ∧ supports u = supports v := by
  classical
  let I := Finset.univ.image (groupId ∘ q)
  have hI : I.card ≤ r := Finset.card_image_le.trans (by simp)
  by_cases hu : ∃ i, groupId u = groupId (p i)
  · obtain ⟨i, hi⟩ := hu
    obtain ⟨v,h₁,h₂⟩ := group_match (hv i) hi
    exact ⟨v, h₁, fun j => by rw [hi, h₂]; exact hpq i j, aligns_support h₁⟩
  · rcases u with x | (x | ⟨x,t⟩)
    · let v : U k a' b' := coreP (spin f x)
      refine ⟨v, rfl, ?_, ?_⟩
      · intro i
        have hn : ¬ groupId (coreP (a := a) (b := b) x) = groupId (p i) := fun h => hu ⟨i,h⟩
        have hn' : ¬ groupId v = groupId (q i) := by
          have hh := hv i
          rcases hp : p i with x' | (x' | ⟨x',t'⟩) <;> rcases hq : q i with y | (y | ⟨y,s⟩) <;>
            simp [hp, hq, v, groupId, aligns] at hh hn ⊢
        exact iff_of_false hn hn'
      · exact (touched_spin f x).symm
    · obtain ⟨y, hy⟩ := fresh_index I (hI.trans_lt ha) (fun y : Fin a' => some (.inl y))
        (fun _ _ h => Sum.inl.inj (Option.some.inj h))
      refine ⟨isoP y, trivial, ?_, rfl⟩
      intro i
      apply iff_of_false (fun h => hu ⟨i,h⟩)
      intro h
      exact hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
    · obtain ⟨y, hy⟩ := fresh_index I (hI.trans_lt hb) (fun y : Fin b' => some (.inr y))
        (fun _ _ h => Sum.inr.inj (Option.some.inj h))
      refine ⟨triP y t, rfl, ?_, rfl⟩
      intro i
      apply iff_of_false (fun h => hu ⟨i,h⟩)
      intro h
      exact hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)

lemma clean_column {r : ℕ} (h : 2*r + 2 < k) (p : Fin r → U k a b) (u : U k a b) :
    ∃ g : Fin k, (∀ i, g ∉ supports (p i)) ∧ g ∉ supports u := by
  classical
  let S : Finset (Fin k) := (Finset.univ.biUnion (supports ∘ p)) ∪ supports u
  have hS : S.card < k := by
    apply lt_of_le_of_lt _ h
    calc
      _ ≤ (Finset.univ.biUnion (supports ∘ p)).card + (supports u).card := Finset.card_union_le _ _
      _ ≤ (∑ i : Fin r, (supports (p i)).card) + 2 :=
        Nat.add_le_add Finset.card_biUnion_le (support_size u)
      _ ≤ (∑ _i : Fin r, 2) + 2 := Nat.add_le_add_right (Finset.sum_le_sum (fun i _ => support_size (p i))) 2
      _ = _ := by simp [mul_comm]
  obtain ⟨g, hg⟩ := fresh_index S hS id Function.injective_id
  exact ⟨g, fun i hi => hg (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))),
    fun hi => hg (Finset.mem_union.mpr (Or.inr hi))⟩

lemma changes_aligns {f : Arc k → Bool} {u : U k a b} {v : U k a' b'}
    (h : aligns f u v) (e : Block k) (g : Fin k) (hu : e.1 ∉ supports v) (hv : g ∉ supports v) :
    aligns (fun j => xor (f j) (changer e g j)) u v := by
  rcases u with u | (u | ⟨u,t⟩) <;> rcases v with v | (v | ⟨v,s⟩)
  all_goals try (first | exact h | exact (False.elim h))
  change spin f u = v at h
  change spin (fun j => xor (f j) (changer e g j)) u = v
  rw [spin_join, h]
  exact changer_fixed e g v hu hv

def Agreement {r : ℕ} (d : Block k) (p : Fin r → U k a b) (q : Fin r → U k a' b') : Prop :=
  ∃ f : Arc k → Bool, ∃ e : Block k,
    (∀ v, defect d v = xor (charge f v) (defect e v)) ∧
    (∀ i, aligns f (p i) (q i)) ∧
    (∀ i, e.1 ∉ supports (p i)) ∧
    (∀ i j, groupId (p i) = groupId (p j) ↔ groupId (q i) = groupId (q j))

lemma initial {r : ℕ} (d : Block k) :
    Agreement (a := a) (b := b) (a' := a') (b' := b') (r := r) d
      (fun _ => coreP (anchor 0)) (fun _ => coreP (anchor 0)) := by
  refine ⟨fun _ => false, d, ?_, fun _ => rfl, fun _ => by simp [supports, touched], fun _ _ => by simp [groupId]⟩
  intro v
  simp [charge, parity]

lemma agreement_atoms {r : ℕ} {d : Block k} {p : Fin r → U k a b} {q : Fin r → U k a' b'}
    (h : Agreement d p q) (i j : Fin r) :
    (p i = p j ↔ q i = q j) ∧ (network (fun _ => false) (p i) (p j) ↔ network (defect d) (q i) (q j)) := by
  obtain ⟨f, e, hd, ht, hguard, hids⟩ := h
  exact ⟨aligned_ids_eq (ht i) (ht j) (hids i j), aligned_graph hd (ht i) (ht j) (hguard i) (hguard j) (hids i j)⟩

lemma update_ids {α β I J : Type} {r : ℕ} (f : α → I) (g : β → J)
    {p : Fin r → α} {q : Fin r → β} {u : α} {v : β} (i : Fin r)
    (h : ∀ j l, f (p j) = f (p l) ↔ g (q j) = g (q l))
    (hh : ∀ j, f u = f (p j) ↔ g v = g (q j)) :
    ∀ j l, f (Function.update p i u j) = f (Function.update p i u l) ↔
      g (Function.update q i v j) = g (Function.update q i v l) := by
  intro j l
  by_cases hj : j = i <;> by_cases hl : l = i
  · subst j; subst l; simp
  · subst j; simpa [hl] using hh l
  · subst l
    rw [Function.update_self, Function.update_self, Function.update_of_ne hj, Function.update_of_ne hj]
    exact (eq_comm.trans (hh j)).trans eq_comm
  · simpa [hj, hl] using h j l

lemma agreement_forth {r k : ℕ} {d : Block (k+1)} {p : Fin r → U (k+1) a b} {q : Fin r → U (k+1) a' b'}
    (hK : 2*r + 2 < k+1) (ha : r < a') (hb : r < b')
    (h : Agreement d p q) (i : Fin r) (u : U (k+1) a b) :
    ∃ v, Agreement d (Function.update p i u) (Function.update q i v) := by
  obtain ⟨f,e,hd,hm,hs,hi⟩ := h
  obtain ⟨g,hg,hgu⟩ := clean_column hK p u
  let f' : Arc (k+1) → Bool := fun j => xor (f j) (changer e g j)
  have hm' (j : Fin r) : aligns f' (p j) (q j) := by
    have he := aligns_support (hm j)
    exact changes_aligns (hm j) e g (he ▸ hs j) (he ▸ hg j)
  obtain ⟨v,hv,hvi,_⟩ := select_image f' p q hm' hi ha hb u
  refine ⟨v, f', (g,e.1), ?_, ?_, ?_, update_ids groupId groupId i hi hvi⟩
  · intro w
    unfold f'
    rw [charge_xor, changer_charge, xor_mixture, xor_twice]
    exact hd w
  · intro j
    by_cases h : j = i
    · subst j; simpa using hv
    · simpa [h] using hm' j
  · intro j
    by_cases h : j = i
    · subst j; simpa using hgu
    · simpa [h] using hg j

lemma agreement_back {r k : ℕ} {d : Block (k+1)} {p : Fin r → U (k+1) a b} {q : Fin r → U (k+1) a' b'}
    (hK : 2*r + 2 < k+1) (ha : r < a) (hb : r < b)
    (h : Agreement d p q) (i : Fin r) (v : U (k+1) a' b') :
    ∃ u, Agreement d (Function.update p i u) (Function.update q i v) := by
  obtain ⟨f,e,hd,hm,hs,hi⟩ := h
  obtain ⟨g,hg,hgv⟩ := clean_column hK q v
  let f' : Arc (k+1) → Bool := fun j => xor (f j) (changer e g j)
  have hm' (j : Fin r) : aligns f' (p j) (q j) := by
    have he := aligns_support (hm j)
    exact changes_aligns (hm j) e g (he ▸ hs j) (hg j)
  obtain ⟨u,hu,hui,hsu⟩ := select_image f' q p (fun j => aligns_symm (hm' j))
    (fun j l => (hi j l).symm) ha hb v
  refine ⟨u,f',(g,e.1), ?_, ?_, ?_, update_ids groupId groupId i hi (fun j => (hui j).symm)⟩
  · intro w
    unfold f'
    rw [charge_xor, changer_charge, xor_mixture, xor_twice]
    exact hd w
  · intro j
    by_cases h : j = i
    · subst j; simpa using aligns_symm hu
    · simpa [h] using hm' j
  · intro j
    by_cases h : j = i
    · subst j; simpa [← hsu] using hgv
    · simpa [h, aligns_support (hm j)] using hg j

def encode (n : ℕ) : (r : ℕ) → (Fin r → Fin n) → ℕ
  | 0, _ => 0
  | r + 1, f => (f 0).val + n * encode n r (fun i => f i.succ)

lemma encode_lt {n : ℕ} (r : ℕ) (f : Fin r → Fin n) : encode n r f < n ^ r := by
  induction r with
  | zero => simp [encode]
  | succ r ih =>
    let t := encode n r (fun i => f i.succ)
    have ht : t < n ^ r := ih _
    have hf := (f 0).isLt
    calc
      _ = (f 0).val + n * t := rfl
      _ < n + n * t := Nat.add_lt_add_right hf _
      _ = n * (t + 1) := by ring
      _ ≤ n * n ^ r := Nat.mul_le_mul_left _ ht
      _ = _ := (pow_succ' n r).symm

lemma encode_dig {n : ℕ} (hn : 0 < n) {r : ℕ} (f : Fin r → Fin n) (i : Fin r) :
    dig n (encode n r f) (i.val+1) = (f i).val := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    let t := encode n r (fun i => f i.succ)
    have hdiv : ((f 0).val + n * t) / n = t := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (f 0).isLt, zero_add]
    refine Fin.cases ?_ (fun j => ?_) i
    · change dig n ((f 0).val + n * t) 1 = (f 0).val
      simp only [dig, Nat.sub_self, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    · change ((f 0).val + n * t) / n ^ (j.val + 1) % n = _
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      have h := ih (fun i => f i.succ) j
      simpa only [dig, Nat.add_sub_cancel] using h

abbrev digitFin {n : ℕ} (hn : 0 < n) {r : ℕ} (s : ℕ) (i : Fin r) : Fin n :=
  ⟨dig n s (i.val+1), Nat.mod_lt _ hn⟩

lemma digitFin_encode {n r : ℕ} (hn : 0 < n) (f : Fin r → Fin n) :
    digitFin (r := r) hn (encode n r f) = f := by
  funext i
  exact Fin.ext (encode_dig hn f i)

abbrev power (n a : ℕ) : ℕ := n ^ (a - 1)

lemma set_form {n : ℕ} (t a v : ℕ) :
    setDig n t a v = t % power n a + power n a * (v + n * (t / power n a / n)) := by
  have ht : t % power n a + power n a * (dig n t a + n * (t / power n a / n)) = t := by
    change t % power n a + power n a * (t / power n a % n + n * (t / power n a / n)) = t
    rw [Nat.mod_add_div, Nat.mod_add_div]
  have h₁ : t = dig n t a * power n a + (t % power n a + power n a * (n * (t / power n a / n))) := by
    calc
      t = _ := ht.symm
      _ = _ := by ring
  have h₂ : t % power n a + power n a * (v + n * (t / power n a / n)) =
      v * power n a + (t % power n a + power n a * (n * (t / power n a / n))) := by ring
  change t - dig n t a * power n a + v * power n a = _
  omega

lemma set_div {n : ℕ} (hn : 0 < n) (t a v : ℕ) :
    setDig n t a v / power n a = v + n * (t / power n a / n) := by
  have hp : 0 < power n a := pow_pos hn _
  rw [set_form, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]

lemma set_same {n t a v : ℕ} (hn : 0 < n) (hv : v < n) : dig n (setDig n t a v) a = v := by
  change (setDig n t a v / power n a) % n = v
  rw [set_div hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

lemma power_factor (n : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    power n b = power n a * n * n ^ (b - a - 1) := by
  change n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - a - 1)
  rw [← pow_succ, ← pow_add]
  congr 1
  omega

lemma set_other {n t a b v : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : b ≠ a) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (setDig n t a v) % power n a = t % power n a := by
      rw [set_form, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd : (power n b * n) ∣ power n a := ⟨n ^ (a - b - 1), power_factor n hb h⟩
    have hmod := congrArg (fun x : ℕ => x % (power n b * n)) hh
    simp only [Nat.mod_mod_of_dvd _ hd] at hmod
    change setDig n t a v / power n b % n = t / power n b % n
    rw [← Nat.mod_mul_right_div_self (setDig n t a v), ← Nat.mod_mul_right_div_self t, hmod]
  · have hhigh : setDig n t a v / (power n a * n) = t / (power n a * n) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, set_div hn,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
    change setDig n t a v / power n b % n = t / power n b % n
    rw [power_factor n ha h, ← Nat.div_div_eq_div_mul (setDig n t a v) (power n a * n),
      ← Nat.div_div_eq_div_mul t (power n a * n), hhigh]

lemma set_lt {n t a v r : ℕ} (hn : 0 < n) (ht : t < n ^ r) (ha : 1 ≤ a) (hr : a ≤ r) (hv : v < n) :
    setDig n t a v < n ^ r := by
  have hp : 0 < power n a := pow_pos hn _
  have he : n ^ r = power n a * n * n ^ (r - a) := by
    change n ^ r = n ^ (a - 1) * n * n ^ (r - a)
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hhi : t / power n a / n < n ^ (r - a) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hn)]
    simpa [he, Nat.mul_comm] using ht
  rw [set_form, he]
  have h₁ : t % power n a < power n a := Nat.mod_lt _ hp
  have h₂ : v + n * (t / power n a / n) + 1 ≤ n * n ^ (r - a) := by
    calc
      _ ≤ n + n * (t / power n a / n) := by omega
      _ = n * (t / power n a / n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hhi
  calc
    _ < power n a + power n a * (v + n * (t / power n a / n)) := Nat.add_lt_add_right h₁ _
    _ = power n a * (v + n * (t / power n a / n) + 1) := by ring
    _ ≤ power n a * (n * n ^ (r - a)) := Nat.mul_le_mul_left _ h₂
    _ = _ := by rw [Nat.mul_assoc]

lemma digitFin_set {n r : ℕ} (hn : 0 < n) (s : ℕ) (a : Fin r) (v : Fin n) :
    digitFin (r := r) hn (setDig n s (a.val+1) v.val) =
      Function.update (digitFin hn s) a v := by
  funext i
  by_cases h : i = a
  · subst i
    rw [Function.update_self]
    exact Fin.ext (set_same hn v.isLt)
  · rw [Function.update_of_ne h]
    apply Fin.ext
    exact set_other hn (by omega) (by omega) (fun e => h (Fin.ext (by omega))) v.isLt

lemma test_fold (p : ℕ → Bool) (l : List ℕ) (acc z : ℕ) :
    (l.foldl (fun w t => if p t then w ||| (1 <<< t) else w) acc).testBit z =
      (acc.testBit z || (l.any (fun t => p t && (t == z)))) := by
  induction l generalizing acc with
  | nil => simp
  | cons t l ih =>
    have hb : (t == z) = decide (t = z) := Bool.eq_iff_iff.mpr (by simp)
    simp only [List.foldl_cons, List.any_cons, ih]
    cases h : p t <;> simp [h, Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_assoc, hb]

lemma mask_bit (N : ℕ) (p : ℕ → Bool) (z : ℕ) :
    (maskOf N p).testBit z = (decide (z < N) && p z) := by
  rw [maskOf, test_fold]
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true_iff, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨t, h, hp, rfl⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨z, h, hp, rfl⟩

lemma mask_ext {N : ℕ} {p q : ℕ → Bool} (h : ∀ z < N, p z = q z) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro z
  by_cases hz : z < N
  · simp [mask_bit, hz, h z hz]
  · simp [mask_bit, hz]

lemma mask_full {N : ℕ} (p : ℕ → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t < N, p t = true := by
  constructor
  · intro h t ht
    have hb := congrArg (fun z : ℕ => z.testBit t) h
    simpa [mask_bit, ht] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < N
    · simp [mask_bit, ht, h t ht]
    · simp [mask_bit, ht]

lemma pairIdx_binom (u v : ℕ) : pairIdx u v = (max u v).choose 2 + min u v := by
  rw [Nat.choose_two_right]
  rfl

lemma choose_step (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma pair_range {u v n : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) : pairIdx u v < n.choose 2 := by
  have hl : min u v < max u v := by rcases lt_or_gt_of_ne hne with h | h <;> simp [min_eq_left, min_eq_right,
    max_eq_left, max_eq_right, h.le, h]
  have hh : max u v + 1 ≤ n := by omega
  rw [pairIdx_binom]
  calc
    _ < (max u v).choose 2 + max u v := Nat.add_lt_add_left hl _
    _ = _ := (choose_step _).symm
    _ ≤ _ := Nat.choose_le_choose _ hh

lemma ordered_pair_eq {u v x y : ℕ} (huv : u < v) (hxy : x < y)
    (h : pairIdx u v = pairIdx x y) : u = x ∧ v = y := by
  rw [pairIdx_binom, pairIdx_binom, min_eq_left huv.le, max_eq_right huv.le,
    min_eq_left hxy.le, max_eq_right hxy.le] at h
  have he : v = y := by
    rcases lt_trichotomy v y with h₁ | h₁ | h₁
    · have hle : (v+1).choose 2 ≤ y.choose 2 := Nat.choose_le_choose _ h₁
      rw [choose_step] at hle
      omega
    · exact h₁
    · have hle : (y+1).choose 2 ≤ v.choose 2 := Nat.choose_le_choose _ h₁
      rw [choose_step] at hle
      omega
  exact ⟨by rw [he] at h; omega, he⟩

lemma pairIdx_commute (u v : ℕ) : pairIdx u v = pairIdx v u := by
  simp [pairIdx_binom, max_comm u v, min_comm u v]

noncomputable def maskEncode {n : ℕ} (A : Fin n → Fin n → Prop) : ℕ :=
  haveI : ∀ p : Prop, Decidable p := Classical.propDecidable
  maskOf (n.choose 2) (fun z => decide (∃ u v : Fin n, u < v ∧ A u v ∧ pairIdx u.val v.val = z))

lemma maskEncode_iff {n : ℕ} (A : Fin n → Fin n → Prop)
    (hs : ∀ u v, A u v ↔ A v u) (hl : ∀ u, ¬ A u u) (u v : Fin n) :
    adj (maskEncode A) u.val v.val = true ↔ A u v := by
  classical
  have hswap (u v : Fin n) : adj (maskEncode A) u.val v.val = adj (maskEncode A) v.val u.val := by
    unfold adj
    rw [pairIdx_commute u.val v.val]
    have hb : (u.val != v.val) = (v.val != u.val) := by
      apply Bool.eq_iff_iff.mpr
      rw [bne_iff_ne,bne_iff_ne]
      exact not_congr eq_comm
    rw [hb]
  have hlt (u v : Fin n) (ht : u < v) : adj (maskEncode A) u.val v.val = true ↔ A u v := by
    have ht' : u.val < v.val := ht
    have hneq := ht'.ne
    unfold adj maskEncode
    rw [mask_bit]
    constructor
    · intro h
      have h' := (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)).2
      obtain ⟨a,b,hab,hA,he⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h'
      obtain ⟨ha,hb⟩ := ordered_pair_eq hab ht' he
      have ea : a = u := Fin.ext ha
      have eb : b = v := Fin.ext hb
      simpa [ea,eb] using hA
    · intro hA
      apply Bool.and_eq_true_iff.mpr
      refine ⟨bne_iff_ne.mpr hneq, Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · exact decide_eq_true (pair_range u.isLt v.isLt hneq)
      · exact @decide_eq_true _ (Classical.propDecidable _) ⟨u,v,ht,hA,rfl⟩
  rcases lt_trichotomy u v with h | h | h
  · exact hlt u v h
  · subst v
    simp [adj, hl]
  · rw [hs, hswap]
    exact hlt v u h

lemma threeCol_iff {n m : ℕ} (A : Fin n → Fin n → Prop)
    (hA : ∀ u v : Fin n, adj m u.val v.val = true ↔ A u v) :
    threeCol n m = true ↔ ∃ c : Fin n → Fin 3, ∀ u v, A u v → c u ≠ c v := by
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := List.any_eq_true.mp h
    let f (u : Fin n) : Fin 3 := ⟨dig 3 t (u.val+1), Nat.mod_lt _ (by decide)⟩
    refine ⟨f, fun u v hA' hEq => ?_⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp he u.val (List.mem_range.mpr u.isLt))
      v.val (List.mem_range.mpr v.isLt)
    have heq : dig 3 t (u.val+1) = dig 3 t (v.val+1) := congrArg Fin.val hEq
    simp [(hA u v).mpr hA', heq] at h
  · rintro ⟨c,hc⟩
    apply List.any_eq_true.mpr
    refine ⟨encode 3 n c, List.mem_range.mpr (encode_lt n c), ?_⟩
    apply List.all_eq_true.mpr
    intro u hu
    apply List.all_eq_true.mpr
    intro v hv
    let u' : Fin n := ⟨u,List.mem_range.mp hu⟩
    let v' : Fin n := ⟨v,List.mem_range.mp hv⟩
    have hu' := encode_dig (by decide : 0 < 3) c u'
    have hv' := encode_dig (by decide : 0 < 3) c v'
    change dig 3 (encode 3 n c) (u + 1) = (c u').val at hu'
    change dig 3 (encode 3 n c) (v + 1) = (c v').val at hv'
    rw [hu',hv']
    cases h : adj m u v
    · simp
    · have hne : (c u').val ≠ (c v').val := fun e => hc u' v' ((hA u' v').mp h) (Fin.ext e)
      simp [hne]

abbrev Isol {n : ℕ} (m : ℕ) (u : Fin n) := ∀ v : Fin n, adj m u.val v.val = false
noncomputable abbrev isolatedCount (n m : ℕ) := Nat.card {u : Fin n // Isol m u}

noncomputable def isolated_equiv (c : Block k → Bool) :
    Fin a ≃ {u : U k a b // ∀ v : U k a b, ¬ network c u v} := by
  let f (i : Fin a) : {u : U k a b // ∀ v : U k a b, ¬ network c u v} :=
    ⟨isoP i, fun v => by rcases v with u | (u | ⟨u,t⟩) <;> simp [network]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he : (isoP (k := k) (b := b) x : U k a b) = isoP y := congrArg Subtype.val h
    exact Sum.inl.inj (Sum.inr.inj he)
  · rintro ⟨u, h⟩
    rcases u with u | (u | ⟨u,t⟩)
    · obtain ⟨v,hv⟩ := no_isolates c u
      exact (h (coreP v) hv).elim
    · exact ⟨u, rfl⟩
    · have diff : ∀ x : Fin 3, ∃ y, x ≠ y := by decide +kernel
      obtain ⟨v,hv⟩ := diff t
      exact (h (triP u v) ⟨rfl,hv⟩).elim

lemma isolated_rename {n m : ℕ} (c : Block k → Bool) (e : Fin n ≃ U k a b)
    (he : ∀ u v, adj m u.val v.val = true ↔ network c (e u) (e v)) :
    isolatedCount n m = a := by
  have h (u) : Isol m u ↔ ∀ v : U k a b, ¬ network c (e u) v := by
    constructor
    · intro hi v
      obtain ⟨w,rfl⟩ := e.surjective v
      intro h
      have hh := (he u w).mpr h
      rw [hi w] at hh
      contradiction
    · intro hi v
      cases hv : adj m u.val v.val
      · rfl
      · exact (hi (e v) ((he u v).mp hv)).elim
  let f : {u : Fin n // Isol m u} ≃ {u : U k a b // ∀ v : U k a b, ¬ network c u v} :=
    { toFun := fun u => ⟨e u.val, (h u.val).mp u.property⟩
      invFun := fun v => ⟨e.symm v.val, (h _).mpr (by simpa using v.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
  exact (Nat.card_congr (f.trans (isolated_equiv c).symm)).trans (Nat.card_fin _)

lemma network_color_left (k a b : ℕ) :
    ∃ col : U k a b → Fin 3, ∀ u v, network (fun _ => false) u v → col u ≠ col v := by
  obtain ⟨f,hf⟩ := zero_colorable k
  let d : U k a b → Fin 3
    | .inl x => f x
    | .inr (.inl _) => 0
    | .inr (.inr (_,t)) => t
  refine ⟨d, fun u v h => ?_⟩
  rcases u with u | (u | ⟨u,a⟩) <;> rcases v with v | (v | ⟨v,b⟩)
  all_goals try first | exact hf _ _ h | exact h.2 | exact (False.elim h)

lemma network_color_right {d : Block k} :
    ¬ ∃ col : U k a b → Fin 3, ∀ u v, network (defect d) u v → col u ≠ col v := by
  rintro ⟨f,hf⟩
  exact charged_uncolorable d ⟨fun u => f (coreP u), fun u v h => hf (coreP u) (coreP v) h⟩

abbrev Renames (n m q : ℕ) (σ : Fin n ≃ Fin n) :=
  ∀ u v : Fin n, adj q u.val v.val = adj m (σ u).val (σ v).val

def Witness (r n m m' : ℕ) (Z : ℕ → ℕ → Prop) : Prop :=
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    (((dig n s a = dig n s b) ↔ (dig n t a = dig n t b)) ∧
     adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b))) ∧
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
      ∃ w, w < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n →
      ∃ v, v < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
  (∃ s t : ℕ, Z s t) ∧
  threeCol n m = true ∧ threeCol n m' = false

lemma bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := Bool.eq_iff_iff.mpr h

lemma label_bridge {n : ℕ} (c : Block k → Bool) (e : Fin n ≃ U k a b) (m : ℕ)
    (h : m = maskEncode (fun u v => network c (e u) (e v))) :
    ∀ u v : Fin n, adj m u.val v.val = true ↔ network c (e u) (e v) := by
  intro u v
  rw [h]
  exact maskEncode_iff _ (fun u v => network_sym c (e u) (e v)) (fun u => network_loop c (e u)) u v

lemma composed_update {n r : ℕ} {α : Type} (hn : 0 < n) (e : Fin n → α)
    (s : ℕ) (i : Fin r) (u : Fin n) :
    (fun j : Fin r => e (digitFin hn (setDig n s (i.val+1) u.val) j)) =
      Function.update (fun j => e (digitFin hn s j)) i (e u) := by
  rw [digitFin_set]
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

lemma uniform_witness (r : ℕ) :
    ∃ (n m m' : ℕ) (Z : ℕ → ℕ → Prop),
      0 < n ∧ Witness r n m m' Z ∧
      (∀ (σ : Fin n ≃ Fin n) (q : ℕ), Renames n m q σ → isolatedCount n q = 2*r+4) ∧
      (∀ (σ : Fin n ≃ Fin n) (q : ℕ), Renames n m' q σ → isolatedCount n q = 2*r+1) := by
  classical
  let K := 2*r+3
  let X := U K (2*r+4) (r+1)
  let Y := U K (2*r+1) (r+2)
  let n := Fintype.card X
  have hn' : Fintype.card Y = n := by
    dsimp only [n, X, Y]
    simp only [U, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hn : 0 < n := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨coreP (anchor 0)⟩
  let e : Fin n ≃ X := (Fintype.equivFin X).symm
  let e' : Fin n ≃ Y := (Fintype.equivFinOfCardEq hn').symm
  let root : Block K := (0,0)
  let m := maskEncode (fun u v => network (fun _ => false) (e u) (e v))
  let m' := maskEncode (fun u v => network (defect root) (e' u) (e' v))
  have eA := label_bridge (fun _ => false) e m rfl
  have eB := label_bridge (defect root) e' m' rfl
  let p (s : ℕ) (i : Fin r) := e (digitFin hn s i)
  let q (s : ℕ) (i : Fin r) := e' (digitFin hn s i)
  let Z (s t : ℕ) := s < n^r ∧ t < n^r ∧ Agreement root (p s) (q t)
  refine ⟨n,m,m',Z,hn,?_,?_,?_⟩
  · refine ⟨fun s t h => ⟨h.1,h.2.1⟩,?_,?_,?_,?_,?_,?_⟩
    · intro s t h a b ha ha' hb hb'
      let i : Fin r := ⟨a-1, by omega⟩
      let j : Fin r := ⟨b-1, by omega⟩
      have hi : i.val+1=a := by dsimp [i]; omega
      have hj : j.val+1=b := by dsimp [j]; omega
      have h' := agreement_atoms h.2.2 i j
      constructor
      · rw [← hi, ← hj]
        have ep : dig n s (i.val+1) = dig n s (j.val+1) ↔ p s i = p s j := by
          exact ⟨fun h => congrArg e (Fin.ext h), fun h => congrArg Fin.val (e.injective h)⟩
        have eq : dig n t (i.val+1) = dig n t (j.val+1) ↔ q t i = q t j := by
          exact ⟨fun h => congrArg e' (Fin.ext h), fun h => congrArg Fin.val (e'.injective h)⟩
        exact ep.trans (h'.1.trans eq.symm)
      · rw [← hi, ← hj]
        exact bool_ext ((eA (digitFin hn s i) (digitFin hn s j)).trans
          (h'.2.trans (eB (digitFin hn t i) (digitFin hn t j)).symm))
    · intro s t h a v ha ha' hv
      let i : Fin r := ⟨a-1,by omega⟩
      let u : Fin n := ⟨v,hv⟩
      have hi : i.val+1=a := by dsimp [i]; omega
      obtain ⟨w,hw⟩ := agreement_forth (a := 2*r+4) (b := r+1) (a' := 2*r+1) (b' := r+2)
        (k := 2*r+2) (by omega) (by omega) (by omega) h.2.2 i (e u)
      let w' := e'.symm w
      refine ⟨w'.val,w'.isLt,set_lt hn h.1 ha ha' hv,set_lt hn h.2.1 ha ha' w'.isLt,?_⟩
      rw [←hi]
      change Agreement root (p (setDig n s (i.val+1) u.val)) (q (setDig n t (i.val+1) w'.val))
      have hp := composed_update hn e s i u
      have hq := composed_update hn e' t i w'
      change p _ = _ at hp
      change q _ = _ at hq
      rw [hp,hq,Equiv.apply_symm_apply]
      exact hw
    · intro s t h a w ha ha' hw
      let i : Fin r := ⟨a-1,by omega⟩
      let v : Fin n := ⟨w,hw⟩
      have hi : i.val+1=a := by dsimp [i]; omega
      obtain ⟨u,hu⟩ := agreement_back (a := 2*r+4) (b := r+1) (a' := 2*r+1) (b' := r+2)
        (k := 2*r+2) (by omega) (by omega) (by omega) h.2.2 i (e' v)
      let u' := e.symm u
      refine ⟨u'.val,u'.isLt,set_lt hn h.1 ha ha' u'.isLt,set_lt hn h.2.1 ha ha' hw,?_⟩
      rw [←hi]
      change Agreement root (p (setDig n s (i.val+1) u'.val)) (q (setDig n t (i.val+1) v.val))
      have hp := composed_update hn e s i u'
      have hq := composed_update hn e' t i v
      change p _ = _ at hp
      change q _ = _ at hq
      rw [hp,hq,Equiv.apply_symm_apply]
      exact hu
    · let a₀ : Fin r → Fin n := fun _ => e.symm (coreP (anchor 0))
      let b₀ : Fin r → Fin n := fun _ => e'.symm (coreP (anchor 0))
      refine ⟨encode n r a₀,encode n r b₀,encode_lt r a₀,encode_lt r b₀,?_⟩
      change Agreement root (fun j => e (digitFin hn (encode n r a₀) j))
        (fun j => e' (digitFin hn (encode n r b₀) j))
      rw [digitFin_encode hn a₀,digitFin_encode hn b₀]
      simpa [a₀,b₀] using initial (r := r) (a := 2*r+4) (b := r+1) (a' := 2*r+1) (b' := r+2) root
    · apply (threeCol_iff _ eA).mpr
      obtain ⟨f,hf⟩ := network_color_left K (2*r+4) (r+1)
      exact ⟨f ∘ e, fun u v he => hf (e u) (e v) he⟩
    · cases h : threeCol n m'
      · rfl
      · obtain ⟨f,hf⟩ := (threeCol_iff _ eB).mp h
        have he : ∀ u v, network (defect root) u v → (f ∘ e'.symm) u ≠ (f ∘ e'.symm) v := by
          intro u v h'
          apply hf
          simpa using h'
        exact (network_color_right ⟨f ∘ e'.symm,he⟩).elim
  · intro σ z g
    have hA : ∀ u v : Fin n, adj z u.val v.val = true ↔ network (fun _ => false) ((σ.trans e) u) ((σ.trans e) v) := by
      intro u v
      rw [g u v]
      exact eA _ _
    rw [isolated_rename _ (σ.trans e) hA] <;> omega
  · intro σ z g
    have hA : ∀ u v : Fin n, adj z u.val v.val = true ↔ network (defect root) ((σ.trans e') u) ((σ.trans e') v) := by
      intro u v
      rw [g u v]
      exact eB _ _
    rw [isolated_rename _ (σ.trans e') hA] <;> omega

abbrev Rel := ℕ → Bool

abbrev relGet (s : List Rel) (i : ℕ) : Rel := s.getD (i-1) (fun _ => false)
abbrev relEx (n a : ℕ) (p : Rel) : Rel := fun t => (List.range n).any (fun v => p (setDig n t a v))
abbrev relLT (n a b : ℕ) : Rel := fun t => decide (dig n t a < dig n t b)
abbrev relE (n m a b : ℕ) : Rel := fun t => adj m (dig n t a) (dig n t b)
abbrev relAnd (p q : Rel) : Rel := fun t => p t && q t
abbrev relOr (p q : Rel) : Rel := fun t => p t || q t
abbrev relNot (p : Rel) : Rel := fun t => !p t

def logicalRule (n m : ℕ) (prv cur : List Rel) : Rule → Rel
  | .E a b => relE n m a b
  | .eq a b => fun t => dig n t a == dig n t b
  | .lt a b => relLT n a b
  | .and i j => relAnd (relGet cur i) (relGet cur j)
  | .or i j => relOr (relGet cur i) (relGet cur j)
  | .not i => relNot (relGet cur i)
  | .ex a i => relEx n a (relGet cur i)
  | .prev i => relGet prv i

def logicalRound (n m : ℕ) (rs : List Rule) (s : List Rel) : List Rel :=
  rs.foldl (fun cur rl => cur ++ [logicalRule n m s cur rl]) []

lemma any_congr (n : ℕ) (p q : ℕ → Bool) (h : ∀ i < n, p i = q i) :
    (List.range n).any p = (List.range n).any q := by
  apply bool_ext
  simp only [List.any_eq_true,List.mem_range]
  exact ⟨fun ⟨v,hv,he⟩ => ⟨v,hv,(h v hv).symm.trans he⟩,
    fun ⟨v,hv,he⟩ => ⟨v,hv,(h v hv).trans he⟩⟩

lemma mask_zero (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp [mask_bit]

lemma mask_and (N : ℕ) (p q : Rel) :
    maskOf N p &&& maskOf N q = maskOf N (relAnd p q) := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases h : t < N <;> simp [mask_bit,h]

lemma mask_or (N : ℕ) (p q : Rel) :
    maskOf N p ||| maskOf N q = maskOf N (relOr p q) := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases h : t < N <;> simp [mask_bit,h]

lemma mask_not (N : ℕ) (p : Rel) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (relNot p) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, mask_bit, mask_bit]
  by_cases h : t < N <;> cases hp : p t <;> simp [h,hp]

lemma lookup_mask (N : ℕ) (l : List Rel) (i : ℕ) :
    getRel (l.map (maskOf N)) i = maskOf N (relGet l i) := by
  unfold getRel relGet
  generalize i-1 = j
  induction l generalizing j with
  | nil => exact (mask_zero N).symm
  | cons x l ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

abbrev Bounds (a : ℕ) := 1 ≤ a ∧ a ≤ 4

lemma evaluator (n m : ℕ) (hn : 0 < n) (prv cur : List Rel) (rl : Rule)
    (hr : ∀ a i, rl = Rule.ex a i → Bounds a) :
    evalRule n 4 m (prv.map (maskOf (n^4))) (cur.map (maskOf (n^4))) rl =
      maskOf (n^4) (logicalRule n m prv cur rl) := by
  cases rl with
  | E a b | eq a b | lt a b => rfl
  | and i j => simp only [evalRule,logicalRule,lookup_mask,mask_and]
  | or i j => simp only [evalRule,logicalRule,lookup_mask,mask_or]
  | not i => simp only [evalRule,logicalRule,lookup_mask,mask_not]
  | prev i => exact lookup_mask (n^4) prv i
  | ex a i =>
    obtain ⟨ha,har⟩ := hr a i rfl
    simp only [evalRule, logicalRule, lookup_mask]
    apply mask_ext
    intro t ht
    apply any_congr
    intro v hv
    have he := set_lt hn ht ha har hv
    simp [mask_bit,he]

lemma round_bridge (n m : ℕ) (hn : 0 < n) (rs : List Rule) (s : List Rel)
    (hr : ∀ a i, Rule.ex a i ∈ rs → Bounds a) :
    PEqualNP.UniformTemplate.round n 4 m rs (s.map (maskOf (n^4))) =
      (logicalRound n m rs s).map (maskOf (n^4)) := by
  unfold PEqualNP.UniformTemplate.round logicalRound
  have gl (ls : List Rule) (hl : ∀ a i, Rule.ex a i ∈ ls → Bounds a) (cur : List Rel) :
      ls.foldl (fun acc rl => acc ++ [evalRule n 4 m (s.map (maskOf (n^4))) acc rl]) (cur.map (maskOf (n^4))) =
      (ls.foldl (fun acc rl => acc ++ [logicalRule n m s acc rl]) cur).map (maskOf (n^4)) := by
    induction ls generalizing cur with
    | nil => rfl
    | cons rl ls ih =>
      simp only [List.foldl_cons]
      have he := evaluator n m hn s cur rl (fun a i h => hl a i (h ▸ List.mem_cons_self))
      rw [he,← List.map_singleton,← List.map_append]
      exact ih (fun a i h => hl a i (List.mem_cons_of_mem _ h)) _
  exact gl rs hr []

def orderedCode : List Rule :=
  [.E 1 2, .ex 2 1, .not 2, .ex 1 1, .not 4,
   .lt 1 2, .lt 2 1, .lt 1 3, .lt 3 2, .and 8 9, .ex 3 10, .not 11, .and 6 12,
   .lt 2 3, .lt 3 1, .and 14 15, .ex 3 16, .not 17, .and 7 18,
   .prev 35, .prev 39, .and 19 21, .ex 2 22, .and 13 20, .ex 1 24,
   .ex 2 19, .ex 1 13, .not 26, .not 27, .or 23 28, .or 25 29,
   .and 30 2, .not 30, .and 33 3, .or 32 34,
   .and 31 4, .not 31, .and 37 5, .or 36 38,
   .ex 2 6, .or 40 35]

lemma code_well_formed : WellFormed 4 true orderedCode = true := by decide +kernel

lemma code_bounded : ∀ a i : ℕ, Rule.ex a i ∈ orderedCode → Bounds a := by
  intro a i h
  simp [orderedCode] at h
  omega

def logicalState (n m : ℕ) : ℕ → List Rel
  | 0 => orderedCode.map (fun _ _ => false)
  | j+1 => logicalRound n m orderedCode (logicalState n m j)

lemma iter_end (n m : ℕ) (R : List Rule) (N : ℕ) (s : List ℕ) :
    iter n 4 m R (N+1) s = PEqualNP.UniformTemplate.round n 4 m R (iter n 4 m R N s) := by
  induction N generalizing s with
  | zero => rfl
  | succ k ih =>
    change iter n 4 m R (k+1) (PEqualNP.UniformTemplate.round n 4 m R s) =
      PEqualNP.UniformTemplate.round n 4 m R (iter n 4 m R k (PEqualNP.UniformTemplate.round n 4 m R s))
    exact ih _

lemma state_bridge (n m : ℕ) (hn : 0 < n) (j : ℕ) :
    iter n 4 m orderedCode j (orderedCode.map (fun _ => 0)) =
      (logicalState n m j).map (maskOf (n^4)) := by
  induction j with
  | zero => simp [iter, logicalState, List.map_map, Function.comp_def, mask_zero]
  | succ j ih =>
    rw [iter_end, ih, round_bridge n m hn orderedCode _ code_bounded]
    rfl

abbrev prevRel (n a b : ℕ) : Rel :=
  relAnd (relLT n a b) (relNot (relEx n 3 (relAnd (relLT n a 3) (relLT n 3 b))))

abbrev recurrence (n a b : ℕ) (old neighbors : Rel) : Rel :=
  let u := relOr (relEx n b (relAnd (prevRel n b a) old)) (relNot (relEx n b (prevRel n b a)))
  relOr (relAnd u neighbors) (relAnd (relNot u) (relNot neighbors))

abbrev logicalStep (n m : ℕ) (s : List Rel) (cur : List Rel) (rl : Rule) :=
  cur ++ [logicalRule n m s cur rl]

lemma read_prefix (l t : List Rel) {i : ℕ} (h : i < l.length) :
    (l ++ t).getD i (fun _ => false) = l.getD i (fun _ => false) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

lemma read_last (l : List Rel) (p : Rel) :
    (l ++ [p]).getD l.length (fun _ => false) = p := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

lemma fold_length (n m : ℕ) (s : List Rel) (rs : List Rule) (l : List Rel) :
    (rs.foldl (logicalStep n m s) l).length = l.length + rs.length := by
  induction rs generalizing l with
  | nil => simp
  | cons rl rs ih =>
    simp only [List.foldl_cons, ih, logicalStep, List.length_append, List.length_singleton,
      List.length_cons, List.length_nil]
    omega

lemma fold_get (n m : ℕ) (s : List Rel) (rs : List Rule) (l : List Rel) {i : ℕ}
    (hi : i < l.length) :
    (rs.foldl (logicalStep n m s) l).getD i (fun _ => false) = l.getD i (fun _ => false) := by
  induction rs generalizing l with
  | nil => rfl
  | cons rl rs ih =>
    calc
      _ = (l ++ [logicalRule n m s l rl]).getD i (fun _ => false) :=
        ih _ (by simp only [List.length_append, List.length_singleton]; omega)
      _ = _ := read_prefix _ _ hi

def refs : Rule → List ℕ
  | .and i j | .or i j => [i,j]
  | .not i | .ex _ i => [i]
  | _ => []

lemma logicalRule_congr (n m : ℕ) (s l l' : List Rel) (rl : Rule)
    (h : ∀ i ∈ refs rl, relGet l i = relGet l' i) :
    logicalRule n m s l rl = logicalRule n m s l' rl := by
  cases rl with
  | and i j | or i j =>
    rw [logicalRule,logicalRule,h i (by simp [refs]),h j (by simp [refs])]
  | not i | ex a i =>
    rw [logicalRule,logicalRule,h i (by simp [refs])]
  | _ => rfl

lemma at_step (n m : ℕ) (s : List Rel) (pre tail : List Rule) (rl : Rule)
    (h : ∀ i ∈ refs rl, i-1 < pre.length) :
    relGet (logicalRound n m (pre ++ rl :: tail) s) (pre.length+1) =
      logicalRule n m s (logicalRound n m (pre ++ rl :: tail) s) rl := by
  let p := pre.foldl (logicalStep n m s) []
  let q := p ++ [logicalRule n m s p rl]
  have hp : p.length = pre.length := by simp [p,fold_length]
  have hq : q.length = pre.length+1 := by simp [q,hp]
  have he : logicalRound n m (pre ++ rl :: tail) s = tail.foldl (logicalStep n m s) q := by
    simp only [logicalRound,List.foldl_append,List.foldl_cons,p,q,logicalStep]
  rw [he]
  calc
    _ = logicalRule n m s p rl := by
      change (tail.foldl (logicalStep n m s) q).getD (pre.length+1-1) (fun _ => false) = _
      simp only [Nat.add_sub_cancel]
      rw [fold_get n m s tail q (by omega : pre.length < q.length),← hp]
      exact read_last p _
    _ = _ := by
      apply logicalRule_congr
      intro i hi
      have hpi := h i hi
      have hqi : i-1 < q.length := by omega
      change p.getD (i-1) (fun _ => false) =
        (tail.foldl (logicalStep n m s) q).getD (i-1) (fun _ => false)
      rw [fold_get n m s tail q hqi, read_prefix p _ (by omega : i-1 < p.length)]

lemma split_read (rs : List Rule) (j : ℕ) (h : j < rs.length) :
    rs = rs.take j ++ rs.getD j (.E 1 1) :: rs.drop (j+1) := by
  induction rs generalizing j with
  | nil => simp at h
  | cons x rs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      exact congrArg (List.cons x) (ih j (by simpa using h))

lemma code_refs : ∀ j : Fin 41,
    ((refs (orderedCode.getD j.val (.E 1 1))).all (fun i => decide (i-1 < j.val))) = true := by
  decide +kernel

lemma ordered_at (n m : ℕ) (s : List Rel) (i : ℕ) (hi : 0 < i) (h₄₁ : i ≤ 41)
    (rl : Rule) (ehr : orderedCode.getD (i-1) (.E 1 1) = rl) :
    relGet (logicalRound n m orderedCode s) i = logicalRule n m s (logicalRound n m orderedCode s) rl := by
  let j : Fin 41 := ⟨i-1,by omega⟩
  let pre := orderedCode.take j.val
  let tail := orderedCode.drop (j.val+1)
  have hlen : orderedCode.length = 41 := rfl
  have hp : pre.length = i-1 := by simp [pre,j,hlen]; omega
  have hs : orderedCode = pre ++ rl :: tail := by
    have h' := split_read orderedCode j.val (by rw [hlen]; exact j.isLt)
    change orderedCode = pre ++ orderedCode.getD (i-1) (.E 1 1) :: tail at h'
    rwa [ehr] at h'
  have hr (a) (ha : a ∈ refs rl) : a-1 < pre.length := by
    have he := code_refs j
    change ((refs (orderedCode.getD (i-1) (.E 1 1))).all (fun a => decide (a-1 < i-1))) = true at he
    rw [ehr] at he
    rw [hp]
    exact of_decide_eq_true (List.all_eq_true.mp he a ha)
  have h := at_step n m s pre tail rl hr
  rwa [← hs,show pre.length+1=i by omega] at h

lemma calc_even1 (n m : ℕ) (s : List Rel) :
    relGet (logicalRound n m orderedCode s) 35 =
      recurrence n 1 2 (relGet s 39) (relEx n 2 (relE n m 1 2)) := by
  simp only [logicalRule,
    ordered_at n m s 35 (by decide) (by decide) (.or 32 34) rfl,
    ordered_at n m s 34 (by decide) (by decide) (.and 33 3) rfl,
    ordered_at n m s 33 (by decide) (by decide) (.not 30) rfl,
    ordered_at n m s 32 (by decide) (by decide) (.and 30 2) rfl,
    ordered_at n m s 30 (by decide) (by decide) (.or 23 28) rfl,
    ordered_at n m s 28 (by decide) (by decide) (.not 26) rfl,
    ordered_at n m s 26 (by decide) (by decide) (.ex 2 19) rfl,
    ordered_at n m s 23 (by decide) (by decide) (.ex 2 22) rfl,
    ordered_at n m s 22 (by decide) (by decide) (.and 19 21) rfl,
    ordered_at n m s 21 (by decide) (by decide) (.prev 39) rfl,
    ordered_at n m s 19 (by decide) (by decide) (.and 7 18) rfl,
    ordered_at n m s 18 (by decide) (by decide) (.not 17) rfl,
    ordered_at n m s 17 (by decide) (by decide) (.ex 3 16) rfl,
    ordered_at n m s 16 (by decide) (by decide) (.and 14 15) rfl,
    ordered_at n m s 15 (by decide) (by decide) (.lt 3 1) rfl,
    ordered_at n m s 14 (by decide) (by decide) (.lt 2 3) rfl,
    ordered_at n m s 7 (by decide) (by decide) (.lt 2 1) rfl,
    ordered_at n m s 3 (by decide) (by decide) (.not 2) rfl,
    ordered_at n m s 2 (by decide) (by decide) (.ex 2 1) rfl,
    ordered_at n m s 1 (by decide) (by decide) (.E 1 2) rfl]

lemma calc_even2 (n m : ℕ) (s : List Rel) :
    relGet (logicalRound n m orderedCode s) 39 =
      recurrence n 2 1 (relGet s 35) (relEx n 1 (relE n m 1 2)) := by
  simp only [logicalRule,
    ordered_at n m s 39 (by decide) (by decide) (.or 36 38) rfl,
    ordered_at n m s 38 (by decide) (by decide) (.and 37 5) rfl,
    ordered_at n m s 37 (by decide) (by decide) (.not 31) rfl,
    ordered_at n m s 36 (by decide) (by decide) (.and 31 4) rfl,
    ordered_at n m s 31 (by decide) (by decide) (.or 25 29) rfl,
    ordered_at n m s 29 (by decide) (by decide) (.not 27) rfl,
    ordered_at n m s 27 (by decide) (by decide) (.ex 1 13) rfl,
    ordered_at n m s 25 (by decide) (by decide) (.ex 1 24) rfl,
    ordered_at n m s 24 (by decide) (by decide) (.and 13 20) rfl,
    ordered_at n m s 20 (by decide) (by decide) (.prev 35) rfl,
    ordered_at n m s 13 (by decide) (by decide) (.and 6 12) rfl,
    ordered_at n m s 12 (by decide) (by decide) (.not 11) rfl,
    ordered_at n m s 11 (by decide) (by decide) (.ex 3 10) rfl,
    ordered_at n m s 10 (by decide) (by decide) (.and 8 9) rfl,
    ordered_at n m s 9 (by decide) (by decide) (.lt 3 2) rfl,
    ordered_at n m s 8 (by decide) (by decide) (.lt 1 3) rfl,
    ordered_at n m s 6 (by decide) (by decide) (.lt 1 2) rfl,
    ordered_at n m s 5 (by decide) (by decide) (.not 4) rfl,
    ordered_at n m s 4 (by decide) (by decide) (.ex 1 1) rfl,
    ordered_at n m s 1 (by decide) (by decide) (.E 1 2) rfl]

lemma calc_final (n m : ℕ) (s : List Rel) :
    relGet (logicalRound n m orderedCode s) orderedCode.length =
      relOr (relEx n 2 (relLT n 1 2)) (relGet (logicalRound n m orderedCode s) 35) := by
  rw [show orderedCode.length=41 from rfl]
  simp only [logicalRule,
    ordered_at n m s 41 (by decide) (by decide) (.or 40 35) rfl,
    ordered_at n m s 40 (by decide) (by decide) (.ex 2 6) rfl,
    ordered_at n m s 6 (by decide) (by decide) (.lt 1 2) rfl]

def isol (n m u : ℕ) : Bool := !((List.range n).any (fun v => adj m u v))

def parityPrefix (P : Rel) : ℕ → Bool
  | 0 => true
  | k+1 => xor (parityPrefix P k) (P k)

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj
  rw [pairIdx_commute u v]
  have hb : (u != v) = (v != u) := by
    apply bool_ext
    rw [bne_iff_ne,bne_iff_ne]
    exact not_congr eq_comm
  rw [hb]

lemma neighbors1 {n m t : ℕ} (hn : 0 < n) :
    relEx n 2 (relE n m 1 2) t = !isol n m (dig n t 1) := by
  unfold isol
  rw [Bool.not_not]
  apply any_congr
  intro v hv
  change adj m (dig n (setDig n t 2 v) 1) (dig n (setDig n t 2 v) 2) = _
  rw [set_other hn (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : (1:ℕ) ≠ 2) hv,
    set_same hn hv]

lemma neighbors2 {n m t : ℕ} (hn : 0 < n) :
    relEx n 1 (relE n m 1 2) t = !isol n m (dig n t 2) := by
  unfold isol
  rw [Bool.not_not]
  apply any_congr
  intro v hv
  change adj m (dig n (setDig n t 1 v) 1) (dig n (setDig n t 1 v) 2) = _
  rw [set_other hn (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (by decide : (2:ℕ) ≠ 1) hv,
    set_same hn hv, adj_symm]

lemma prevRel_value {n a b t : ℕ} (hn : 0 < n)
    (ha : Bounds a) (hb : Bounds b) (ha' : a ≠ 3) (hb' : b ≠ 3) :
    prevRel n a b t = decide (dig n t a + 1 = dig n t b) := by
  let x := dig n t a
  let y := dig n t b
  have hy : y < n := Nat.mod_lt _ hn
  have hb1 : relEx n 3 (relAnd (relLT n a 3) (relLT n 3 b)) t =
      (List.range n).any (fun v => decide (x < v ∧ v < y)) := by
    apply any_congr
    intro v hv
    change (decide (dig n (setDig n t 3 v) a < dig n (setDig n t 3 v) 3) &&
      decide (dig n (setDig n t 3 v) 3 < dig n (setDig n t 3 v) b)) = _
    rw [set_other hn (by decide : 1 ≤ 3) ha.1 ha' hv, set_other hn (by decide : 1 ≤ 3) hb.1 hb' hv,
      set_same hn hv]
    exact bool_ext (by simp [x,y])
  have hb2 : (List.range n).any (fun v => decide (x < v ∧ v < y)) = decide (x+1 < y) := by
    apply bool_ext
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨v,hv,hv1,hv2⟩
      omega
    · intro h
      exact ⟨x+1,by omega,by omega,h⟩
  change (decide (x<y) && !relEx n 3 (relAnd (relLT n a 3) (relLT n 3 b)) t) = _
  rw [hb1,hb2]
  apply bool_ext
  simp only [Bool.and_eq_true_iff, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

lemma prev_at {n a b t v : ℕ} (hn : 0 < n)
    (ha : Bounds a) (hb : Bounds b) (ha' : a ≠ 3) (hb' : b ≠ 3) (hne : a ≠ b) (hv : v < n) :
    prevRel n b a (setDig n t b v) = decide (v+1 = dig n t a) := by
  rw [prevRel_value hn hb ha hb' ha', set_other hn hb.1 ha.1 hne hv, set_same hn hv]

lemma found_prev {n a b t : ℕ} (hn : 0 < n)
    (ha : Bounds a) (hb : Bounds b) (ha' : a ≠ 3) (hb' : b ≠ 3) (hne : a ≠ b) :
    relEx n b (prevRel n b a) t = decide (0 < dig n t a) := by
  let x := dig n t a
  have hx : x < n := Nat.mod_lt _ hn
  calc
    relEx n b (prevRel n b a) t = (List.range n).any (fun v => decide (v+1=x)) :=
      any_congr n _ _ (fun v hv => prev_at hn ha hb ha' hb' hne hv)
    _ = _ := by
      apply bool_ext
      simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
      constructor
      · rintro ⟨v,_,hv⟩
        omega
      · intro hp
        exact ⟨x-1,by omega,by omega⟩

lemma recurrence_value {n m a b t ell : ℕ} (hn : 0 < n)
    (ha : Bounds a) (hb : Bounds b) (ha' : a ≠ 3) (hb' : b ≠ 3) (hne : a ≠ b)
    (p ne : Rel) (hNe : ne t = !isol n m (dig n t a))
    (hOld : ∀ z < n^4, dig n z b < ell → p z = parityPrefix (isol n m) (dig n z b+1))
    (ht : t < n^4) (hx : dig n t a < ell+1) :
    recurrence n a b p ne t = parityPrefix (isol n m) (dig n t a+1) := by
  let x := dig n t a
  let B := parityPrefix (isol n m) x
  have hx' : x < n := Nat.mod_lt _ hn
  have hv : relEx n b (relAnd (prevRel n b a) p) t =
      (List.range n).any (fun v => decide (v+1=x) && B) := by
    apply any_congr
    intro v hv
    change (prevRel n b a (setDig n t b v) && p (setDig n t b v)) = _
    rw [prev_at hn ha hb ha' hb' hne hv]
    by_cases h : v+1=x
    · rw [hOld _ (set_lt hn ht hb.1 hb.2 hv) (by rw [set_same hn hv]; omega), set_same hn hv, h]
    · simp [x,h]
  have hfound : (List.range n).any (fun v => decide (v+1=x) && B) = (decide (x>0) && B) := by
    apply bool_ext
    simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨v,_,he,hB⟩
      exact ⟨by omega,hB⟩
    · rintro ⟨he,hB⟩
      exact ⟨x-1,by omega,by omega,hB⟩
  let u := relOr (relEx n b (relAnd (prevRel n b a) p)) (relNot (relEx n b (prevRel n b a)))
  have hu : u t = B := by
    change (relEx n b (relAnd (prevRel n b a) p) t || !relEx n b (prevRel n b a) t) = B
    rw [hv,hfound,found_prev hn ha hb ha' hb' hne]
    change ((decide (0 < x) && B) || !decide (0 < x)) = B
    by_cases h : x = 0
    · simp [h,B,parityPrefix]
    · have h' : 0 < x := by omega
      simp [h']
  have hxorb : ∀ a b : Bool, (a && !b || !a && b) = xor a b := by decide +kernel
  change (u t && ne t || !u t && !ne t) = _
  rw [hu,hNe,Bool.not_not,hxorb]
  rfl

lemma stable (n m : ℕ) (hn : 0 < n) (j : ℕ) :
    (∀ t < n^4, dig n t 1 < j → relGet (logicalState n m j) 35 t = parityPrefix (isol n m) (dig n t 1+1)) ∧
    (∀ t < n^4, dig n t 2 < j → relGet (logicalState n m j) 39 t = parityPrefix (isol n m) (dig n t 2+1)) := by
  induction j with
  | zero =>
    exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    constructor
    · intro t ht hx
      rw [logicalState,calc_even1]
      exact recurrence_value hn (by decide : Bounds 1) (by decide : Bounds 2)
        (by decide) (by decide) (by decide) _ _ (neighbors1 hn) ih.2 ht hx
    · intro t ht hx
      rw [logicalState,calc_even2]
      exact recurrence_value hn (by decide : Bounds 2) (by decide : Bounds 1)
        (by decide) (by decide) (by decide) _ _ (neighbors2 hn) ih.1 ht hx

lemma greater (n : ℕ) (hn : 0 < n) (t : ℕ) :
    relEx n 2 (relLT n 1 2) t = decide (dig n t 1+1 < n) := by
  let x := dig n t 1
  have he : relEx n 2 (relLT n 1 2) t = (List.range n).any (fun v => decide (x < v)) := by
    apply any_congr
    intro v hv
    change decide (dig n (setDig n t 2 v) 1 < dig n (setDig n t 2 v) 2) = _
    rw [set_other hn (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : (1:ℕ) ≠ 2) hv, set_same hn hv]
  rw [he]
  apply bool_ext
  simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h₁,h₂⟩
    omega
  · intro h
    exact ⟨x+1,h,by omega⟩

lemma parity_count (P : Rel) (n : ℕ) :
    parityPrefix P n = decide ((∑ i ∈ Finset.range n, (P i).toNat) % 2 = 0) := by
  induction n with
  | zero => simp [parityPrefix]
  | succ n ih =>
    rw [parityPrefix,ih,Finset.sum_range_succ]
    cases h : P n
    · simp [h]
    · apply bool_ext
      simp [h]
      omega

lemma isol_fin {n m : ℕ} (u : Fin n) : isol n m u.val = true ↔ Isol m u := by
  constructor
  · intro h v
    cases he : adj m u.val v.val
    · rfl
    · have hh : (List.range n).any (fun w => adj m u.val w) = true :=
        List.any_eq_true.mpr ⟨v.val,List.mem_range.mpr v.isLt,he⟩
      simp [isol,hh] at h
  · intro h
    cases he : (List.range n).any (fun w => adj m u.val w)
    · simp [isol,he]
    · obtain ⟨v,hv,ha⟩ := List.any_eq_true.mp he
      have h' : adj m u.val v = false := h ⟨v,List.mem_range.mp hv⟩
      rw [h'] at ha
      contradiction

lemma count_isol (n m : ℕ) :
    (∑ i ∈ Finset.range n, (isol n m i).toNat) = isolatedCount n m := by
  let S := (Finset.range n).filter (fun i => isol n m i = true)
  let e : ↥S ≃ {u : Fin n // Isol m u} :=
    { toFun := fun t =>
        ⟨⟨t.val,Finset.mem_range.mp (Finset.mem_filter.mp t.property).1⟩,
          (isol_fin _).mp (Finset.mem_filter.mp t.property).2⟩
      invFun := fun t => ⟨t.val.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr t.val.isLt,(isol_fin _).mpr t.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] at h
  apply Eq.trans _ h
  unfold S
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  cases he : isol n m i <;> simp [he]

lemma ordered_answer (n m : ℕ) (hn : 0 < n) :
    answer n 4 m orderedCode = decide (isolatedCount n m % 2 = 0) := by
  let J := orderedCode.length * n^4
  have hlen : orderedCode.length = 41 := rfl
  have hnJ : n ≤ J := by
    have h₀ : n ≤ n^4 := by
      calc
        n = n^1 := (pow_one _).symm
        _ ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
    dsimp [J]
    rw [hlen]
    omega
  have hJ : 0 < J := hn.trans_le hnJ
  have hJs : J = (J-1)+1 := by omega
  have last (t : ℕ) (ht : t < n^4) :
      relGet (logicalState n m J) orderedCode.length t =
        (decide (dig n t 1+1<n) || parityPrefix (isol n m) (dig n t 1+1)) := by
    have hs := (stable n m hn J).1 t ht ((Nat.mod_lt _ hn).trans_le hnJ)
    nth_rw 1 [hJs]
    rw [logicalState,calc_final]
    change (relEx n 2 (relLT n 1 2) t || relGet (logicalState n m ((J - 1)+1)) 35 t) = _
    rw [← hJs,greater n hn t,hs]
  change (getRel (iter n 4 m orderedCode J (orderedCode.map (fun _ => 0))) orderedCode.length
      == 2^(n^4)-1) = _
  rw [state_bridge n m hn J,lookup_mask]
  apply bool_ext
  rw [beq_iff_eq, mask_full, ← count_isol, ← parity_count]
  constructor
  · intro h
    let u : Fin n := ⟨n-1,by omega⟩
    let p : Fin 4 → Fin n := fun _ => u
    let t := encode n 4 p
    have ht : t < n^4 := encode_lt _ _
    have hdig : dig n t 1 = n-1 := encode_dig hn p (0 : Fin 4)
    have he := h t ht
    rw [last t ht,hdig,show n-1+1=n by omega] at he
    simpa using he
  · intro h t ht
    rw [last t ht]
    have hlt : dig n t 1 < n := Nat.mod_lt _ hn
    by_cases h' : dig n t 1+1<n
    · simp [h']
    · rw [show dig n t 1+1=n by omega,h]
      simp


namespace Invariant


open PEqualNP.UniformTemplate

theorem maskBit (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [ite_eq_left hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      rcases lt_trichotomy t N with h | h | h
      · have h' : t < N+1 := by omega
        have hn : N ≠ t := by omega
        simp [h, h', hn]
      · subst t
        simp [hp]
      · have h' : ¬ t < N+1 := by omega
        have hn : N ≠ t := by omega
        simp [h', hn, show ¬ t < N by omega]
    · rw [ite_eq_right hp, ih]
      rcases lt_trichotomy t N with h | h | h
      · simp [h, show t < N+1 by omega]
      · subst t
        simp [show p N = false by simpa using hp]
      · simp [show ¬ t < N by omega, show ¬ t < N+1 by omega]

def Rel (N M : Nat) (Z : Nat → Nat → Prop) (x y : Nat) : Prop :=
  (∀ s t, Z s t → x.testBit s = y.testBit t) ∧
  (∀ s, N ≤ s → x.testBit s = false) ∧
  (∀ t, M ≤ t → y.testBit t = false)

theorem zeroRel (N M : Nat) (Z : Nat → Nat → Prop) : Rel N M Z 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

theorem maskRel {N M : Nat} {Z : Nat → Nat → Prop}
    (hR : ∀ s t, Z s t → s < N ∧ t < M) (p q : Nat → Bool)
    (h : ∀ s t, Z s t → p s = q t) : Rel N M Z (maskOf N p) (maskOf M q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    obtain ⟨hs,ht⟩ := hR s t hz
    simpa only [maskBit, hs, ht, decide_true, Bool.true_and] using h s t hz
  · intro s hs
    simp [maskBit, Nat.not_lt.mpr hs]
  · intro t ht
    simp [maskBit, Nat.not_lt.mpr ht]

theorem unionRel {N M x y u v : Nat} {Z : Nat → Nat → Prop}
    (a : Rel N M Z x y) (b : Rel N M Z u v) : Rel N M Z (x ||| u) (y ||| v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    simp [Nat.testBit_or, a.1 s t hz, b.1 s t hz]
  · intro s hs
    simp [Nat.testBit_or, a.2.1 s hs, b.2.1 s hs]
  · intro t ht
    simp [Nat.testBit_or, a.2.2 t ht, b.2.2 t ht]

theorem interRel {N M x y u v : Nat} {Z : Nat → Nat → Prop}
    (a : Rel N M Z x y) (b : Rel N M Z u v) : Rel N M Z (x &&& u) (y &&& v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    simp [Nat.testBit_and, a.1 s t hz, b.1 s t hz]
  · intro s hs
    simp [Nat.testBit_and, a.2.1 s hs]
  · intro t ht
    simp [Nat.testBit_and, a.2.2 t ht]

theorem negRel {N M x y : Nat} {Z : Nat → Nat → Prop}
    (hR : ∀ s t, Z s t → s < N ∧ t < M) (a : Rel N M Z x y) :
    Rel N M Z ((2^N-1) ^^^ x) ((2^M-1) ^^^ y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    obtain ⟨hs,ht⟩ := hR s t hz
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hs, ht, a.1 s t hz]
  · intro s hs
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hs, a.2.1 s hs]
  · intro t ht
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr ht, a.2.2 t ht]

theorem readRel {N M : Nat} {Z : Nat → Nat → Prop} {x y : List Nat}
    (h : List.Forall₂ (Rel N M Z) x y) (i : Nat) : Rel N M Z (getRel x i) (getRel y i) := by
  unfold getRel
  generalize i - 1 = j
  induction h generalizing j with
  | nil => exact zeroRel N M Z
  | cons hr _ ih =>
    cases j with
    | zero => exact hr
    | succ j => exact ih j

theorem replaceLow (n u k v : Nat) (hn : 1 ≤ n) (hv : v < n) :
    setDig n u (k+1) v % n^(k+1) = u % n^k + n^k * v := by
  let p := n^k
  let d := (u / p) % n
  let h := (u / p) / n
  let z := u % p
  have hp : 0 < p := Nat.pow_pos hn
  have hz : z < p := Nat.mod_lt _ hp
  have splitU : u = p * (n*h) + z + d*p := calc
    u = p * (u/p) + z := (Nat.div_add_mod _ _).symm
    _ = p * (n*h+d) + z := by rw [show n*h+d = u/p from Nat.div_add_mod _ _]
    _ = _ := by ring
  have stepU : setDig n u (k+1) v = p*(n*h+v)+z := by
    simp only [setDig, dig, Nat.add_sub_cancel]
    change u - d*p + v*p = _
    conv_lhs => rw [splitU, Nat.add_sub_cancel]
    ring
  rw [stepU, Nat.mod_pow_succ]
  change (p*(n*h+v)+z)%p + p*((p*(n*h+v)+z)/p%n) = z + p*v
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz, Nat.mul_add_div hp, Nat.div_eq_of_lt hz,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem leftTotal {n n' r : Nat} {Z : Nat → Nat → Prop} (hn : 1 ≤ n)
    (hR : ∀ s t, Z s t → s < n^r ∧ t < n'^r)
    (step : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n →
      ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    (seed : ∃ s t, Z s t) (s : Nat) (hs : s < n^r) : ∃ t, Z s t := by
  have partialMatch (k : Nat) (hk : k ≤ r) : ∃ u t, Z u t ∧ u % n^k = s % n^k := by
    induction k with
    | zero =>
      obtain ⟨u,t,h⟩ := seed
      exact ⟨u,t,h,by simp [Nat.mod_one]⟩
    | succ k ih =>
      obtain ⟨u,t,h,e⟩ := ih (by omega)
      have hv : (s/n^k)%n < n := Nat.mod_lt _ hn
      obtain ⟨w,_,hw⟩ := step u t h (k+1) _ (by omega) hk hv
      refine ⟨_,_,hw,?_⟩
      rw [replaceLow n _ k _ hn hv, e, Nat.mod_pow_succ]
  obtain ⟨u,t,h,e⟩ := partialMatch r (le_refl _)
  rw [Nat.mod_eq_of_lt (hR u t h).1, Nat.mod_eq_of_lt hs] at e
  exact ⟨t,e ▸ h⟩

theorem full {N x : Nat} (hb : ∀ s, N ≤ s → x.testBit s = false) :
    x = 2^N-1 ↔ ∀ s < N, x.testBit s = true := by
  constructor
  · intro eq s hs
    simp [eq, Nat.testBit_two_pow_sub_one, hs]
  · intro ha
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hs : s < N
    · simp [ha s hs, hs]
    · simp [hb s (Nat.le_of_not_gt hs), hs]

theorem main :
    ∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
  PEqualNP.UniformTemplate.WellFormed r false rules = true →
  1 ≤ n → 1 ≤ n' →
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n' t a = PEqualNP.UniformTemplate.dig n' t b) ∧
     PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n' t a) (PEqualNP.UniformTemplate.dig n' t b))) →
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∃ s t : ℕ, Z s t) →
  ∀ k : ℕ, (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n ^ r) - 1 ↔
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r m' rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n' ^ r) - 1) := by
  intro r n n' m m' rules Z wf hn hn' ran atoms forth back seed k
  let R := Rel (n^r) (n'^r) Z
  have oneRound (p q : List Nat) (prev : List.Forall₂ R p q) :
      List.Forall₂ R (round n r m rules p) (round n' r m' rules q) := by
    have go (rs : List Rule) (j : Nat) (x y : List Nat)
        (well : wfAux r rules.length false j rs = true) (cur : List.Forall₂ R x y) :
        List.Forall₂ R (rs.foldl (fun c w => c ++ [evalRule n r m p c w]) x)
          (rs.foldl (fun c w => c ++ [evalRule n' r m' q c w]) y) := by
      induction rs generalizing j x y with
      | nil => exact cur
      | cons g gs ih =>
        rw [wfAux.eq_def, Bool.and_eq_true] at well
        have vg := well.1
        have hxy : R (evalRule n r m p x g) (evalRule n' r m' q y g) := by
          cases g with
          | E a b =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at vg
            apply maskRel ran
            intro s t h
            exact (atoms s t h a b vg.1.1 vg.1.2 vg.2.1 vg.2.2).2
          | eq a b =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at vg
            apply maskRel ran
            intro s t h
            apply Bool.eq_iff_iff.mpr
            simpa using (atoms s t h a b vg.1.1 vg.1.2 vg.2.1 vg.2.2).1
          | lt a b => simp at vg
          | and a b => exact interRel (readRel cur a) (readRel cur b)
          | or a b => exact unionRel (readRel cur a) (readRel cur b)
          | not a => exact negRel ran (readRel cur a)
          | prev a => exact readRel prev a
          | ex a i =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at vg
            apply maskRel ran
            intro s t h
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, List.mem_range]
            constructor
            · rintro ⟨v,hv,hb⟩
              obtain ⟨w,hw,rel⟩ := forth s t h a v vg.1.1 vg.1.2 hv
              exact ⟨w,hw,((readRel cur i).1 _ _ rel).symm.trans hb⟩
            · rintro ⟨w,hw,hb⟩
              obtain ⟨v,hv,rel⟩ := back s t h a w vg.1.1 vg.1.2 hw
              exact ⟨v,hv,((readRel cur i).1 _ _ rel).trans hb⟩
        exact ih (j+1) _ _ well.2 (List.rel_append cur (.cons hxy .nil))
    exact go rules 0 [] [] (Bool.and_eq_true_iff.mp wf).2 .nil
  have allRounds (l : Nat) (p q : List Nat) (h : List.Forall₂ R p q) :
      List.Forall₂ R (iter n r m rules l p) (iter n' r m' rules l q) := by
    induction l generalizing p q with
    | zero => exact h
    | succ l ih => exact ih _ _ (oneRound p q h)
  have init (rs : List Rule) : List.Forall₂ R (rs.map fun _ => 0) (rs.map fun _ => 0) := by
    induction rs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (zeroRel _ _ _) ih
  have hl := leftTotal hn ran forth seed
  have hr : ∀ t < n'^r, ∃ s, Z s t :=
    leftTotal (Z := fun t s => Z s t) hn' (fun t s h => (ran s t h).symm)
      (fun t s h a w ha har hw => back s t h a w ha har hw)
      (by obtain ⟨s,t,h⟩ := seed; exact ⟨t,s,h⟩)
  have bit := readRel (allRounds k _ _ (init rules)) rules.length
  change Rel (n^r) (n'^r) Z _ _ at bit
  rw [full bit.2.1, full bit.2.2]
  constructor
  · intro h t ht
    obtain ⟨s,hs⟩ := hr t ht
    exact (bit.1 s t hs).symm.trans (h s (ran s t hs).1)
  · intro h s hs
    obtain ⟨t,ht⟩ := hl s hs
    exact (bit.1 s t ht).trans (h t (ran s t ht).2)

end Invariant

open Finset

private abbrev Env (n r : ℕ) := Fin r → Fin n

private def pack {n r : ℕ} : Env n r ≃ Fin (n ^ r) := finFunctionFinEquiv

private theorem pack_digit {n r : ℕ} (q : Fin (n ^ r)) (a : Fin r) :
    dig n q.val (a.val+1) = (pack.symm q a).val := by
  simpa [pack,dig] using (finFunctionFinEquiv_symm_apply_val q a).symm

private theorem pack_update {n r : ℕ} (q : Fin (n ^ r)) (a : Fin r) (v : Fin n) :
    (pack (Function.update (pack.symm q) a v)).val = setDig n q.val (a.val+1) v.val := by
  let f : Env n r := pack.symm q
  let g := Function.update f a v
  have hf : ∑ j : Fin r, (f j).val * n^j.val = q.val := by
    rw [← finFunctionFinEquiv_apply]
    exact congrArg Fin.val (pack.apply_symm_apply q)
  have hg : (pack g).val = ∑ j : Fin r, (g j).val * n^j.val := finFunctionFinEquiv_apply _
  have old := sum_erase_add univ (fun j : Fin r => (f j).val * n^j.val) (mem_univ a)
  have new := sum_erase_add univ (fun j : Fin r => (g j).val * n^j.val) (mem_univ a)
  have same : (∑ j ∈ univ.erase a, (g j).val * n^j.val) =
      ∑ j ∈ univ.erase a, (f j).val * n^j.val := by
    apply sum_congr rfl
    intro j hj
    simp [g,Function.update_of_ne (mem_erase.mp hj).1]
  change (pack g).val = _
  rw [setDig,pack_digit,Nat.add_sub_cancel,← hf,← old,Nat.add_sub_cancel,hg,← new,same]
  simp [g]

private theorem bit_mask (L : ℕ) (f : ℕ → Bool) (t : ℕ) :
    (maskOf L f).testBit t = (decide (t<L) && f t) := by
  have aux (xs : List ℕ) (a : ℕ) :
      (xs.foldl (fun w i => if f i then w ||| (1 <<< i) else w) a).testBit t =
        (a.testBit t || (decide (t∈xs) && f t)) := by
    induction xs generalizing a with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldl_cons,ih]
      by_cases h : t=i
      · subst i
        cases hF : f t <;> simp [hF,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow]
      · cases hF : f i <;> simp [hF,h,Ne.symm h,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow]
  simpa [maskOf] using aux (List.range L) 0

private def Short (L b : ℕ) := ∀ t ≥ L, b.testBit t = false

private theorem full_bit (N t : ℕ) : (2^N-1).testBit t = decide (t<N) := by
  simp

private theorem full_iff {N b : ℕ} (h : Short N b) :
    b = 2^N-1 ↔ ∀ t<N, b.testBit t=true := by
  constructor
  · rintro rfl t ht
    simp [full_bit,ht]
  · intro hh
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t<N
    · simp [full_bit,ht,hh t ht]
    · rw [h t (Nat.le_of_not_gt ht)]
      simp [full_bit,ht]

private inductive Formula (r s : ℕ)
  | edge (a b : Fin r)
  | same (a b : Fin r)
  | old (j : Fin s)
  | neg (p : Formula r s)
  | both (p q : Formula r s)
  | either (p q : Formula r s)
  | someV (a : Fin r) (p : Formula r s)

private def Formula.semantics {n r s : ℕ} (m : ℕ) (R : Fin s → Env n r → Prop) (x : Env n r) :
    Formula r s → Prop
  | .edge a b => adj m (x a).val (x b).val=true
  | .same a b => x a=x b
  | .old j => R j x
  | .neg p => ¬ p.semantics m R x
  | .both p q => p.semantics m R x ∧ q.semantics m R x
  | .either p q => p.semantics m R x ∨ q.semantics m R x
  | .someV a p => ∃ v : Fin n, p.semantics m R (Function.update x a v)

private def Formula.size {r s : ℕ} : Formula r s → ℕ
  | .neg p | .someV _ p => p.size+1
  | .both p q | .either p q => p.size+q.size+1
  | _ => 1

private theorem Formula.pos {r s : ℕ} (f : Formula r s) : 0<f.size := by cases f <;> simp [size]

private def Formula.emit {r s : ℕ} (slots : Fin s → ℕ) : Formula r s → ℕ → List Rule
  | .edge a b, _ => [.E (a.val+1) (b.val+1)]
  | .same a b, _ => [.eq (a.val+1) (b.val+1)]
  | .old j, _ => [.prev (slots j)]
  | .neg p, k => p.emit slots k ++ [.not (k+p.size)]
  | .both p q, k => p.emit slots k ++ q.emit slots (k+p.size) ++ [.and (k+p.size) (k+p.size+q.size)]
  | .either p q, k => p.emit slots k ++ q.emit slots (k+p.size) ++ [.or (k+p.size) (k+p.size+q.size)]
  | .someV a p, k => p.emit slots k ++ [.ex (a.val+1) (k+p.size)]

private theorem Formula.emit_size {r s : ℕ} (slots : Fin s → ℕ) (f : Formula r s) (k : ℕ) :
    (f.emit slots k).length = f.size := by
  induction f generalizing k <;> simp_all [emit,size,Nat.add_assoc]

private def run (n r m : ℕ) (prev cur : List ℕ) (rs : List Rule) : List ℕ :=
  rs.foldl (fun out rl => out ++ [evalRule n r m prev out rl]) cur

private theorem run_add (n r m : ℕ) (prev cur : List ℕ) (p q : List Rule) :
    run n r m prev cur (p++q) = run n r m prev (run n r m prev cur p) q := by
  simp [run,List.foldl_append]

private theorem run_size (n r m : ℕ) (prev cur : List ℕ) (rs : List Rule) :
    (run n r m prev cur rs).length = cur.length+rs.length := by
  induction rs generalizing cur with
  | nil => simp [run]
  | cons a rs ih =>
    change (run n r m prev (cur ++ [_]) rs).length = _
    rw [ih]
    simp
    omega

private theorem earlier (n r m : ℕ) (prev cur : List ℕ) (rs : List Rule) {j : ℕ}
    (hj : 0<j) (h : j≤cur.length) : getRel (run n r m prev cur rs) j = getRel cur j := by
  have prefixRun (cur : List ℕ) : cur <+: run n r m prev cur rs := by
    induction rs generalizing cur with
    | nil => exact List.prefix_rfl
    | cons a rs ih => exact (List.prefix_append _ _).trans (ih _)
  obtain ⟨tl,hT⟩ := prefixRun cur
  unfold getRel
  rw [← hT]
  exact List.getD_append _ _ _ _ (by omega)

private theorem last (cur : List ℕ) (b : ℕ) : getRel (cur++[b]) (cur.length+1) = b := by
  simp only [getRel,List.getD_eq_getElem?_getD,Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem reflect {n r s m : ℕ} (prev cur : List ℕ) (slots : Fin s→ℕ)
    (R : Fin s → Env n r → Prop)
    (hR : ∀ j (q : Fin (n^r)), (getRel prev (slots j)).testBit q.val=true ↔ R j (pack.symm q))
    (f : Formula r s) (q : Fin (n^r)) :
    (getRel (run n r m prev cur (f.emit slots cur.length)) (cur.length+f.size)).testBit q.val=true ↔
      f.semantics m R (pack.symm q) := by
  induction f generalizing cur q with
  | edge a b =>
    change (getRel (cur++[evalRule n r m prev cur (.E (a.val+1) (b.val+1))])
      (cur.length+1)).testBit q.val=true ↔ _
    rw [last,evalRule,bit_mask,pack_digit,pack_digit]
    simp [q.isLt,Formula.semantics]
  | same a b =>
    change (getRel (cur++[evalRule n r m prev cur (.eq (a.val+1) (b.val+1))])
      (cur.length+1)).testBit q.val=true ↔ _
    rw [last,evalRule,bit_mask,pack_digit,pack_digit]
    simp [q.isLt,Formula.semantics,Fin.ext_iff]
  | old j =>
    change (getRel (cur++[getRel prev (slots j)]) (cur.length+1)).testBit q.val=true ↔ _
    rw [last]
    exact hR j q
  | neg p ih =>
    let C := run n r m prev cur (p.emit slots cur.length)
    have hc : C.length=cur.length+p.size := by simp [C,run_size,Formula.emit_size]
    rw [Formula.emit,run_add]
    change (getRel (C++[evalRule n r m prev C (.not (cur.length+p.size))])
        (cur.length+(p.size+1))).testBit q.val=true ↔ _
    rw [← Nat.add_assoc,← hc,last,evalRule,Nat.testBit_xor,full_bit]
    have ht := ih cur q
    change (getRel C (cur.length+p.size)).testBit q.val=true ↔ _ at ht
    rw [← hc] at ht
    simp [q.isLt,Formula.semantics,← ht]
  | both p k hp hk =>
    let C := run n r m prev cur (p.emit slots cur.length)
    have hc : C.length=cur.length+p.size := by simp [C,run_size,Formula.emit_size]
    let D := run n r m prev C (k.emit slots C.length)
    have hd : D.length=C.length+k.size := by simp [D,run_size,Formula.emit_size]
    rw [Formula.emit,run_add,run_add,← hc]
    change (getRel (D++[evalRule n r m prev D (.and C.length (C.length+k.size))])
      (cur.length+(p.size+k.size+1))).testBit q.val=true ↔ _
    rw [← Nat.add_assoc,← Nat.add_assoc,← hc,← hd,last,evalRule,Nat.testBit_and,Bool.and_eq_true]
    rw [earlier n r m prev C (k.emit slots C.length) (by rw [hc]; have := p.pos; omega) le_rfl]
    exact and_congr (by simpa only [hc] using hp cur q) (by simpa only [hd] using hk C q)
  | either p k hp hk =>
    let C := run n r m prev cur (p.emit slots cur.length)
    have hc : C.length=cur.length+p.size := by simp [C,run_size,Formula.emit_size]
    let D := run n r m prev C (k.emit slots C.length)
    have hd : D.length=C.length+k.size := by simp [D,run_size,Formula.emit_size]
    rw [Formula.emit,run_add,run_add,← hc]
    change (getRel (D++[evalRule n r m prev D (.or C.length (C.length+k.size))])
      (cur.length+(p.size+k.size+1))).testBit q.val=true ↔ _
    rw [← Nat.add_assoc,← Nat.add_assoc,← hc,← hd,last,evalRule,Nat.testBit_or,Bool.or_eq_true]
    rw [earlier n r m prev C (k.emit slots C.length) (by rw [hc]; have := p.pos; omega) le_rfl]
    exact or_congr (by simpa only [hc] using hp cur q) (by simpa only [hd] using hk C q)
  | someV a p ih =>
    let C := run n r m prev cur (p.emit slots cur.length)
    have hc : C.length=cur.length+p.size := by simp [C,run_size,Formula.emit_size]
    rw [Formula.emit,run_add]
    change (getRel (C++[evalRule n r m prev C (.ex (a.val+1) (cur.length+p.size))])
      (cur.length+(p.size+1))).testBit q.val=true ↔ _
    rw [← Nat.add_assoc,← hc,last,evalRule,bit_mask]
    simp only [q.isLt,decide_true,Bool.true_and,List.any_eq_true,List.mem_range,Formula.semantics]
    constructor
    · rintro ⟨v,hv,hbit⟩
      let z := pack (Function.update (pack.symm q) a (⟨v,hv⟩ : Fin n))
      have hz : z.val = setDig n q.val (a.val+1) v := pack_update q a _
      rw [← hz,hc] at hbit
      exact ⟨⟨v,hv⟩,by simpa [z] using (ih cur z).mp hbit⟩
    · rintro ⟨v,hv⟩
      let z := pack (Function.update (pack.symm q) a v)
      have hz : z.val = setDig n q.val (a.val+1) v.val := pack_update q a v
      refine ⟨v.val,v.isLt,?_⟩
      rw [← hz,hc]
      exact (ih cur z).mpr (by simpa [z] using hv)

private def total {r s : ℕ} (F : List (Formula r s)) : ℕ := (F.map Formula.size).sum

private def endAt {r s : ℕ} : List (Formula r s) → ℕ → ℕ
  | [], _ => 0
  | f::_, 0 => f.size
  | f::F, i+1 => f.size + endAt F i

private def program {r s : ℕ} (slots : Fin s → ℕ) : List (Formula r s) → ℕ → List Rule
  | [], _ => []
  | f::fs, k => f.emit slots k ++ program slots fs (k+f.size)

private theorem program_size {r s : ℕ} (slots : Fin s → ℕ) (F : List (Formula r s)) (k : ℕ) :
    (program slots F k).length = total F := by
  induction F generalizing k with
  | nil => rfl
  | cons f F ih => simp [program,Formula.emit_size,ih,total]

private theorem bounds_end {r s : ℕ} (F : List (Formula r s)) (j : ℕ) (h : j<F.length) :
    0<endAt F j ∧ endAt F j ≤ total F := by
  induction F generalizing j with
  | nil => simp at h
  | cons f F ih =>
    cases j with
    | zero =>
      exact ⟨f.pos,Nat.le_add_right _ _⟩
    | succ j =>
      obtain ⟨hp,hl⟩ := ih j (Nat.lt_of_succ_lt_succ h)
      change 0<f.size+endAt F j ∧ f.size+endAt F j≤f.size+total F
      omega

private theorem end_at_tail {r s : ℕ} (F : List (Formula r s)) (f : Formula r s) :
    endAt (F++[f]) F.length = total (F++[f]) := by
  induction F with
  | nil => simp [endAt,total]
  | cons p F ih =>
    change p.size + endAt (F++[f]) F.length = p.size+total (F++[f])
    rw [ih]

private theorem size_le_total {r s : ℕ} (F : List (Formula r s)) : F.length ≤ total F := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    have := f.pos
    change F.length+1 ≤ f.size + total F
    omega

private theorem program_bit {n r s m : ℕ} (prev cur : List ℕ) (slots : Fin s→ℕ)
    (R : Fin s → Env n r → Prop)
    (hR : ∀ j (q : Fin (n^r)), (getRel prev (slots j)).testBit q.val=true ↔ R j (pack.symm q))
    (F : List (Formula r s)) {j : ℕ} {f : Formula r s} (hj : F[j]?=some f) (q : Fin (n^r)) :
    (getRel (run n r m prev cur (program slots F cur.length)) (cur.length+endAt F j)).testBit q.val=true ↔
      f.semantics m R (pack.symm q) := by
  induction F generalizing cur j with
  | nil => simp at hj
  | cons p F ih =>
    let C := run n r m prev cur (p.emit slots cur.length)
    have hc : C.length=cur.length+p.size := by simp [C,run_size,Formula.emit_size]
    rw [program,run_add,← hc]
    cases j with
    | zero =>
      have he : p=f := by simpa using hj
      subst f
      change (getRel (run n r m prev C (program slots F C.length))
          (cur.length+p.size)).testBit q.val=true ↔ _
      rw [← hc,earlier _ _ _ _ _ _ (hc ▸ (Nat.lt_of_lt_of_le p.pos (Nat.le_add_left _ _))) le_rfl]
      rw [hc]
      exact reflect prev cur slots R hR p q
    | succ j =>
      have hj' : F[j]?=some f := by simpa using hj
      change (getRel (run n r m prev C (program slots F C.length))
          (cur.length+(p.size+endAt F j))).testBit q.val=true ↔ _
      rw [← Nat.add_assoc,← hc]
      exact ih C hj'

private theorem wf_append (r d k : ℕ) (A B : List Rule) :
    wfAux r d false k (A++B) = (wfAux r d false k A && wfAux r d false (k+A.length) B) := by
  induction A generalizing k with
  | nil => simp [wfAux]
  | cons a A ih =>
    cases a <;> simp [wfAux,ih,Bool.and_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem formula_wf {r s d : ℕ} (slots : Fin s → ℕ)
    (h : ∀ i, 1 ≤ slots i ∧ slots i ≤ d) (f : Formula r s) (k : ℕ) :
    wfAux r d false k (f.emit slots k)=true := by
  induction f generalizing k with
  | edge a b => simp [Formula.emit,wfAux,Nat.succ_le_of_lt a.isLt,Nat.succ_le_of_lt b.isLt]
  | same a b => simp [Formula.emit,wfAux,Nat.succ_le_of_lt a.isLt,Nat.succ_le_of_lt b.isLt]
  | old j => simp [Formula.emit,wfAux,h j]
  | neg f ih =>
    have hp := f.pos
    simp [Formula.emit,wf_append,Formula.emit_size,wfAux,ih,show 1≤k+f.size by omega]
  | someV a f ih =>
    have hp := f.pos
    simp [Formula.emit,wf_append,Formula.emit_size,wfAux,ih,Nat.succ_le_of_lt a.isLt,show 1≤k+f.size by omega]
  | both p q hp hq =>
    have p0 := p.pos
    simp [Formula.emit,wf_append,Formula.emit_size,wfAux,hp,hq,Nat.add_assoc,
      show 1≤k+p.size by omega,show 1≤k+(p.size+q.size) by omega,show k+p.size≤k+(p.size+q.size) by omega]
  | either p q hp hq =>
    have p0 := p.pos
    simp [Formula.emit,wf_append,Formula.emit_size,wfAux,hp,hq,Nat.add_assoc,
      show 1≤k+p.size by omega,show 1≤k+(p.size+q.size) by omega,show k+p.size≤k+(p.size+q.size) by omega]

private theorem program_wf {r s d : ℕ} (slots : Fin s → ℕ) (h : ∀ i, 1 ≤ slots i ∧ slots i ≤ d)
    (F : List (Formula r s)) (k : ℕ) : wfAux r d false k (program slots F k)=true := by
  induction F generalizing k with
  | nil => rfl
  | cons f F ih => simp [program,wf_append,Formula.emit_size,formula_wf slots h,ih]

private def ShortList (L : ℕ) (B : List ℕ) := ∀ x∈B, Short L x

private theorem short_get {L : ℕ} {B : List ℕ} (h : ShortList L B) (j : ℕ) :
    Short L (getRel B j) := by
  unfold getRel
  by_cases hj : j-1<B.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    intro t _
    simp

private theorem short_run {n r m : ℕ} (prev cur : List ℕ) (rs : List Rule)
    (hp : ShortList (n^r) prev) (hc : ShortList (n^r) cur) : ShortList (n^r) (run n r m prev cur rs) := by
  induction rs generalizing cur with
  | nil => exact hc
  | cons f rs ih =>
    have hF : Short (n^r) (evalRule n r m prev cur f) := by
      intro t ht
      have hprev (j : ℕ) := short_get hp j t ht
      have hcur (j : ℕ) := short_get hc j t ht
      cases f <;> simp [evalRule,bit_mask,full_bit,not_lt.mpr ht,hprev,hcur,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
    apply ih
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hc x h
    · obtain rfl := List.mem_singleton.mp h
      exact hF

private def OrList {r s : ℕ} (zero : Fin r) (L : List (Formula r s)) : Formula r s :=
  L.foldr .either (.neg (.same zero zero))

private def AndList {r s : ℕ} (zero : Fin r) (L : List (Formula r s)) : Formula r s :=
  L.foldr .both (.same zero zero)

private theorem eval_or {n r s m : ℕ} (zero : Fin r) (R : Fin s → Env n r → Prop) (x : Env n r)
    (L : List (Formula r s)) :
    (OrList zero L).semantics m R x ↔ ∃ f∈L, f.semantics m R x := by
  induction L with
  | nil => simp [OrList,Formula.semantics]
  | cons a L ih =>
    change a.semantics m R x ∨ (OrList zero L).semantics m R x ↔ _
    simp [ih]

private theorem eval_and {n r s m : ℕ} (zero : Fin r) (R : Fin s → Env n r → Prop) (x : Env n r)
    (L : List (Formula r s)) :
    (AndList zero L).semantics m R x ↔ ∀ f∈L, f.semantics m R x := by
  induction L with
  | nil => simp [AndList,Formula.semantics]
  | cons a L ih =>
    change a.semantics m R x ∧ (AndList zero L).semantics m R x ↔ _
    simp [ih]

private def renameBy {n r : ℕ} (σ : Fin n ≃ Fin n) : Env n r ≃ Env n r where
  toFun x := σ ∘ x
  invFun x := σ.symm ∘ x
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private def renEq {n r : ℕ} (σ : Fin n ≃ Fin n) : Fin (n^r) ≃ Fin (n^r) :=
  pack.symm.trans ((renameBy σ).trans pack)

private theorem digit_ren {n r : ℕ} (σ : Fin n ≃ Fin n) (q : Fin (n^r)) (a : Fin r) :
    pack.symm (renEq σ q) a = σ (pack.symm q a) := by
  simp [renEq, renameBy]

private theorem update_ren {n r : ℕ} (σ : Fin n ≃ Fin n) (q : Fin (n^r)) (a : Fin r) (v : Fin n) :
    (renEq σ (pack (Function.update (pack.symm q) a v))).val =
      setDig n (renEq σ q).val (a.val+1) (σ v).val := by
  rw [← pack_update (renEq σ q) a (σ v)]
  apply congrArg Fin.val
  apply pack.symm.injective
  funext i
  rw [digit_ren, pack.symm_apply_apply, pack.symm_apply_apply]
  by_cases h : i = a
  · subst i; simp
  · simp only [Function.update_of_ne h, digit_ren]

theorem unordered_renamed {r n m m' : ℕ} {Z : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (H : Witness r n m m' Z)
    (σ τ : Fin n ≃ Fin n) (q q' : ℕ) (e : Renames n m q σ) (e' : Renames n m' q' τ)
    (L : List Rule) (wf : WellFormed r false L = true) : answer n r q L = answer n r q' L := by
  classical
  obtain ⟨ran,atoms,forth,back,seed,_,_⟩ := H
  let rel (u v : ℕ) :=
    ∃ hu : u<n^r, ∃ hv : v<n^r, Z (renEq σ ⟨u,hu⟩).val (renEq τ ⟨v,hv⟩).val
  have B (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ r) : a-1 < r := by omega
  have pos (a : ℕ) (ha : 1 ≤ a) : a-1+1=a := by omega
  have size (u v : ℕ) (h : rel u v) : u<n^r ∧ v<n^r := by
    obtain ⟨hu,hv,_⟩ := h
    exact ⟨hu,hv⟩
  have atomic (u v : ℕ) (h : rel u v) (a b : ℕ) (ha : 1≤a) (ha' : a≤r) (hb : 1≤b) (hb' : b≤r) :
      ((dig n u a = dig n u b ↔ dig n v a = dig n v b) ∧
       adj q (dig n u a) (dig n u b) = adj q' (dig n v a) (dig n v b)) := by
    obtain ⟨hu,hv,h⟩ := h
    let x : Fin (n^r) := ⟨u,hu⟩
    let y : Fin (n^r) := ⟨v,hv⟩
    let i : Fin r := ⟨a-1, B a ha ha'⟩
    let j : Fin r := ⟨b-1, B b hb hb'⟩
    have hi : i.val+1=a := pos a ha
    have hj : j.val+1=b := pos b hb
    have H := atoms (renEq σ x).val (renEq τ y).val h a b ha ha' hb hb'
    rw [← hi, ← hj] at H ⊢
    change (((dig n x.val (i.val+1) = dig n x.val (j.val+1)) ↔
      (dig n y.val (i.val+1) = dig n y.val (j.val+1))) ∧
      adj q (dig n x.val (i.val+1)) (dig n x.val (j.val+1)) =
      adj q' (dig n y.val (i.val+1)) (dig n y.val (j.val+1)))
    simp only [pack_digit, digit_ren] at H ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← Fin.ext_iff, σ.injective.eq_iff, τ.injective.eq_iff] using H.1
    · exact (e _ _).trans (H.2.trans (e' _ _).symm)
  have stepS (u v : ℕ) (h : rel u v) (a w : ℕ) (ha : 1≤a) (ha' : a≤r) (hw : w<n) :
      ∃ z<n, rel (setDig n u a w) (setDig n v a z) := by
    obtain ⟨hu,hv,h⟩ := h
    let i : Fin r := ⟨a-1,B a ha ha'⟩
    let x : Fin (n^r) := ⟨u,hu⟩
    let y : Fin (n^r) := ⟨v,hv⟩
    let w' : Fin n := ⟨w,hw⟩
    obtain ⟨z,hz,hpair⟩ := forth (renEq σ x).val (renEq τ y).val h a (σ w').val ha ha' (σ w').isLt
    let z' := τ.symm ⟨z,hz⟩
    let xu := pack (Function.update (pack.symm x) i w')
    let yv := pack (Function.update (pack.symm y) i z')
    have hi : i.val+1=a := pos a ha
    have ex : xu.val = setDig n u a w := (pack_update x i w').trans (by rw [hi])
    have ey : yv.val = setDig n v a z'.val := (pack_update y i z').trans (by rw [hi])
    have pair : Z (renEq σ xu).val (renEq τ yv).val := by
      dsimp only [xu,yv]
      rw [update_ren,update_ren,hi,Equiv.apply_symm_apply]
      exact hpair
    exact ⟨z'.val,z'.isLt,ex ▸ ey ▸ ⟨xu.isLt,yv.isLt,pair⟩⟩
  have stepT (u v : ℕ) (h : rel u v) (a z : ℕ) (ha : 1≤a) (ha' : a≤r) (hz : z<n) :
      ∃ w<n, rel (setDig n u a w) (setDig n v a z) := by
    obtain ⟨hu,hv,h⟩ := h
    let i : Fin r := ⟨a-1,B a ha ha'⟩
    let x : Fin (n^r) := ⟨u,hu⟩
    let y : Fin (n^r) := ⟨v,hv⟩
    let z' : Fin n := ⟨z,hz⟩
    obtain ⟨w,hw,hpair⟩ := back (renEq σ x).val (renEq τ y).val h a (τ z').val ha ha' (τ z').isLt
    let w' := σ.symm ⟨w,hw⟩
    let xu := pack (Function.update (pack.symm x) i w')
    let yv := pack (Function.update (pack.symm y) i z')
    have hi : i.val+1=a := pos a ha
    have ex : xu.val = setDig n u a w'.val := (pack_update x i w').trans (by rw [hi])
    have ey : yv.val = setDig n v a z := (pack_update y i z').trans (by rw [hi])
    have pair : Z (renEq σ xu).val (renEq τ yv).val := by
      dsimp only [xu,yv]
      rw [update_ren,update_ren,hi,Equiv.apply_symm_apply]
      exact hpair
    exact ⟨w'.val,w'.isLt,ex ▸ ey ▸ ⟨xu.isLt,yv.isLt,pair⟩⟩
  have nonempty : ∃ u v, rel u v := by
    obtain ⟨u,v,h⟩ := seed
    let x := (renEq (r := r) σ).symm ⟨u,(ran u v h).1⟩
    let y := (renEq (r := r) τ).symm ⟨v,(ran u v h).2⟩
    refine ⟨x.val,y.val,x.isLt,y.isLt,?_⟩
    change Z (renEq σ x).val (renEq τ y).val
    simpa [x,y] using h
  have final := Invariant.main r n n q q' L rel wf hn hn size atomic stepS stepT nonempty (L.length * n^r)
  unfold answer
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using final

private def idx {k w : ℕ} (h : k<w) (i : Fin k) : Fin w := ⟨i.val,(i.isLt.trans h)⟩
private def zeroIndex {k w : ℕ} (h : k<w) : Fin w := ⟨0,by omega⟩
private def extraIndex {k w : ℕ} (h : k<w) : Fin w := ⟨k,h⟩

private def allIsol {k w : ℕ} (h : k<w) : Formula w 0 :=
  let z := zeroIndex h
  let v := extraIndex h
  AndList z ((List.finRange k).map (fun i =>
    .both (.neg (.someV v (.edge (idx h i) v)))
      (AndList z ((List.finRange k).map (fun j =>
        if i=j then .same z z else .neg (.same (idx h i) (idx h j)))))))

private def vars {k w : ℕ} (h : k<w) := (List.finRange k).map (idx h)

private def countFormula {k w : ℕ} (h : k<w) : Formula w 0 :=
  (vars h).foldr Formula.someV (allIsol h)

private theorem allIsol_test {k w n m : ℕ} (h : k<w) (x : Env n w) :
    (allIsol h).semantics m (fun j : Fin 0 => j.elim0) x ↔
      ((∀ i : Fin k, Isol m (x (idx h i))) ∧ Function.Injective (fun i => x (idx h i))) := by
  classical
  unfold allIsol
  simp only [eval_and, List.mem_map, List.mem_finRange, true_and, forall_exists_index, and_imp]
  have fresh (i : Fin k) : idx h i ≠ extraIndex h := fun e =>
    (Nat.ne_of_lt i.isLt) (congrArg Fin.val e)
  have a (i : Fin k) :
      (Formula.neg (.someV (extraIndex h) (.edge (idx h i) (extraIndex h)))).semantics m
          (fun j : Fin 0 => j.elim0) x ↔ Isol m (x (idx h i)) := by
    simp only [Formula.semantics, Function.update_of_ne (fresh i), Function.update_self, not_exists]
    exact forall_congr' (fun _ => by simp)
  constructor
  · intro F
    refine ⟨fun i => (a i).mp (F _ i rfl).1, ?_⟩
    intro i j e
    by_contra ne
    have M := (F _ i rfl).2
    have z := (eval_and _ _ _ _).mp M _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
    simp [ne, Formula.semantics, e] at z
  · rintro ⟨ha,hb⟩ _ i rfl
    refine ⟨(a i).mpr (ha i), (eval_and _ _ _ _).mpr ?_⟩
    intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    by_cases eq : i=j
    · simp [eq,Formula.semantics]
    · simpa [eq,Formula.semantics] using (fun e => eq (hb e) : x (idx h i) ≠ x (idx h j))

private theorem quantify {w n m : ℕ} (L : List (Fin w)) (f : Formula w 0) (x : Env n w) :
    (L.foldr Formula.someV f).semantics m (fun j : Fin 0 => j.elim0) x ↔
      ∃ y : Env n w, f.semantics m (fun j : Fin 0 => j.elim0) y ∧
        ∀ a, a∉L → y a = x a := by
  classical
  induction L generalizing x with
  | nil =>
    refine ⟨fun h => ⟨x,h,by simp⟩,?_⟩
    rintro ⟨y,h,hy⟩
    have e : y=x := funext (fun a => hy a (by simp))
    exact e ▸ h
  | cons a L ih =>
    simp only [List.foldr_cons, Formula.semantics, ih]
    constructor
    · rintro ⟨v,y,hy,e⟩
      exact ⟨y,hy,fun b hb => (e b (fun h => hb (List.mem_cons_of_mem _ h))).trans
        (Function.update_of_ne (fun h => hb (List.mem_cons.mpr (.inl h))) _ _)⟩
    · rintro ⟨y,h,e⟩
      refine ⟨y a,y,h,fun b hb => ?_⟩
      by_cases q : b=a
      · subst b; simp
      · rw [Function.update_of_ne q]
        exact e b (fun h => (List.mem_cons.mp h).elim q hb)

private theorem countFormula_test {k w n m : ℕ} (h : k<w) (x : Env n w) :
    (countFormula h).semantics m (fun j : Fin 0 => j.elim0) x ↔ k ≤ isolatedCount n m := by
  classical
  let I := {u : Fin n // Isol m u}
  letI : Fintype I := Fintype.ofFinite I
  have card : Fintype.card I = isolatedCount n m := (Nat.card_eq_fintype_card (α := I)).symm
  rw [countFormula, quantify, ← card]
  constructor
  · rintro ⟨y,hy,_⟩
    obtain ⟨iso,inj⟩ := (allIsol_test h y).mp hy
    let e (i : Fin k) : I := ⟨y (idx h i),iso i⟩
    have en : Function.Injective e := fun _ _ h => inj (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective e en
  · intro le
    let f : Fin k → I := fun i => (Fintype.equivFin I).symm (Fin.castLE le i)
    have fi : Function.Injective f := by
      intro u v e
      have z : Fin.castLE le u = Fin.castLE le v := (Fintype.equivFin I).symm.injective e
      exact Fin.ext (congrArg (fun z : Fin (Fintype.card I) => z.val) z)
    let y (a : Fin w) : Fin n := if ha : a.val<k then (f ⟨a.val,ha⟩).val else x a
    have form (i : Fin k) : y (idx h i) = (f i).val := by
      change (if b : i.val<k then (f ⟨i.val,b⟩).val else x (idx h i)) = _
      rw [dif_pos i.isLt]
    refine ⟨y, (allIsol_test h y).mpr ⟨fun i => form i ▸ (f i).property, ?_⟩, ?_⟩
    · intro i j e
      apply fi
      apply Subtype.ext
      simpa only [form] using e
    · intro a e
      have off : ¬ a.val<k := by
        intro lt
        exact e (List.mem_map.mpr ⟨⟨a.val,lt⟩, List.mem_finRange _, Fin.ext rfl⟩)
      exact dif_neg off

private def countRules {k w : ℕ} (h : k<w) : List Rule :=
  (countFormula h).emit (fun j : Fin 0 => j.elim0) 0

private theorem size_count {k w : ℕ} (h : k<w) : (countRules h).length = (countFormula h).size :=
  Formula.emit_size _ _ _

private theorem wf_count {k w : ℕ} (h : k<w) : WellFormed w false (countRules h) = true := by
  unfold WellFormed
  have positive : 0 < (countRules h).length := by rw [size_count]; exact Formula.pos _
  have nonempty : countRules h ≠ [] := by intro e; simp [e] at positive
  simp only [List.isEmpty_iff, Bool.not_eq_true', Bool.and_eq_true_iff]
  exact ⟨by simpa using nonempty, formula_wf _ (fun j : Fin 0 => j.elim0) _ _⟩

private theorem iter_last (n w m : ℕ) (L : List Rule) (j : ℕ) (s : List ℕ) :
    iter n w m L (j+1) s = UniformTemplate.round n w m L (iter n w m L j s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih (UniformTemplate.round n w m L s)

private theorem countAnswer {k w n m : ℕ} (h : k<w) (hn : 0<n) :
    answer n w m (countRules h) = decide (k ≤ isolatedCount n m) := by
  let F := countFormula h
  let L := countRules h
  let clock := L.length * n^w
  have pp : 0 < clock := Nat.mul_pos (by rw [size_count]; exact F.pos) (pow_pos hn _)
  have allShort (i : ℕ) (s : List ℕ) (hs : ShortList (n^w) s) :
      ShortList (n^w) (iter n w m L i s) := by
    induction i generalizing s with
    | zero => exact hs
    | succ i ih =>
      exact ih _ (short_run s [] L hs (by simp [ShortList]))
  let start := L.map fun _ => (0:ℕ)
  have startShort : ShortList (n^w) start := by
    intro x hx
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hx
    subst x
    intro t _
    simp
  let s := iter n w m L (clock-1) start
  have hS := allShort (clock-1) start startShort
  have he : iter n w m L clock start = round n w m L s := by
    have hs : clock = (clock-1)+1 := by omega
    nth_rw 1 [hs]
    exact iter_last n w m L (clock-1) start
  have sz : L.length = F.size := size_count h
  have test (t : ℕ) (ht : t<n^w) :
      (getRel (round n w m L s) L.length).testBit t = true ↔ k ≤ isolatedCount n m := by
    let q : Fin (n^w) := ⟨t,ht⟩
    have z := reflect (s := 0) (m := m) s [] (fun j : Fin 0 => j.elim0)
      (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) F q
    have z' : (getRel (round n w m L s) L.length).testBit t = true ↔
        F.semantics m (fun j : Fin 0 => j.elim0) (pack.symm q) := by
      simpa only [UniformTemplate.round, run, L, countRules, sz, q, List.length_nil, zero_add,
        Formula.emit_size] using z
    exact z'.trans (countFormula_test h (pack.symm q))
  have bounded : Short (n^w) (getRel (UniformTemplate.round n w m L s) L.length) :=
    short_get (short_run (m := m) s [] L hS (by simp [ShortList])) L.length
  change (getRel (iter n w m L clock start) L.length == 2^(n^w)-1) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, he]
  change getRel (round n w m L s) L.length = 2^(n^w)-1 ↔ _
  rw [full_iff bounded]
  exact ⟨fun e => (test 0 (pow_pos hn _)).mp (e 0 (pow_pos hn _)), fun e t ht => (test t ht).mpr e⟩

end PEqualNP.Outside.L_lib_30700_aux

theorem PEqualNP.Outside.L_lib_30700 :
    ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 4 true rules = true ∧
  ∀ r : ℕ, 1 ≤ r →
    ∃ (n m m' : ℕ), 1 ≤ n ∧
      PEqualNP.UniformTemplate.threeCol n m = true ∧ PEqualNP.UniformTemplate.threeCol n m' = false ∧
      (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n 4 m2 rules = true) ∧
      (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m' (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n 4 m2 rules = false) ∧
      (∀ (σ τ : Fin n ≃ Fin n) (m2 m3 : ℕ) (L : List PEqualNP.UniformTemplate.Rule),
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m (σ u).val (σ v).val) →
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m3 u.val v.val = PEqualNP.UniformTemplate.adj m' (τ u).val (τ v).val) →
        PEqualNP.UniformTemplate.WellFormed r false L = true → PEqualNP.UniformTemplate.answer n r m2 L = PEqualNP.UniformTemplate.answer n r m3 L) ∧
      (∃ L : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (24 * r + 47) false L = true ∧
        (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
          (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n (24 * r + 47) m2 L = true) ∧
        (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
          (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m' (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n (24 * r + 47) m2 L = false)) := by
  classical
  refine ⟨L_lib_30700_aux.orderedCode,L_lib_30700_aux.code_well_formed,?_⟩
  intro r _
  obtain ⟨n,m,m',Z,hn,H,hL,hR⟩ := L_lib_30700_aux.uniform_witness r
  refine ⟨n,m,m',hn,H.2.2.2.2.2.1,H.2.2.2.2.2.2,?_,?_,?_,?_⟩
  · intro σ q h
    rw [L_lib_30700_aux.ordered_answer n q hn,hL σ q h]
    have e : (2*r+4) % 2 = 0 := by omega
    simp [e]
  · intro σ q h
    rw [L_lib_30700_aux.ordered_answer n q hn,hR σ q h]
    have e : (2*r+1) % 2 = 1 := by omega
    simp [e]
  · intro σ τ q q' L e e' wf
    exact L_lib_30700_aux.unordered_renamed hn H σ τ q q' e e' L wf
  · have v : 2*r+4 < 24*r+47 := by omega
    refine ⟨L_lib_30700_aux.countRules v,L_lib_30700_aux.wf_count v,?_,?_⟩
    · intro σ q h
      rw [L_lib_30700_aux.countAnswer v hn,hL σ q h]
      simp
    · intro σ q h
      rw [L_lib_30700_aux.countAnswer v hn,hR σ q h]
      have e : ¬ 2*r+4 ≤ 2*r+1 := by omega
      simp [e]
