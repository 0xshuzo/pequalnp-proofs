import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace PEqualNP.Outside.L_lib_25651

open Finset Real

def dist {r : Nat} (x y : Fin r → Bool) := (univ.filter (fun j => x j ≠ y j)).card

def score {r : Nat} (x y : Fin r → Bool) : ℝ := 2 * (dist x y : ℝ) - r

theorem score_symm {r : Nat} (x y : Fin r → Bool) : score x y = score y x := by
  simp only [score, dist, ne_comm (a := x _) (b := y _)]

theorem mass {r : Nat} (a : ℝ) (x : Fin r → Bool) :
    ∑ y : Fin r → Bool, exp (a * score x y) = (2 * cosh a)^r := by
  classical
  let f (j : Fin r) (b : Bool) := if x j ≠ b then a else -a
  have hs (y : Fin r → Bool) : a * score x y = ∑ j, f j (y j) := by
    rw [show (∑ j, f j (y j)) = _ from Finset.sum_ite _ _]
    have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
      (p := fun j => x j ≠ y j)
    simp only [card_univ, Fintype.card_fin] at hc
    unfold score dist
    simp only [sum_const, nsmul_eq_mul]
    push_cast [← hc]
    ring
  simp_rw [hs, Real.exp_sum]
  rw [← Fintype.prod_sum (fun j b => exp (f j b))]
  have hb (j : Fin r) : ∑ b : Bool, exp (f j b) = 2 * cosh a := by
    cases hx : x j <;> simp [Fintype.sum_bool, f, hx, Real.cosh_eq] <;> ring
  simp only [hb, prod_const, card_univ, Fintype.card_fin]

theorem code {m k r : Nat} (hk : 2 ≤ k) (hr : 64*k^2*(Nat.clog 2 m + 1) ≤ r) :
    ∃ x : Fin m → Fin r → Bool, ∀ i j, i ≠ j →
      |score (x i) (x j)| ≤ (r : ℝ) / (2*k) := by
  classical
  let a : ℝ := 1 / (2*k)
  let L := Nat.clog 2 m + 1
  have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbig : 64*(k:ℝ)^2*(L:ℝ) ≤ r := by exact_mod_cast hr
  have hscale : (L : ℝ) < (r:ℝ) * a^2 / 2 := by
    dsimp [a]
    field_simp
    have hL : (0:ℝ) < L := by exact_mod_cast (by dsimp [L]; omega : 0 < L)
    nlinarith [mul_pos (sq_pos_of_pos hkp) hL]
  have hb : (2:ℝ)*m < exp ((r:ℝ)*a^2/2) := by
    calc
      _ ≤ 2^L := by
        exact_mod_cast (show 2*m ≤ 2^L by
          dsimp [L]; rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
      _ ≤ (exp 1)^L := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = exp L := by rw [← Real.exp_nat_mul]; simp
      _ < _ := Real.exp_lt_exp.mpr hscale
  let good (n : Nat) := ∃ x : Fin n → Fin r → Bool, ∀ i j, i ≠ j →
    |score (x i) (x j)| ≤ (r:ℝ)/(2*k)
  have build (n : Nat) (hn : n ≤ m) : good n := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      let W (y : Fin r → Bool) := ∑ i, (exp (a*score (x i) y) + exp (-a*score (x i) y))
      have total : ∑ y, W y = (n:ℝ) * (2 * (2 * cosh a)^r) := by
        unfold W
        rw [sum_comm]
        simp_rw [sum_add_distrib, mass, Real.cosh_neg, ← two_mul]
        simp; ring
      have avg : 2*(n:ℝ)*(cosh a)^r < exp ((r:ℝ)*a^2) := by
        calc
          _ ≤ 2*(m:ℝ)*(exp (a^2/2))^r := by
            gcongr
            · exact_mod_cast (by omega : n ≤ m)
            · exact Real.cosh_le_exp_half_sq _
          _ < exp ((r:ℝ)*a^2/2) * (exp (a^2/2))^r := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      obtain ⟨y, hy⟩ : ∃ y, W y < exp ((r:ℝ)*a^2) := by
        by_contra! h
        have he := sum_le_sum (s := (univ : Finset (Fin r → Bool))) (fun y _ => h y)
        rw [total, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_pow] at he
        have := mul_lt_mul_of_pos_left avg (by positivity : (0:ℝ) < 2^r)
        linarith only [he, this]
      have far (i : Fin n) : |score (x i) y| ≤ (r:ℝ)/(2*k) := by
        have h₁ := single_le_sum (f := fun j => exp (a*score (x j) y) + exp (-a*score (x j) y))
          (fun j _ => by positivity) (mem_univ i)
        change _ ≤ W y at h₁
        have hp := Real.exp_pos (a*score (x i) y)
        have hm := Real.exp_pos (-a*score (x i) y)
        have H := Real.exp_lt_exp.mp (by linarith : exp (a*score (x i) y) < exp ((r:ℝ)*a^2))
        have H' := Real.exp_lt_exp.mp (by linarith : exp (-a*score (x i) y) < exp ((r:ℝ)*a^2))
        rw [div_eq_mul_one_div]
        change |score (x i) y| ≤ r * a
        apply abs_le.mpr
        constructor <;> apply le_of_lt <;> apply (mul_lt_mul_iff_right₀ ha).mp <;> nlinarith
      refine ⟨Fin.snoc x y, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · intro j
        refine Fin.lastCases (fun hij => (hij rfl).elim) (fun v _ => ?_) j
        simpa only [Fin.snoc_last,Fin.snoc_castSucc,score_symm y] using far v
      · intro j
        refine Fin.lastCases (fun _ => ?_) (fun v huv => ?_) j
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using far u
        · simpa only [Fin.snoc_castSucc] using hx u v (fun e => huv (congrArg Fin.castSucc e))
  exact build m le_rfl

end PEqualNP.Outside.L_lib_25651

namespace PEqualNP.Outside.L_lib_25651

open Finset

abbrev Color := Fin 3

abbrev Proper {V : Type} (E : Finset (V × V)) (f : V → Color) : Prop :=
  ∀ p ∈ E, f p.1 ≠ f p.2

abbrev Simple {V : Type} (E : Finset (V × V)) : Prop :=
  ∀ p ∈ E, p.1 ≠ p.2 ∧ (p.2,p.1) ∉ E

def Degree {V : Type} [DecidableEq V] (E : Finset (V × V)) (x : V) : Nat :=
  (E.filter (fun p => p.1=x ∨ p.2=x)).card

def tiedEdges : Finset (Fin 8 × Fin 8) :=
  {(0,4),(0,5),(1,4),(1,5),(4,5),(2,6),(2,7),(3,6),(3,7),(6,7),(0,2),(1,3)}

def freeEdges : Finset (Fin 8 × Fin 8) :=
  {(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6)}

def leftEdges (on : Bool) := if on then tiedEdges else freeEdges

def rightEdges : Finset (Fin 25 × Fin 25) :=
  {(1,8),(1,9),(3,8),(3,9),(8,9),
   (5,10),(5,11),(7,10),(7,11),(10,11),
   (2,12),(2,13),(6,12),(6,13),(12,13),
   (0,4),(0,14),(4,14),(0,1),(4,5),(2,14),
   (15,17),(15,18),(16,17),(16,18),(17,18),(15,19),(16,19),(3,19),
   (20,22),(20,23),(21,22),(21,23),(22,23),(20,24),(21,24),(7,24)}

theorem simple_left (on : Bool) : Simple (leftEdges on) := by cases on <;> decide +kernel
theorem simple_right : Simple rightEdges := by decide +kernel
theorem size_left (on : Bool) : (leftEdges on).card = 12 := by cases on <;> decide +kernel
theorem size_right : rightEdges.card = 37 := by decide +kernel
theorem deg_left (on : Bool) (v : Fin 8) : Degree (leftEdges on) v ≤ 3 :=
  (show ∀ (on : Bool) (v : Fin 8), Degree (leftEdges on) v ≤ 3 by decide +kernel) on v
theorem deg_right (v : Fin 25) : Degree rightEdges v ≤ 3 :=
  (show ∀ v : Fin 25, Degree rightEdges v ≤ 3 by decide +kernel) v

def leftPort (u : Fin 4) : Fin 8 := ⟨u.val, u.isLt.trans (by decide)⟩

def rightPort (b : Bool) (u : Fin 4) : Fin 25 :=
  ⟨(if b then 4 else 0) + u.val, by have h := u.isLt; cases b <;> simp_all <;> omega⟩

def compareSlots (p : Fin 4 → Bool) (x : Fin 8 → Color) (y : Fin 4 → Color) : Prop :=
  ∀ s, p s = true → x (leftPort s) ≠ y s

theorem diamond :
    ∀ a b x y : Color, a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → a = b := by
  decide +kernel

theorem palette :
    ∀ a b c v : Color, a ≠ b → a ≠ c → b ≠ c → v ≠ b → v=a ∨ v=c := by
  decide +kernel

def ends (a b : Color) : Fin 8 → Color := ![a,a,b,b,a+1,a+2,b+1,b+2]

theorem ends_ok :
    ∀ a b : Color, a ≠ b → Proper tiedEdges (ends a b) := by
  decide +kernel

def freeColor (y : Fin 4 → Color) (v : Fin 8) : Color :=
  if h : v.val < 4 then if y ⟨v.val,h⟩ = 1 then 2 else 1 else 0

theorem free_ok (y : Fin 4 → Color) : Proper freeEdges (freeColor y) :=
  (show ∀ y : Fin 4 → Color, Proper freeEdges (freeColor y) by decide +kernel) y

theorem free_slots (y : Fin 4 → Color) (s : Fin 4) :
    freeColor y (leftPort s) ≠ y s := by
  unfold freeColor
  rw [dite_eq_left (show (leftPort s).val < 4 from s.isLt)]
  change (if y s = 1 then (2 : Color) else 1) ≠ y s
  by_cases he : y s = 1
  · rw [he]; decide
  · rw [ite_eq_right he]
    exact Ne.symm he

theorem where_right {y : Fin 25 → Color} (h : Proper rightEdges y) :
    y 0 ≠ y 1 ∧ y 4 ≠ y 5 ∧ y 1 = y 3 ∧ y 5 = y 7 ∧
    y 2 = y 6 ∧ y 0 ≠ y 4 ∧ (y 2 = y 0 ∨ y 2 = y 4) := by
  have h01 : y 0 ≠ y 1 := h (0,1) (by decide +kernel)
  have h45 : y 4 ≠ y 5 := h (4,5) (by decide +kernel)
  have h04 : y 0 ≠ y 4 := h (0,4) (by decide +kernel)
  have h13 : y 1 = y 3 := diamond _ _ (y 8) (y 9)
    (h (1,8) (by decide +kernel)) (h (1,9) (by decide +kernel)) (h (3,8) (by decide +kernel))
    (h (3,9) (by decide +kernel)) (h (8,9) (by decide +kernel))
  have h57 : y 5 = y 7 := diamond _ _ (y 10) (y 11)
    (h (5,10) (by decide +kernel)) (h (5,11) (by decide +kernel)) (h (7,10) (by decide +kernel))
    (h (7,11) (by decide +kernel)) (h (10,11) (by decide +kernel))
  have h26 : y 2 = y 6 := diamond _ _ (y 12) (y 13)
    (h (2,12) (by decide +kernel)) (h (2,13) (by decide +kernel)) (h (6,12) (by decide +kernel))
    (h (6,13) (by decide +kernel)) (h (12,13) (by decide +kernel))
  have hchoice := palette (y 0) (y 14) (y 4) (y 2)
    (h (0,14) (by decide +kernel)) h04 (Ne.symm (h (4,14) (by decide +kernel))) (h (2,14) (by decide +kernel))
  exact ⟨h01,h45,h13,h57,h26,h04,hchoice⟩

def config (dropA : Bool) : Fin 25 → Color :=
  let d : Color := if dropA then 0 else 2
  let e : Color := if dropA then 2 else 0
  ![0,1,d,1,2,1,d,1,0,2,0,2,1,e,1,0,0,1,2,2,0,0,1,2,2]

theorem config_ok (d : Bool) : Proper rightEdges (config d) :=
  (show ∀ d : Bool, Proper rightEdges (config d) by decide +kernel) d

theorem config_rel :
    ∀ d b : Bool,
      config d (rightPort b 0) ≠ config d (rightPort b 1) ∧
      config d (rightPort b 1) = config d (rightPort b 3) ∧
      (config d (rightPort b 0) = config d (rightPort b 2) ↔ d = !b) := by
  decide +kernel

abbrev Allowed (p : Fin 4 → Bool) (a b v : Color) : Prop :=
  ∃ l r : Color, l ≠ r ∧ (p 0 = true → l ≠ a) ∧ (p 1 = true → l ≠ b) ∧
    (p 2 = true → r ≠ v) ∧ (p 3 = true → r ≠ b)

abbrev full (p : Fin 4 → Bool) : Prop := ∀ s, p s = true

theorem allowed_iff :
    ∀ (p : Fin 4 → Bool) (a b v : Color), a ≠ b →
      (Allowed p a b v ↔ ¬ (a=v ∧ full p)) := by
  decide +kernel

theorem true_left_not {p : Fin 4 → Bool} {x : Fin 8 → Color} {y : Fin 4 → Color}
    (h : Proper tiedEdges x) (hy : compareSlots p x y) (h₁ : y 0 ≠ y 1)
    (h₂ : y 1 = y 3) : ¬ (y 0 = y 2 ∧ full p) := by
  have a : x 0 = x 1 := diamond _ _ (x 4) (x 5)
    (h (0,4) (by decide +kernel)) (h (0,5) (by decide +kernel)) (h (1,4) (by decide +kernel))
    (h (1,5) (by decide +kernel)) (h (4,5) (by decide +kernel))
  have b : x 2 = x 3 := diamond _ _ (x 6) (x 7)
    (h (2,6) (by decide +kernel)) (h (2,7) (by decide +kernel)) (h (3,6) (by decide +kernel))
    (h (3,7) (by decide +kernel)) (h (6,7) (by decide +kernel))
  apply (allowed_iff p (y 0) (y 1) (y 2) h₁).mp
  refine ⟨x 0,x 2,h (0,2) (by decide +kernel),fun e => hy 0 e,?_ ,fun e => hy 2 e,?_⟩
  · intro e
    rw [a]
    exact hy 1 e
  · intro e
    rw [b,h₂]
    exact hy 3 e

theorem choose_left (on : Bool) (p : Fin 4 → Bool) (y : Fin 4 → Color)
    (h₁ : y 0 ≠ y 1) (h₂ : y 1 = y 3)
    (h : on = true → y 0 = y 2 → ¬ full p) :
    ∃ x, Proper (leftEdges on) x ∧ compareSlots p x y := by
  cases on
  · exact ⟨freeColor y,free_ok y,fun s _ => free_slots y s⟩
  · obtain ⟨l,r,hneq,h₀,h₁',h₂',h₃⟩ := (allowed_iff p (y 0) (y 1) (y 2) h₁).mpr
      (fun ⟨he,hp⟩ => h rfl he hp)
    refine ⟨ends l r,ends_ok l r hneq,fun s hs => ?_⟩
    fin_cases s
    · exact h₀ hs
    · exact h₁' hs
    · exact h₂' hs
    · change r ≠ y 3
      rw [←h₂]
      exact h₃ hs

abbrev Part := (Bool × Fin 8) ⊕ Fin 25
abbrev Site (m t : Nat) := Fin m × Fin t
abbrev Host (m t : Nat) := Site m t × Part
abbrev Edge (T : Type) := T × T
abbrev Port (m q : Nat) := Bool × Bool × Fin m × Fin q

def edgeMap {V W : Type} (f : V ↪ W) : Edge V ↪ Edge W := f.prodMap f

theorem edge_mem {V W : Type} {f : V ↪ W} (E : Finset (Edge V)) (a b : V) :
    (f a,f b) ∈ E.map (edgeMap f) ↔ (a,b) ∈ E := by
  constructor
  · intro h
    obtain ⟨e,he,hm⟩ := Finset.mem_map.mp h
    exact (edgeMap f).injective (show edgeMap f e = edgeMap f (a,b) from hm) ▸ he
  · intro h
    exact Finset.mem_map.mpr ⟨(a,b),h,rfl⟩

theorem degree_map {V W : Type} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (E : Finset (Edge V)) (v : V) : Degree (E.map (edgeMap f)) (f v) = Degree E v := by
  unfold Degree
  have he : ((E.map (edgeMap f)).filter (fun i => i.1=f v ∨ i.2=f v)) =
      (E.filter (fun i => i.1=v ∨ i.2=v)).map (edgeMap f) := by
    ext e
    constructor
    · intro h
      obtain ⟨hm,hi⟩ := mem_filter.mp h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
      refine mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,?_⟩,rfl⟩
      exact hi.elim (fun h => .inl (f.injective h)) (fun h => .inr (f.injective h))
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      obtain ⟨hm,hp⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_map.mpr ⟨a,hm,rfl⟩,?_⟩
      exact hp.elim (fun h => .inl (congrArg f h)) (fun h => .inr (congrArg f h))
  rw [he,Finset.card_map]

theorem simple_map {V W : Type} (f : V ↪ W) {E : Finset (Edge V)} (h : Simple E) :
    Simple (E.map (edgeMap f)) := by
  intro e he
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_map.mp he
  exact ⟨fun he => (h _ hm).1 (f.injective he),fun he => (h _ hm).2 ((edge_mem E b a).mp he)⟩

def lPart (b : Bool) : Fin 8 ↪ Part :=
  ⟨fun i => .inl (b,i),fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

def rPart : Fin 25 ↪ Part :=
  ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

def atSite {m t : Nat} (s : Site m t) : Part ↪ Host m t :=
  ⟨fun p => (s,p),fun _ _ h => congrArg Prod.snd h⟩

def active {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (b : Bool) (i : Fin m) (k : Fin t) : Bool :=
  if b then w true i k else !(w false i k)

def sameLeft {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) (b : Bool) :
    Finset (Edge Part) :=
  (leftEdges (active w b s.1 s.2)).map (edgeMap (lPart b))

def sameRight : Finset (Edge Part) := rightEdges.map (edgeMap rPart)

def each {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) : Finset (Edge Part) :=
  sameLeft w s false ∪ sameLeft w s true ∪ sameRight

theorem whence_left {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) (b : Bool)
    (e : Edge Part) (he : e ∈ sameLeft w s b) :
    ∃ u v, e = (lPart b u,lPart b v) := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_map.mp he
  exact ⟨u,v,rfl⟩

theorem whence_right (e : Edge Part) (he : e ∈ sameRight) :
    ∃ u v, e = (rPart u,rPart v) := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_map.mp he
  exact ⟨u,v,rfl⟩

theorem left_right_disj {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) (b : Bool) :
    Disjoint (sameLeft w s b) sameRight := by
  rw [Finset.disjoint_left]
  intro e hl hr
  obtain ⟨u,v,h₁⟩ := whence_left w s b e hl
  obtain ⟨u',v',h₂⟩ := whence_right e hr
  have h : lPart b u = rPart u' := congrArg Prod.fst (h₁.symm.trans h₂)
  cases h

theorem left_disj {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) :
    Disjoint (sameLeft w s false) (sameLeft w s true) := by
  rw [Finset.disjoint_left]
  intro e hl hr
  obtain ⟨u,v,h₁⟩ := whence_left w s false e hl
  obtain ⟨u',v',h₂⟩ := whence_left w s true e hr
  have h : (false,u) = (true,u') := Sum.inl.inj (congrArg Prod.fst (h₁.symm.trans h₂))
  have h' : false = true := congrArg Prod.fst h
  cases h'

theorem each_card {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) :
    (each w s).card = 61 := by
  unfold each
  rw [Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨left_right_disj w s _,left_right_disj w s _⟩),
    Finset.card_union_of_disjoint (left_disj w s)]
  simp [sameLeft,sameRight,size_left,size_right]

def Reverse {V : Type} (e : Edge V) : Edge V := (e.2,e.1)

theorem not_rev_mixed_left {m t : Nat} {w : Bool → Fin m → Fin t → Bool} {s : Site m t}
    {b b' : Bool} (he : b ≠ b') {e : Edge Part}
    (h : e ∈ sameLeft w s b) : Reverse e ∉ sameLeft w s b' := by
  intro h'
  obtain ⟨u,v,rfl⟩ := whence_left w s b e h
  obtain ⟨u',v',e'⟩ := whence_left w s b' _ h'
  have hh : (b,v) = (b',u') := Sum.inl.inj (congrArg Prod.fst e')
  exact he (congrArg Prod.fst hh)

theorem each_simple {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) :
    Simple (each w s) := by
  have a : Simple (sameLeft w s false) := simple_map _ (simple_left _)
  have b : Simple (sameLeft w s true) := simple_map _ (simple_left _)
  have c : Simple sameRight := simple_map _ simple_right
  have leftVsRight (b : Bool) (x : Edge Part) (h : x ∈ sameLeft w s b) :
      Reverse x ∉ sameRight := by
    obtain ⟨u,v,rfl⟩ := whence_left w s b x h
    intro hh
    obtain ⟨u',v',he⟩ := whence_right _ hh
    have hh : lPart b v = rPart u' := congrArg Prod.fst he
    cases hh
  intro e he
  rcases mem_union.mp he with he | he
  · rcases mem_union.mp he with he | he
    · refine ⟨(a e he).1,fun h => ?_⟩
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact (a e he).2 h
        · exact not_rev_mixed_left (by decide) he h
      · exact leftVsRight false e he h
    · refine ⟨(b e he).1,fun h => ?_⟩
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact not_rev_mixed_left (by decide) he h
        · exact (b e he).2 h
      · exact leftVsRight true e he h
  · refine ⟨(c e he).1,fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact leftVsRight false (Reverse e) h he
      · exact leftVsRight true (Reverse e) h he
    · exact (c e he).2 h

theorem touch_left {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t)
    (b : Bool) (v : Fin 8) (e : Edge Part) (he : e ∈ each w s)
    (hv : e.1 = lPart b v ∨ e.2 = lPart b v) : e ∈ sameLeft w s b := by
  have test {b' : Bool} (hl : e ∈ sameLeft w s b') : e ∈ sameLeft w s b := by
    obtain ⟨u,u',rfl⟩ := whence_left w s b' e hl
    have hb : b' = b := by
      rcases hv with he | he
      · exact congrArg Prod.fst (Sum.inl.inj he)
      · exact congrArg Prod.fst (Sum.inl.inj he)
    simpa only [hb] using hl
  rcases mem_union.mp he with h | h
  · exact (mem_union.mp h).elim test test
  · obtain ⟨u,u',rfl⟩ := whence_right e h
    rcases hv with h | h <;> cases h

theorem touch_right {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t)
    (v : Fin 25) (e : Edge Part) (he : e ∈ each w s)
    (hv : e.1 = rPart v ∨ e.2 = rPart v) : e ∈ sameRight := by
  rcases mem_union.mp he with h | h
  · rcases mem_union.mp h with h | h <;>
      obtain ⟨u,u',rfl⟩ := whence_left w s _ e h <;> rcases hv with hn | hn <;> cases hn
  · exact h

theorem each_degree {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (s : Site m t) (v : Part) :
    Degree (each w s) v ≤ 3 := by
  rcases v with (⟨b,v⟩ | v)
  · change Degree (each w s) (lPart b v) ≤ 3
    have h : Degree (each w s) (lPart b v) ≤ Degree (sameLeft w s b) (lPart b v) := by
      apply card_le_card
      intro e he
      obtain ⟨hP,hv⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨touch_left w s b v e hP hv,hv⟩
    exact h.trans ((degree_map (lPart b) _ v).le.trans (deg_left _ v))
  · change Degree (each w s) (rPart v) ≤ 3
    have h : Degree (each w s) (rPart v) ≤ Degree sameRight (rPart v) := by
      apply card_le_card
      intro e he
      obtain ⟨hP,hv⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨touch_right w s v e hP hv,hv⟩
    exact h.trans ((degree_map rPart _ v).le.trans (deg_right v))

def tagged {m t : Nat} : (Σ s : Site m t, Edge Part) ↪ Edge (Host m t) :=
  ⟨fun e => ((e.1,e.2.1),(e.1,e.2.2)),fun ⟨s,a,b⟩ ⟨r,u,v⟩ h => by
    have he : s=r := congrArg (fun e : Edge (Host m t) => e.1.1) h
    subst r
    have ha : a=u := congrArg (fun e : Edge (Host m t) => e.1.2) h
    have hb : b=v := congrArg (fun e : Edge (Host m t) => e.2.2) h
    subst u; subst v; rfl⟩

def graph {m t : Nat} (w : Bool → Fin m → Fin t → Bool) : Finset (Edge (Host m t)) :=
  (Finset.univ.sigma (each w)).map tagged

theorem graph_mem {m t : Nat} {w : Bool → Fin m → Fin t → Bool} {e : Edge (Host m t)} :
    e ∈ graph w ↔ ∃ s a b, e = ((s,a),(s,b)) ∧ (a,b) ∈ each w s := by
  constructor
  · intro h
    obtain ⟨⟨s,a,b⟩,he,rfl⟩ := mem_map.mp h
    exact ⟨s,a,b,rfl,(mem_sigma.mp he).2⟩
  · rintro ⟨s,a,b,rfl,h⟩
    exact mem_map.mpr ⟨⟨s,a,b⟩,mem_sigma.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem graph_site {m t : Nat} {w : Bool → Fin m → Fin t → Bool} {s : Site m t} {a b : Part} :
    ((s,a),(s,b)) ∈ graph w ↔ (a,b) ∈ each w s := by
  constructor
  · intro h
    obtain ⟨r,u,v,he,hh⟩ := graph_mem.mp h
    have hs := congrArg (fun e : Edge (Host m t) => e.1.1) he
    have ha := congrArg (fun e : Edge (Host m t) => e.1.2) he
    have hb := congrArg (fun e : Edge (Host m t) => e.2.2) he
    change s=r at hs
    change a=u at ha
    change b=v at hb
    rw [hs,ha,hb]
    exact hh
  · intro h
    exact graph_mem.mpr ⟨s,a,b,rfl,h⟩

theorem graph_simple {m t : Nat} (w : Bool → Fin m → Fin t → Bool) : Simple (graph w) := by
  intro e he
  obtain ⟨s,a,b,rfl,hh⟩ := graph_mem.mp he
  have h := each_simple w s (a,b) hh
  exact ⟨fun e => h.1 (congrArg Prod.snd e),fun hm => h.2 (graph_site.mp hm)⟩

theorem graph_card {m t : Nat} (w : Bool → Fin m → Fin t → Bool) : (graph w).card = 61*m*t := by
  unfold graph
  rw [Finset.card_map,Finset.card_sigma]
  simp only [each_card,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  <;> ring

theorem graph_degree {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (v : Host m t) :
    Degree (graph w) v ≤ 3 := by
  obtain ⟨s,v⟩ := v
  have h : Degree (graph w) (s,v) ≤ Degree ((each w s).map (edgeMap (atSite s))) (s,v) := by
    apply card_le_card
    intro e he
    obtain ⟨hg,hi⟩ := mem_filter.mp he
    obtain ⟨r,a,b,rfl,hr⟩ := graph_mem.mp hg
    have hs : r=s := hi.elim (fun h => congrArg Prod.fst h) (fun h => congrArg Prod.fst h)
    subst r
    exact mem_filter.mpr ⟨mem_map.mpr ⟨(a,b),hr,rfl⟩,hi⟩
  exact h.trans ((degree_map (atSite s) _ v).le.trans (each_degree w s v))

def unpack (t : Nat) : Fin (4*t) ≃ Fin t × Fin 4 :=
  (finCongr (Nat.mul_comm 4 t)).trans finProdFinEquiv.symm

def slot {t : Nat} (k : Fin t) (s : Fin 4) : Fin (4*t) := (unpack t).symm (k,s)

def portAt {m t : Nat} (b side : Bool) (i : Fin m) (k : Fin t) (s : Fin 4) : Host m t :=
  ((i,k), if side then rPart (rightPort b s) else lPart b (leftPort s))

def mapPort {m t : Nat} (p : Port m (4*t)) : Host m t :=
  portAt p.1 p.2.1 p.2.2.1 ((unpack t) p.2.2.2).1 ((unpack t) p.2.2.2).2

theorem leftPort_injective : Function.Injective leftPort :=
  fun _ _ h => Fin.ext (congrArg (fun v : Fin 8 => v.val) h)

theorem rightPort_injective : Function.Injective (fun p : Bool × Fin 4 => rightPort p.1 p.2) := by
  rintro ⟨b,s⟩ ⟨d,u⟩ h
  have he := congrArg Fin.val h
  change (if b then 4 else 0) + s.val = (if d then 4 else 0) + u.val at he
  have hs := s.isLt
  have hu := u.isLt
  cases b <;> cases d <;> simp at he ⊢
  · exact Fin.ext he
  · omega
  · omega
  · exact Fin.ext he

theorem port_part {b b' x x' : Bool} {s s' : Fin 4}
    (h : (if x then rPart (rightPort b s) else lPart b (leftPort s)) =
      (if x' then rPart (rightPort b' s') else lPart b' (leftPort s'))) :
    b=b' ∧ x=x' ∧ s=s' := by
  cases x <;> cases x'
  · have hh : lPart b (leftPort s) = lPart b' (leftPort s') := h
    have e : (b,leftPort s) = (b',leftPort s') := Sum.inl.inj hh
    exact ⟨congrArg Prod.fst e,rfl,leftPort_injective (congrArg Prod.snd e)⟩
  · cases h
  · cases h
  · have e : rightPort b s = rightPort b' s' := rPart.injective h
    have he : (b,s) = (b',s') := @rightPort_injective (b,s) (b',s') e
    exact ⟨congrArg Prod.fst he,rfl,congrArg Prod.snd he⟩

theorem mapPort_injective (m t : Nat) : Function.Injective (mapPort (m := m) (t := t)) := by
  rintro ⟨b,x,i,q⟩ ⟨b',x',i',q'⟩ h
  have h₁ := congrArg (fun p : Host m t => p.1.1) h
  have h₂ := congrArg (fun p : Host m t => p.1.2) h
  have h₃ := congrArg (fun p : Host m t => p.2) h
  change i=i' at h₁
  change ((unpack t) q).1=((unpack t) q').1 at h₂
  change (if x then rPart (rightPort b ((unpack t) q).2) else lPart b (leftPort ((unpack t) q).2)) =
    (if x' then rPart (rightPort b' ((unpack t) q').2) else lPart b' (leftPort ((unpack t) q').2)) at h₃
  obtain ⟨hb,hx,hu⟩ := port_part h₃
  have hq := (unpack t).injective (Prod.ext h₂ hu)
  subst i'; subst b'; subst x'; subst q'
  rfl

noncomputable def label (m t : Nat) : (Port m (4*t) ⊕ Fin (25*m*t)) ≃ Host m t := by
  classical
  let f := mapPort (m := m) (t := t)
  let L := Set.range f
  let e : Port m (4*t) ≃ L := Equiv.ofInjective f (mapPort_injective m t)
  letI : Fintype L := Fintype.ofFinite _
  letI : Fintype (Lᶜ : Set (Host m t)) := Fintype.ofFinite _
  have he := Fintype.card_congr (Equiv.Set.sumCompl L)
  rw [Fintype.card_sum, ← Fintype.card_congr e] at he
  have hcard : Fintype.card (Lᶜ : Set (Host m t)) = 25*m*t := by
    have z₀ : Fintype.card (Port m (4*t)) = 16*m*t := by
      simp only [Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      ring
    have z₁ : Fintype.card (Host m t) = 16*m*t+25*m*t := by
      simp only [Host,Site,Part,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
      ring
    rw [z₀,z₁] at he
    exact Nat.add_left_cancel he
  exact (Equiv.sumCongr e ((finCongr hcard.symm).trans (Fintype.equivFin _).symm)).trans
    (Equiv.Set.sumCompl L)

theorem label_port {m t : Nat} (p : Port m (4*t)) :
    label m t (.inl p) = mapPort p := rfl

theorem label_slot {m t : Nat} (b x : Bool) (i : Fin m) (k : Fin t) (s : Fin 4) :
    label m t (.inl (b,x,i,slot k s)) = portAt b x i k s := by
  change portAt b x i ((unpack t) (slot k s)).1 ((unpack t) (slot k s)).2 = _
  rw [slot,Equiv.apply_symm_apply]

abbrev Losses (m t : Nat) := Bool → Fin m → Finset (Fin (4*t))

def kept {m t : Nat} (D : Losses m t) (b : Bool) (i : Fin m) (k : Fin t) (s : Fin 4) : Bool :=
  decide (slot k s ∉ D b i)

def FitHost {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (π : Bool → Equiv.Perm (Fin m))
    (D : Losses m t) : Prop :=
  ∃ f : Host m t → Color, Proper (graph w) f ∧ ∀ b i k s, kept D b i k s = true →
    f (portAt b false i k s) ≠ f (portAt b true (π b i) k s)

def parent {m : Nat} (π : Bool → Equiv.Perm (Fin m)) (b : Bool) (i : Fin m) :=
  (π b).symm i

def Needs {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (π : Bool → Equiv.Perm (Fin m))
    (D : Losses m t) (b : Bool) (j : Fin m) (k : Fin t) : Prop :=
  active w b (parent π b j) k = true ∧ full (kept D b (parent π b j) k)

theorem restrict_left {m t : Nat} {w : Bool → Fin m → Fin t → Bool} {f : Host m t → Color}
    (hf : Proper (graph w) f) (s : Site m t) (b : Bool) :
    Proper (leftEdges (active w b s.1 s.2)) (fun x => f (s,lPart b x)) := by
  rintro ⟨u,v⟩ h
  apply hf ((s,lPart b u),(s,lPart b v))
  apply graph_site.mpr
  have he : (lPart b u,lPart b v) ∈ sameLeft w s b := (edge_mem _ _ _).mpr h
  cases b
  · exact mem_union_left _ (mem_union_left _ he)
  · exact mem_union_left _ (mem_union_right _ he)

theorem restrict_right {m t : Nat} {w : Bool → Fin m → Fin t → Bool} {f : Host m t → Color}
    (hf : Proper (graph w) f) (s : Site m t) :
    Proper rightEdges (fun x => f (s,rPart x)) := by
  rintro ⟨u,v⟩ h
  apply hf ((s,rPart u),(s,rPart v))
  exact graph_site.mpr (mem_union_right _ ((edge_mem _ _ _).mpr h))

theorem local_compat {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (π : Bool → Equiv.Perm (Fin m))
    (D : Losses m t) :
    FitHost w π D ↔ ∀ j k, ¬ (Needs w π D false j k ∧ Needs w π D true j k) := by
  classical
  constructor
  · rintro ⟨f,hf,hn⟩ j k ⟨hA,hB⟩
    let r : Fin 25 → Color := fun x => f ((j,k),rPart x)
    have hr := where_right (restrict_right hf (j,k))
    have fail (b : Bool) (hB : Needs w π D b j k)
        (h₀ : r (rightPort b 0) ≠ r (rightPort b 1))
        (h₁ : r (rightPort b 1) = r (rightPort b 3)) :
        r (rightPort b 0) ≠ r (rightPort b 2) := by
      intro h
      let i := parent π b j
      have hs := restrict_left hf (i,k) b
      change Proper (leftEdges (active w b i k)) (fun x => f ((i,k),lPart b x)) at hs
      have on : active w b i k = true := hB.1
      rw [on] at hs
      have hc : compareSlots (kept D b i k) (fun x => f ((i,k),lPart b x))
          (fun u => r (rightPort b u)) := by
        intro u hu
        have h := hn b i k u hu
        have h' : π b i = j := (π b).apply_symm_apply j
        rw [h'] at h
        exact h
      exact true_left_not hs hc h₀ h₁ ⟨h,hB.2⟩
    have hA' : r 0 ≠ r 2 := fail false hA hr.1 hr.2.2.1
    have hB' : r 4 ≠ r 6 := fail true hB hr.2.1 hr.2.2.2.1
    rcases hr.2.2.2.2.2.2 with he | he
    · exact hA' he.symm
    · exact hB' (he.symm.trans hr.2.2.2.2.1)
  · intro hn
    let d (j : Fin m) (k : Fin t) : Bool := decide (¬ Needs w π D false j k)
    let right (j : Fin m) (k : Fin t) := config (d j k)
    have hl (b : Bool) (i : Fin m) (k : Fin t) :
        ∃ f, Proper (leftEdges (active w b i k)) f ∧
          compareSlots (kept D b i k) f (fun s => right (π b i) k (rightPort b s)) := by
      let j := π b i
      have q := config_rel (d j k) b
      apply choose_left _ _ _ q.1 q.2.1
      intro hOn hEq hFull
      have hNeed : Needs w π D b j k := by
        have h : parent π b j = i := (π b).symm_apply_apply i
        unfold Needs
        rw [h]
        exact ⟨hOn,hFull⟩
      have hd : d j k = !b := q.2.2.mp hEq
      cases b
      · exact (of_decide_eq_true hd) hNeed
      · have hA : Needs w π D false j k := by
          by_contra hf
          have ht : d j k = true := decide_eq_true hf
          rw [hd] at ht
          cases ht
        exact hn j k ⟨hA,hNeed⟩
    choose left hleft using hl
    let f : Host m t → Color
      | ((i,k),.inl (b,s)) => left b i k s
      | ((i,k),.inr s) => right i k s
    refine ⟨f,?_,?_⟩
    · intro e he
      obtain ⟨⟨i,k⟩,a,b,rfl,hh⟩ := graph_mem.mp he
      have handler {b' : Bool} (he : (a,b) ∈ sameLeft w (i,k) b') :
          f ((i,k),a) ≠ f ((i,k),b) := by
        obtain ⟨⟨u,v⟩,hm,heq⟩ := mem_map.mp he
        have ha := congrArg Prod.fst heq
        have hb := congrArg Prod.snd heq
        change lPart b' u = a at ha
        change lPart b' v = b at hb
        rw [←ha,←hb]
        exact (hleft b' i k).1 _ hm
      rcases mem_union.mp hh with hh | hh
      · exact (mem_union.mp hh).elim handler handler
      · obtain ⟨⟨u,v⟩,hm,heq⟩ := mem_map.mp hh
        have ha := congrArg Prod.fst heq
        have hb := congrArg Prod.snd heq
        change rPart u = a at ha
        change rPart v = b at hb
        change f ((i,k),a) ≠ f ((i,k),b)
        rw [←ha,←hb]
        exact config_ok (d i k) _ hm
    · intro b i k s hs
      exact (hleft b i k).2 s hs

noncomputable section

def Bad {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (i j : Fin m) : Finset (Fin t) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun k => w false i k = false ∧ w true j k = true)

theorem mem_bad {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (i j : Fin m) (k : Fin t) :
    k ∈ Bad w i j ↔ active w false i k = true ∧ active w true j k = true := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold Bad
  constructor
  · intro h
    have h' := (Finset.mem_filter.mp h).2
    simpa [active] using h'
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [active] using h⟩

def erased {t : Nat} (D : Finset (Fin (4*t))) : Finset (Fin t) :=
  D.image (fun q => ((unpack t) q).1)

theorem in_erased {t : Nat} (D : Finset (Fin (4*t))) (k : Fin t) :
    k ∈ erased D ↔ ∃ s, slot k s ∈ D := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    refine ⟨((unpack t) q).2,?_⟩
    have h' : (k,((unpack t) q).2) = (unpack t) q := Prod.ext he.symm rfl
    simp only [slot,h',Equiv.symm_apply_apply]
    exact hq
  · rintro ⟨s,h⟩
    exact mem_image.mpr ⟨slot k s,h,by simp [slot]⟩

theorem erased_le {t : Nat} (D : Finset (Fin (4*t))) : (erased D).card ≤ D.card := Finset.card_image_le

theorem full_iff {m t : Nat} (D : Losses m t) (b : Bool) (i : Fin m) (k : Fin t) :
    full (kept D b i k) ↔ k ∉ erased (D b i) := by
  rw [in_erased]
  constructor
  · intro h h'
    obtain ⟨s,hs⟩ := h'
    exact of_decide_eq_true (h s) hs
  · intro h s
    exact decide_eq_true fun hs => h ⟨s,hs⟩

def slotZero (t : Nat) : Fin t ↪ Fin (4*t) :=
  ⟨fun k => slot k 0,fun a b h => congrArg Prod.fst ((unpack t).symm.injective h)⟩

theorem erase_alloc {t : Nat} (F : Finset (Fin t)) :
    erased (F.map (slotZero t)) = F := by
  ext k
  unfold erased
  simp only [mem_image,Finset.mem_map]
  constructor
  · rintro ⟨q,⟨j,hj,rfl⟩,h⟩
    simp only [slotZero,Function.Embedding.coeFn_mk,slot,Equiv.apply_symm_apply] at h
    exact h ▸ hj
  · intro h
    exact ⟨slot k 0,⟨k,h,rfl⟩,by simp [slot]⟩

def Checks {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (π : Bool → Equiv.Perm (Fin m))
    (budget : Bool → Fin m → Nat) : Prop :=
  ∀ j, (Bad w (parent π false j) (parent π true j)).card ≤
    budget false (parent π false j) + budget true (parent π true j)

theorem checks_preimages {m t : Nat} (w : Bool → Fin m → Fin t → Bool)
    (π : Bool → Equiv.Perm (Fin m)) (budget : Bool → Fin m → Nat) :
    Checks w π budget ↔ ∀ i j, π false i = π true j →
      (Bad w i j).card ≤ budget false i + budget true j := by
  constructor
  · intro h i j hπ
    have he := h (π false i)
    have h₁ : parent π false (π false i)=i := (π false).symm_apply_apply i
    have h₂ : parent π true (π false i)=j := by rw [hπ]; exact (π true).symm_apply_apply j
    rwa [h₁,h₂] at he
  · intro h j
    apply h
    exact ((π false).apply_symm_apply j).trans ((π true).apply_symm_apply j).symm

theorem splitting {T : Type} [DecidableEq T] (F : Finset T) (x y : Nat) (h : F.card ≤ x+y) :
    ∃ A B : Finset T, A.card ≤ x ∧ B.card ≤ y ∧ F ⊆ A ∪ B := by
  obtain ⟨A,ha,hac⟩ := exists_subset_card_eq (s := F) (min_le_left F.card x)
  refine ⟨A,F\A,by rw [hac]; exact min_le_right _ _,?_,?_⟩
  · rw [card_sdiff_of_subset ha,hac]
    omega
  · intro z hz
    by_cases he : z ∈ A
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,he⟩)

theorem budgets {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (π : Bool → Equiv.Perm (Fin m))
    (budget : Bool → Fin m → Nat) :
    (∃ D : Losses m t, (∀ b i, (D b i).card ≤ budget b i) ∧ FitHost w π D) ↔ Checks w π budget := by
  classical
  constructor
  · rintro ⟨D,hD,hFit⟩ j
    have hOK := (local_compat w π D).mp hFit
    let a := parent π false j
    let b := parent π true j
    have hIncl : Bad w a b ⊆ erased (D false a) ∪ erased (D true b) := by
      intro k hk
      by_contra hh
      have ha : k ∉ erased (D false a) := fun h => hh (mem_union_left _ h)
      have hb : k ∉ erased (D true b) := fun h => hh (mem_union_right _ h)
      have hb' := (mem_bad w a b k).mp hk
      exact hOK j k ⟨⟨hb'.1,(full_iff _ _ _ _).mpr ha⟩,⟨hb'.2,(full_iff _ _ _ _).mpr hb⟩⟩
    exact (card_le_card hIncl).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((erased_le _).trans (hD false a)) ((erased_le _).trans (hD true b))))
  · intro h
    have chooseSets (j : Fin m) := splitting (Bad w (parent π false j) (parent π true j)) _ _ (h j)
    choose X Y hX hY hUnion using chooseSets
    let D : Losses m t := fun b i =>
      (if b then Y (π b i) else X (π b i)).map (slotZero t)
    refine ⟨D,?_,(local_compat w π D).mpr ?_⟩
    · intro b i
      have he : parent π b (π b i)=i := (π b).symm_apply_apply i
      cases b
      · simpa [D,he] using hX (π false i)
      · simpa [D,he] using hY (π true i)
    · intro j k hPair
      have hBad := (mem_bad _ _ _ _).mpr ⟨hPair.1.1,hPair.2.1⟩
      have h := hUnion j hBad
      have f₀ : erased (D false (parent π false j)) = X j := by
        have e₀ : π false (parent π false j)=j := (π false).apply_symm_apply j
        simp [D,e₀,erase_alloc]
      have f₁ : erased (D true (parent π true j)) = Y j := by
        have e₁ : π true (parent π true j)=j := (π true).apply_symm_apply j
        simp [D,e₁,erase_alloc]
      rcases mem_union.mp h with he | he
      · exact (full_iff _ _ _ _).mp hPair.1.2 (f₀.symm ▸ he)
      · exact (full_iff _ _ _ _).mp hPair.2.2 (f₁.symm ▸ he)

abbrev Numbered (m t : Nat) := Port m (4*t) ⊕ Fin (25*m*t)

def numberedEdges {m t : Nat} (w : Bool → Fin m → Fin t → Bool) : Finset (Edge (Numbered m t)) :=
  (graph w).map (edgeMap (label m t).symm.toEmbedding)

theorem corresponding {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (x y : Numbered m t) :
    (x,y) ∈ numberedEdges w ↔ (label m t x,label m t y) ∈ graph w := by
  have h := edge_mem (f := (label m t).symm.toEmbedding) (graph w) (label m t x) (label m t y)
  simpa only [numberedEdges,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using h

theorem fits_numbered {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (π : Bool → Equiv.Perm (Fin m))
    (D : Losses m t) :
    (∃ c : Numbered m t → Color, Proper (numberedEdges w) c ∧
      ∀ b i q, q ∉ D b i →
        c (Sum.inl (b,false,i,q)) ≠ c (Sum.inl (b,true,π b i,q))) ↔ FitHost w π D := by
  constructor
  · rintro ⟨c,hc,hm⟩
    let f := c ∘ (label m t).symm
    refine ⟨f,?_,?_⟩
    · rintro ⟨x,y⟩ he
      apply hc ((label m t).symm x,(label m t).symm y)
      exact mem_map.mpr ⟨(x,y),he,rfl⟩
    · intro b i k s hs
      have he₀ := label_slot b false i k s
      have he₁ := label_slot b true (π b i) k s
      dsimp only [f,Function.comp_apply]
      rw [←he₀,←he₁,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact hm b i _ (of_decide_eq_true hs)
  · rintro ⟨c,hc,hm⟩
    refine ⟨c ∘ label m t, ?_, ?_⟩
    · rintro ⟨x,y⟩ h
      exact hc _ ((corresponding w x y).mp h)
    · intro b i q h
      obtain ⟨⟨k,s⟩,rfl⟩ := (unpack t).symm.surjective q
      change c (label m t (.inl (b,false,i,slot k s))) ≠ c (label m t (.inl (b,true,π b i,slot k s)))
      rw [label_slot,label_slot]
      exact hm b i k s (decide_eq_true h)

theorem numberedDegree {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (x : Numbered m t) :
    Degree (numberedEdges w) x ≤ 3 := by
  have h := degree_map (label m t).symm.toEmbedding (graph w) (label m t x)
  change Degree (numberedEdges w) ((label m t).symm (label m t x)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h.le.trans (graph_degree w _)

theorem exactDegree {m t : Nat} (w : Bool → Fin m → Fin t → Bool) (x : Numbered m t) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((numberedEdges w).filter (fun u => u.1=x ∨ u.2=x)).card ≤ 3 := by
  let p (u : Edge (Numbered m t)) := u.1=x ∨ u.2=x
  let q : DecidablePred p := fun u => by unfold p; infer_instance
  have h := @Finset.filter_congr_decidable _ (numberedEdges w) p
    (fun u => Classical.propDecidable (p u)) q
  exact (congrArg Finset.card h).le.trans (numberedDegree w x)

end

end PEqualNP.Outside.L_lib_25651


namespace PEqualNP.Outside.L_lib_25651

open Finset

def word {m r : Nat} (x : Fin m → Fin r → Bool) (_ : Bool) (i : Fin m) :
    Fin (r+r) → Bool := Fin.addCases (x i) (fun j => !(x i j))

theorem bad_dist {m r : Nat} (x : Fin m → Fin r → Bool) (i j : Fin m) :
    (Bad (word x) i j).card = dist (x i) (x j) := by
  unfold Bad dist
  have count {s : Nat} (p : Fin s → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ j, if p j then 1 else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := Nat) p univ).symm
  simp only [count]
  rw [Fin.sum_univ_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [word, Fin.addCases_left, Fin.addCases_right]
  cases hi : x i a <;> cases hj : x j a <;> simp

theorem dist_bounds {m k r E : Nat} {x : Fin m → Fin r → Bool} (hk : 2 ≤ k)
    (he : 4*k*E ≤ r) (hx : ∀ i j, i ≠ j → |score (x i) (x j)| ≤ (r:ℝ)/(2*k))
    (i j : Fin m) (h : i ≠ j) :
    (k-1)*(r+r) + 4*k*E ≤ 4*k*dist (x i) (x j) ∧
    4*k*dist (x i) (x j) ≤ (k+1)*(r+r) := by
  have hkp : (0:ℝ) < 2*k := by exact_mod_cast (by omega : 0 < 2*k)
  obtain ⟨hl,hu⟩ := abs_le.mp (hx i j h)
  have hl' := (le_div_iff₀ hkp).mp (neg_le.mp hl)
  have hu' := (le_div_iff₀ hkp).mp hu
  unfold score at hl' hu'
  have he' : 4*(k:ℝ)*E ≤ r := by exact_mod_cast he
  have hs : ((k-1:Nat):ℝ) = (k:ℝ)-1 := Nat.cast_sub (by omega)
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    rw [hs]
    linarith
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith

end PEqualNP.Outside.L_lib_25651

set_option maxHeartbeats 2500000 in
theorem PEqualNP.Outside.L_lib_25651 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m k : Nat) (e : Bool → Nat), 2 ≤ m → 2 ≤ k →
  let I := Fin m
  let P := fun q : Nat => Bool × Bool × I × Fin q
  let V := fun q n : Nat => P q ⊕ Fin n
  let Edges := fun q n : Nat => Finset (V q n × V q n)
  let simple := fun (q n : Nat) (E : Edges q n) =>
    ∀ p ∈ E, p.1 ≠ p.2 ∧ (p.2,p.1) ∉ E
  let deg := fun (q n : Nat) (E : Edges q n) (x : V q n) =>
    (E.filter (fun p => p.1 = x ∨ p.2 = x)).card
  let fits := fun (q n : Nat) (E : Edges q n) (π : Bool → Equiv.Perm I)
      (D : Bool → I → Finset (Fin q)) =>
    ∃ c : V q n → Fin 3, (∀ p ∈ E, c p.1 ≠ c p.2) ∧
      ∀ b i k, k ∉ D b i → c (Sum.inl (b,false,i,k)) ≠ c (Sum.inl (b,true,π b i,k))
  ∃ t : Nat, 0 < t ∧ t ≤ 128*k^2*(Nat.clog 2 m+1) + 8*k*(e false+e true) ∧
    let q := 4*t
    ∃ (n : Nat) (E : Edges q n), simple q n E ∧ n + 4*m*q ≤ 41*m*t ∧
      E.card ≤ 61*m*t ∧ (∀ v, deg q n E v ≤ 3) ∧
      ∀ (π : Bool → Equiv.Perm I) (D : Bool → I → Finset (Fin q)),
        (∀ b i, (D b i).card ≤ e b) →
        let h := (Finset.univ.filter (fun i => π false i ≠ π true i)).card
        let newCost := fun (Y : Bool → I → Finset (Fin q)) =>
          ∑ b : Bool, ∑ i : I, (Y b i \ D b i).card
        let succeeds := fun (Y : Bool → I → Finset (Fin q)) =>
          (∀ b i, D b i ⊆ Y b i) ∧ fits q n E π Y
        (∀ Y, succeeds Y → (k-1)*t*h ≤ 4*k*newCost Y) ∧
        ∃ Y, succeeds Y ∧ 4*k*newCost Y ≤ (k+1)*t*h) := by
  open PEqualNP.Outside.L_lib_25651 Finset in
  intro m k e hm hk I P V Edges simple deg fits
  let r := 64*k^2*(Nat.clog 2 m+1) + 4*k*(e false+e true)
  let t := r+r
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨x,hx⟩ := code (m := m) (r := r) hk (by dsimp [r]; omega)
  have H := dist_bounds (E := e false+e true) hk (by dsimp [r]; omega) hx
  refine ⟨t, by dsimp [t]; omega, by dsimp [t,r]; ring_nf; omega, ?_⟩
  intro q
  let w := word x
  refine ⟨25*m*t, numberedEdges w, simple_map _ (graph_simple w), by dsimp [q]; exact le_of_eq (by ring), ?_, exactDegree w, ?_⟩
  · exact ((Finset.card_map _).trans (graph_card w)).le
  intro π D hD h cost succeeds
  let σ := (π false).trans (π true).symm
  have hσ (i : I) : π false i = π true (σ i) := ((π true).apply_symm_apply _).symm
  let B (i : I) := (Bad w i (σ i)).card
  let A := Finset.univ.filter (fun i : I => π false i ≠ π true i)
  have hh : h = A.card := by
    apply congrArg Finset.card
    ext z
    simp only [A, Finset.mem_filter]
  have ha (i : I) : i ∈ A ↔ i ≠ σ i := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hσ i, (π true).injective.ne_iff, ne_comm]
  have hzero (i : I) (hi : i ∉ A) : B i = 0 := by
    have eq : i = σ i := by simpa only [ha, not_not] using hi
    dsimp only [B,w]
    rw [bad_dist, ← eq]
    simp [PEqualNP.Outside.L_lib_25651.dist]
  let use (Y : Bool → I → Finset (Fin q)) (b : Bool) (i : I) := (Y b i \ D b i).card
  have cost_eq (Y) : cost Y = ∑ i, (use Y false i + use Y true (σ i)) := by
    dsimp only [cost,use]
    rw [Fintype.sum_bool, Finset.sum_add_distrib, σ.sum_comp (fun i => (Y true i \ D true i).card)]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      apply congrArg Finset.card <;> ext z <;> simp only [Finset.mem_sdiff]
  constructor
  · intro Y hY
    obtain ⟨incl, coloring⟩ := hY
    have chk := (checks_preimages w π (fun b i => (Y b i).card)).mp
      ((budgets w π _).mp ⟨Y, fun _ _ => le_rfl, (fits_numbered w π Y).mp coloring⟩)
    have per (i : I) (hi : i ∈ A) : (k-1)*t ≤ 4*k*(use Y false i + use Y true (σ i)) := by
      have c := chk i (σ i) (hσ i)
      dsimp only [w] at c
      rw [bad_dist] at c
      have bd := (H i (σ i) ((ha i).mp hi)).1
      have f := Finset.card_sdiff_add_card_eq_card (incl false i)
      have g := Finset.card_sdiff_add_card_eq_card (incl true (σ i))
      have ee := Nat.add_le_add (hD false i) (hD true (σ i))
      dsimp only [use,t]
      have bound : dist (x i) (x (σ i)) ≤
          ((Y false i \ D false i).card + (Y true (σ i) \ D true (σ i)).card) +
          (e false + e true) := by omega
      have u := Nat.mul_le_mul_left (4*k) bound
      rw [Nat.mul_add] at u
      omega
    rw [hh]
    rw [cost_eq, Finset.mul_sum]
    calc
      _ = ∑ _ ∈ A, (k-1)*t := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum per
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  · let budget (b : Bool) (i : I) := if b then 0 else B i
    have chk : Checks w π budget := (checks_preimages w π budget).mpr (by
      intro i j hj
      have eq := (π true).injective ((hσ i).symm.trans hj)
      subst j
      simp [budget,B])
    obtain ⟨Z,hZ,fit⟩ := (budgets w π budget).mpr chk
    let Y (b : Bool) (i : I) := D b i ∪ Z b i
    refine ⟨Y, ⟨fun _ _ => Finset.subset_union_left, ?_⟩, ?_⟩
    · obtain ⟨c,edges,ok⟩ := (fits_numbered w π Z).mpr fit
      exact ⟨c,edges, fun b i l hl => ok b i l (fun h => hl (Finset.mem_union_right _ h))⟩
    · have sub (b i) : use Y b i ≤ budget b i := (Finset.card_le_card (show
          Y b i \ D b i ⊆ Z b i from fun z hz =>
            (Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).resolve_left (Finset.mem_sdiff.mp hz).2)).trans (hZ b i)
      have per (i : I) : 4*k*(use Y false i + use Y true (σ i)) ≤
          (if i ∈ A then (k+1)*t else 0) := by
        have f : use Y false i ≤ B i := sub false i
        have g : use Y true (σ i) = 0 := Nat.le_zero.mp (sub true (σ i))
        rw [g,add_zero]
        by_cases hi : i ∈ A
        · rw [if_pos hi]
          apply (Nat.mul_le_mul_left _ f).trans
          dsimp only [B,w]
          rw [bad_dist]
          exact (H i (σ i) ((ha i).mp hi)).2
        · rw [if_neg hi]
          rw [hzero i hi] at f
          simp [Nat.le_zero.mp f]
      rw [cost_eq, Finset.mul_sum]
      exact (Finset.sum_le_sum (fun i _ => per i)).trans_eq (by
        rw [hh]
        simp [Finset.sum_ite, Nat.mul_comm])
