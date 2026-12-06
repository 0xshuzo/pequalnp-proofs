import PEqualNP.Defs
import Mathlib.Data.Nat.Dist

namespace PEqualNP.Outside.L_lib_25652

abbrev Box {d : Nat} (s : Fin d → Nat) := (j : Fin d) → Fin (s j + 1)

def Adj {d : Nat} {s : Fin d → Nat} (u v : Box s) : Prop :=
  (∑ j, Nat.dist (u j).val (v j).val) = 1

def Step (a b : Int) : Prop := b = a + 1 ∨ b = a - 1

def col (a : Int) : Fin 3 := ⟨(a % 3).toNat, by omega⟩

def sign (a b : Fin 3) : Int := if b = a + 1 then 1 else -1

lemma step_ne {a b : Int} (h : Step a b) : col a ≠ col b := by
  intro he
  have := congrArg Fin.val he
  simp only [col] at this
  rcases h with rfl | rfl <;> omega

lemma sign_col {a b : Int} (h : Step a b) : sign (col a) (col b) = b - a := by
  have eq : col b = col a + 1 ↔ (b % 3).toNat = ((a % 3).toNat + 1) % 3 := by
    rw [Fin.ext_iff]; rfl
  unfold sign
  simp only [eq]
  rcases h with rfl | rfl <;> split <;> omega

lemma advance {a : Int} {b : Fin 3} (h : col a ≠ b) :
    col (a + sign (col a) b) = b := by
  have hb := b.isLt
  rw [Ne, Fin.ext_iff] at h
  rw [Fin.ext_iff]
  have eq : b = col a + 1 ↔ b.val = ((a % 3).toNat + 1) % 3 := by
    rw [Fin.ext_iff]; rfl
  by_cases e : b = col a + 1
  · have := eq.mp e
    simp only [sign, col] at *; omega
  · have := mt eq.mpr e
    simp only [sign, col] at *; omega

lemma step_add (a : Int) (b c : Fin 3) : Step a (a + sign b c) := by
  unfold Step sign
  split <;> omega

lemma transport {a b c e : Int} (ab : Step a b) (ac : Step a c) (be : Step b e)
    (hne : col c ≠ col e) : Step c e := by
  rw [Ne, Fin.ext_iff] at hne
  simp only [col] at hne
  unfold Step at *
  omega

def ix (n t : Nat) : Fin (n+3) := ⟨t % (n+3), Nat.mod_lt _ (by omega)⟩

lemma ix_succ (n t : Nat) : ix n (t+1) = ix n t + 1 := by
  apply Fin.ext
  change (t+1)%(n+3) = (t%(n+3) + 1)%(n+3)
  simp

lemma ix_period (n t : Nat) : ix n (t+(n+3)) = ix n t := by
  apply Fin.ext; simp [ix]

structure Lift {d : Nat} (s : Fin d → Nat) (n : Nat) where
  ht : Nat → Box s → Int
  wind : Int
  horiz : ∀ t y, Step (ht t y) (ht (t+1) y)
  vert : ∀ t u v, Adj u v → Step (ht t u) (ht t v)
  period : ∀ t y, ht (t+(n+3)) y = ht t y + wind
  triple : wind % 3 = 0

lemma lift_exists {d n : Nat} (s : Fin d → Nat) (f : Nat → Box s → Fin 3)
    (fh : ∀ t y, f t y ≠ f (t+1) y)
    (fv : ∀ t u v, Adj u v → f t u ≠ f t v)
    (fp : ∀ t y, f (t+(n+3)) y = f t y) :
    ∃ h : Lift s n, ∀ t y, col (h.ht t y) = f t y := by
  induction d with
  | zero =>
    let o : Box s := fun j => j.elim0
    have uniq (y : Box s) : y = o := funext fun j => j.elim0
    let H : Nat → Int := Nat.rec ((f 0 o).val : Int)
      (fun t a => a + sign (f t o) (f (t+1) o))
    have hc (t : Nat) : col (H t) = f t o := by
      induction t with
      | zero =>
        apply Fin.ext
        change (((f 0 o).val : Int) % 3).toNat = _
        have := (f 0 o).isLt
        omega
      | succ t ih =>
        change col (H t + sign (f t o) (f (t+1) o)) = _
        rw [← ih]; apply advance; rw [ih]; exact fh _ _
    let w := H (n+3) - H 0
    have hp (t : Nat) : H (t+(n+3)) = H t + w := by
      induction t with
      | zero => simp [w]
      | succ t ih =>
        rw [Nat.succ_add]
        change H (t+(n+3)) + sign _ _ = H t + sign _ _ + w
        rw [ih, fp, show t+(n+3)+1=t+1+(n+3) by omega, fp]; omega
    have hw : w % 3 = 0 := by
      have he : col (H (n+3)) = col (H 0) := by
        rw [hc (n+3), hc 0]; simpa using fp 0 o
      have := congrArg Fin.val he
      simp only [col] at this
      dsimp [w]; omega
    refine ⟨⟨fun t _ => H t, w, fun t _ => step_add .., ?_, fun t _ => hp t, hw⟩, ?_⟩
    · intro t u v h; simp [Adj] at h
    · intro t y; rw [uniq y]; exact hc t
  | succ d ih =>
    let r := fun j : Fin d => s j.succ
    let put (i : Fin (s 0+1)) (y : Box r) : Box s := Fin.cons i y
    have dist (i j : Fin (s 0+1)) (u v : Box r) :
        Adj (put i u) (put j v) ↔
        Nat.dist i.val j.val + (∑ l, Nat.dist (u l).val (v l).val) = 1 := by
      simp [Adj, put, Fin.sum_univ_succ]
    obtain ⟨base, hb⟩ := ih r (fun t y => f t (put 0 y)) (fun t y => fh _ _)
      (fun t u v h => fv _ _ _ ((dist ..).2 (by simpa [Adj] using h))) (fun t y => fp ..)
    let level (a : Nat) : Fin (s 0 + 1) := ⟨min a (s 0), by omega⟩
    let F (a t : Nat) (y : Box r) := f t (put (level a) y)
    let H (a t : Nat) (y : Box r) : Int := Nat.rec (base.ht t y)
      (fun i z => z + sign (F i t y) (F (i+1) t y)) a
    have side (a t : Nat) (y : Box r) : Step (H a t y) (H (a+1) t y) := step_add ..
    have hc (a : Nat) (ha : a ≤ s 0) (t : Nat) (y : Box r) : col (H a t y) = F a t y := by
      induction a with
      | zero => simpa [H, F, level] using hb t y
      | succ a ih =>
        have e := ih (by omega)
        change col (H a t y + sign (F a t y) (F (a+1) t y)) = _
        rw [← e]; apply advance; rw [e]
        apply fv
        apply (dist ..).2
        simp [level, Nat.dist, Nat.min_eq_left ha, Nat.min_eq_left (show a ≤ s 0 by omega)]
    have hor (a : Nat) (ha : a ≤ s 0) (t : Nat) (y : Box r) :
        Step (H a t y) (H a (t+1) y) := by
      induction a with
      | zero => exact base.horiz .. 
      | succ a ih =>
        apply transport (ih (by omega)) (side ..) (side ..)
        rw [hc _ ha, hc _ ha]; exact fh _ _
    have ver (a : Nat) (ha : a ≤ s 0) (t : Nat) (u v : Box r) (adj : Adj u v) :
        Step (H a t u) (H a t v) := by
      induction a with
      | zero => exact base.vert _ _ _ adj
      | succ a ih =>
        apply transport (ih (by omega)) (side ..) (side ..)
        rw [hc _ ha, hc _ ha]
        exact fv _ _ _ ((dist ..).2 (by simpa [Adj] using adj))
    have per (a t : Nat) (y : Box r) : H a (t+(n+3)) y = H a t y + base.wind := by
      induction a with
      | zero => exact base.period .. 
      | succ a ih =>
        change H a (t+(n+3)) y + sign (f _ _) (f _ _) = H a t y + sign (f _ _) (f _ _) + _
        rw [ih, fp, fp]; omega
    let tail (u : Box s) : Box r := fun j => u j.succ
    have eta (u : Box s) : put (level (u 0).val) (tail u) = u := by
      funext j; refine Fin.cases ?_ (fun l => ?_) j
      · apply Fin.ext; exact Nat.min_eq_left (by have := (u 0).isLt; omega)
      · rfl
    refine ⟨⟨fun t u => H (u 0).val t (tail u), base.wind,
      fun t u => hor _ (by have := (u 0).isLt; omega) _ _, ?_, fun t u => per .., base.triple⟩, ?_⟩
    · intro t u v adj
      have hu := (u 0).isLt
      have hv := (v 0).isLt
      unfold Adj at adj
      rw [Fin.sum_univ_succ] at adj
      by_cases e : (u 0).val = (v 0).val
      · rw [e]; apply ver _ (by omega)
        simpa [Adj, tail, e] using adj
      · have hz : (∑ j : Fin d, Nat.dist (u j.succ).val (v j.succ).val) = 0 := by
          have := Nat.dist_pos_of_ne e; omega
        have eq : tail u = tail v := by
          funext j; apply Fin.ext; apply Nat.eq_of_dist_eq_zero
          exact (Finset.sum_eq_zero_iff.mp hz) j (Finset.mem_univ _)
        rw [eq]
        unfold Nat.dist at adj
        rcases (show (v 0).val = (u 0).val+1 ∨ (u 0).val = (v 0).val+1 by omega) with a|a
        · rw [a]; exact side ..
        · rw [a]; have := side (v 0).val t (tail v); unfold Step at *; omega
    · intro t u
      change col (H _ _ _) = _
      rw [hc _ (by have := (u 0).isLt; omega)]
      exact congrArg (f t) (eta u)

def fold (m a z : Int) : Int := z - 6*((z-a)/m) - 2*min ((z-a)%m) 3

lemma fold_rep {m : Int} (hm : 3 ≤ m) (a r q : Int) (h0 : 0 ≤ r) (hr : r < m) :
    fold m a (a+r+q*m) = a+r+q*m - 6*q - 2*min r 3 := by
  unfold fold
  rw [show a+r+q*m-a = r+q*m by omega, Int.add_mul_ediv_right _ _ (by omega),
    Int.add_mul_emod_self_right, Int.ediv_eq_zero_of_lt h0 hr, Int.emod_eq_of_lt h0 hr]
  simp

lemma fold_period {m : Int} (hm : 3 ≤ m) (a z : Int) :
    fold m a (z+m) = fold m a z + (m-6) := by
  unfold fold
  rw [show z+m-a=z-a+1*m by omega, Int.add_mul_ediv_right _ _ (by omega),
    Int.add_mul_emod_self_right]; omega

lemma fold_up {m : Int} (hm : 3 ≤ m) (a z : Int) : Step (fold m a z) (fold m a (z+1)) := by
  let r := (z-a)%m
  let q := (z-a)/m
  have h0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr : r < m := Int.emod_lt_of_pos _ (by omega)
  have hz : z = a+r+q*m := by
    have := Int.emod_add_mul_ediv (z-a) m
    dsimp [r,q]; rw [mul_comm ((z-a)/m)]; omega
  rw [hz, fold_rep hm _ _ _ h0 hr]
  by_cases h : r+1 < m
  · rw [show a+r+q*m+1=a+(r+1)+q*m by omega, fold_rep hm _ _ _ (by omega) h]
    unfold Step; omega
  · rw [show a+r+q*m+1=a+0+(q+1)*m by rw [add_mul, one_mul]; omega,
      fold_rep hm _ _ _ (by omega) (by omega), add_mul, one_mul]
    unfold Step; omega

lemma fold_step {m : Int} (hm : 3 ≤ m) (a : Int) {z v : Int} (h : Step z v) :
    Step (fold m a z) (fold m a v) := by
  rcases h with h|h
  · rw [h]; apply fold_up hm
  · have := fold_up hm a v; rw [show v+1=z by omega] at this; unfold Step at *; omega

lemma hole {k m : Nat} (hm : 2*k < m) (p : Fin k → Int) :
    ∃ a : Int, ∀ i, (p i-a)%(m:Int) ≠ 1 ∧ (p i-a)%(m:Int) ≠ 2 := by
  classical
  let ix' (z : Int) : Fin m := ⟨(z%(m:Int)).toNat, by
    have := Int.emod_lt_of_pos z (show 0 < (m:Int) by omega); omega⟩
  let bad (j : Int) := Finset.univ.image (fun i => ix' (p i-j))
  have size (j : Int) : (bad j).card ≤ k := by
    simpa [bad] using (Finset.card_image_le (f := fun i => ix' (p i-j)) (s := Finset.univ))
  have small : (bad 1 ∪ bad 2).card < m := by
    have := Finset.card_union_le (bad 1) (bad 2); have := size 1; have := size 2; omega
  obtain ⟨a, ha⟩ : ∃ a : Fin m, a ∉ bad 1 ∪ bad 2 := by
    by_contra! h
    have e := Finset.eq_univ_of_forall h
    rw [e] at small; simp at small
  refine ⟨a.val, fun i => ?_⟩
  have ex (j : Int) (e : (p i-a.val)%(m:Int) = j) : a ∈ bad j := by
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, Fin.ext ?_⟩
    have hd := Int.emod_add_mul_ediv (p i-a.val) (m:Int)
    rw [e] at hd
    change ((p i-j)%(m:Int)).toNat = a.val
    rw [show p i-j=a.val+(m:Int)*((p i-a.val)/m) by omega, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)]
    simp
  exact ⟨fun h => ha (Finset.mem_union_left _ (ex 1 h)), fun h => ha (Finset.mem_union_right _ (ex 2 h))⟩

def cap (k parity : Nat) := if parity = 0 then 6*(k/3) else 3+6*((2*k-3)/6)

lemma wind_parity {n d : Nat} {s : Fin d → Nat} (h : Lift s n) :
    h.wind % 2 = ((n+3 : Nat) : Int) % 2 := by
  let y : Box s := fun _ => 0
  have e (t : Nat) : (h.ht t y - h.ht 0 y) % 2 = (t:Int)%2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := h.horiz t y
      unfold Step at this
      push_cast; omega
  have := e (n+3)
  rw [show n+3=0+(n+3) by omega, h.period] at this
  simpa using this

def Pins {n d k : Nat} {s : Fin d → Nat} (p : Fin k → Fin (n+3) × Box s)
    (L : Fin k → Fin 3 → Bool) (h : Lift s n) : Prop :=
  ∀ i, L i (col (h.ht (p i).1.val (p i).2)) = true

lemma shrink {n d k : Nat} {s : Fin d → Nat} (p : Fin k → Fin (n+3) × Box s)
    (L : Fin k → Fin 3 → Bool) (h : Lift s n) (fit : Pins p L h) :
    ∃ g : Lift s n, Pins p L g ∧ g.wind.natAbs ≤ cap k ((n+3)%2) := by
  classical
  by_cases good : h.wind.natAbs ≤ cap k ((n+3)%2)
  · exact ⟨h,fit,good⟩
  let m := h.wind.natAbs
  have sg : h.wind = (m:Int) ∨ h.wind = -(m:Int) := by dsimp [m]; omega
  have par := wind_parity h
  have tri := h.triple
  have big : 2*k < m ∧ 6 ≤ m := by
    change ¬m ≤ cap k ((n+3)%2) at good
    unfold cap at good
    split at good <;> omega
  obtain ⟨a,ha⟩ := hole big.1 (fun i => h.ht (p i).1.val (p i).2)
  let w := if h.wind ≥ 0 then (m:Int)-6 else -((m:Int)-6)
  have hm : 3 ≤ (m:Int) := by omega
  let g : Lift s n := {
    ht := fun t u => fold m a (h.ht t u)
    wind := w
    horiz := fun t u => fold_step hm _ (h.horiz t u)
    vert := fun t u v e => fold_step hm _ (h.vert t u v e)
    period := by
      intro t u; rw [h.period]
      rcases sg with e|e
      · rw [e,fold_period hm]; dsimp [w]; split <;> omega
      · have eq := fold_period hm a (h.ht t u+h.wind)
        rw [show h.ht t u+h.wind+m=h.ht t u by omega] at eq
        dsimp [w]; split <;> omega
    triple := by dsimp [w]; split <;> omega }
  have keep : Pins p L g := by
    intro i
    have e := ha i
    have r0 := Int.emod_nonneg (h.ht (p i).1.val (p i).2-a) (show (m:Int) ≠ 0 by omega)
    have c : col (g.ht (p i).1.val (p i).2) = col (h.ht (p i).1.val (p i).2) := by
      apply Fin.ext
      simp only [g, fold, col]; omega
    rw [c]; exact fit i
  have dec : g.wind.natAbs < h.wind.natAbs := by
    change w.natAbs < m
    dsimp [w]; split <;> omega
  exact shrink p L g keep
termination_by h.wind.natAbs
decreasing_by assumption

def Fits {n d k : Nat} {s : Fin d → Nat} (p : Fin k → Fin (n+3) × Box s)
    (L : Fin k → Fin 3 → Bool) (c : Fin (n+3) → Box s → Fin 3) : Prop :=
  (∀ x y, c x y ≠ c (x+1) y) ∧ (∀ x u v, Adj u v → c x u ≠ c x v) ∧
    ∀ i, L i (c (p i).1 (p i).2) = true

def drift {n d : Nat} {s : Fin d → Nat} (c : Fin (n+3) → Box s → Fin 3) : Int :=
  ∑ x, sign (c x (fun _ => 0)) (c (x+1) (fun _ => 0))

def Covers (k parity bound : Nat) := ∀ (n d : Nat) (s : Fin d → Nat)
    (p : Fin k → Fin (n+3) × Box s) (L : Fin k → Fin 3 → Bool),
    (n+3)%2 = parity → (∃ c, Fits p L c) →
    ∃ c, Fits p L c ∧ (drift (n := n) (s := s) c).natAbs ≤ bound

lemma ix_val {n : Nat} (x : Fin (n+3)) : ix n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

def paint {n d : Nat} {s : Fin d → Nat} (h : Lift s n) (x : Fin (n+3)) (y : Box s) :=
  col (h.ht x.val y)

lemma paint_next {n d : Nat} {s : Fin d → Nat} (h : Lift s n) (x : Fin (n+3)) (y : Box s) :
    paint h (x+1) y = col (h.ht (x.val+1) y) := by
  have val : (x+1).val = (x.val+1)%(n+3) := by rfl
  unfold paint; rw [val]
  by_cases e : x.val+1 < n+3
  · rw [Nat.mod_eq_of_lt e]
  · have eq : x.val+1=n+3 := by have := x.isLt; omega
    rw [eq, Nat.mod_self]
    have per := h.period 0 y
    simp only [Nat.zero_add] at per
    rw [per]
    apply Fin.ext; have := h.triple; simp only [col]; omega

lemma measure {n d : Nat} {s : Fin d → Nat} (h : Lift s n) :
    drift (paint h) = h.wind := by
  let y : Box s := fun _ => 0
  unfold drift
  calc
    _ = ∑ x : Fin (n+3), (h.ht (x.val+1) y - h.ht x.val y) := by
      apply Finset.sum_congr rfl
      intro x _; rw [paint_next]; apply sign_col (h.horiz ..)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun t => h.ht (t+1) y - h.ht t y),
        Finset.sum_range_sub (fun t => h.ht t y)]
      have := h.period 0 y; simp only [Nat.zero_add] at this; omega

lemma upper {k parity bound : Nat} (ok : cap k parity ≤ bound) : Covers k parity bound := by
  intro n d s p L e ⟨c,hc⟩
  obtain ⟨h,he⟩ := lift_exists (n := n) s (fun t => c (ix n t))
    (fun t y => by rw [ix_succ]; exact hc.1 _ _)
    (fun t => hc.2.1 _) (fun t y => by rw [ix_period])
  have pins : Pins p L h := by
    intro i; rw [he, ix_val]; exact hc.2.2 i
  obtain ⟨g, gp, gb⟩ := shrink p L h pins
  refine ⟨paint g, ⟨?_, ?_, gp⟩, ?_⟩
  · intro x y; rw [paint_next]; exact step_ne (g.horiz ..)
  · intro x u v ha; exact step_ne (g.vert _ _ _ ha)
  · rw [measure]; rw [e] at gb; omega

lemma base_col (n : Nat) (hn : (n+3)%3 = 0) (t : Nat) :
    col (ix n t).val = col (t:Int) := by
  apply Fin.ext
  simp only [ix, col]
  exact Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hn)

lemma cycle_col (n : Nat) (hn : (n+3)%3 = 0) (x : Fin (n+3)) :
    col (x+1).val = col x.val + 1 := by
  have ex := base_col n hn (x.val+1)
  rw [ix_succ, ix_val] at ex
  rw [ex]; apply Fin.ext
  change (((x.val+1 : Nat) : Int)%3).toNat = (((x.val:Int)%3).toNat+1)%3
  push_cast; omega

lemma lower_large {k bound n : Nat} (cov : Covers k ((n+3)%2) bound)
    (hk : n+3 ≤ 2*k) (hn : (n+3)%3 = 0) : n+3 ≤ bound := by
  let s : Fin 0 → Nat := fun j => j.elim0
  let y : Box s := fun _ => 0
  let p (i : Fin k) : Fin (n+3) × Box s := (ix n (2*i.val), y)
  let L (i : Fin k) (z : Fin 3) := decide (z = col (p i).1.val)
  have hex : ∃ c, Fits p L c := by
    refine ⟨fun x _ => col x.val, ?_, ?_, ?_⟩
    · intro x _; change col x.val ≠ col (x+1).val
      rw [cycle_col n hn]; exact (by decide : ∀ z : Fin 3, z ≠ z+1) _
    · intro x u v ha; simp [Adj] at ha
    · intro i; simp [L]
  obtain ⟨c,hc,hb⟩ := cov n 0 s p L rfl hex
  let f (t : Nat) := c (ix n t) y
  have pin (t : Nat) (ht : t < n+3) (ev : t%2 = 0) : f t = col t := by
    let i : Fin k := ⟨t/2, by omega⟩
    have e := hc.2.2 i
    have he : 2*i.val=t := by dsimp [i]; omega
    change decide (c (ix n (2*i.val)) y = col (ix n (2*i.val)).val) = true at e
    rw [he,base_col n hn] at e
    exact of_decide_eq_true e
  have pins (t : Nat) (ht : t ≤ n+3) (ev : t%2 = 0) : f t = col t := by
    rcases lt_or_eq_of_le ht with h|rfl
    · exact pin t h ev
    · have h0 := pin 0 (by omega) rfl
      have he : ix n (n+3) = ix n 0 := by simpa using ix_period n 0
      change c (ix n (n+3)) y = _
      rw [he]; change f 0 = _; rw [h0]
      apply Fin.ext
      simp [col, Int.toNat_emod]; omega
  have adj (t : Nat) : f t ≠ f (t+1) := by
    unfold f; rw [ix_succ]; exact hc.1 _ _
  have allcol (t : Nat) (ht : t < n+3) : f t = col t := by
    by_cases even : t%2=0
    · exact pin _ ht even
    · have a := adj (t-1)
      rw [show t-1+1=t by omega, pins _ (by omega) (by omega)] at a
      have b := adj t
      rw [pins (t+1) (by omega) (by omega)] at b
      rw [Ne, Fin.ext_iff] at a b
      apply Fin.ext
      simp only [col] at a b ⊢
      have := (f t).isLt; omega
  have atx (x : Fin (n+3)) : c x y = col x.val := by
    simpa only [f, ix_val] using allcol x.val x.isLt
  have eq : drift c = (n+3 : Nat) := by
    unfold drift
    change (∑ x, sign (c x y) (c (x+1) y)) = _
    simp only [atx, cycle_col n hn, sign, ite_true]
    simp
  rw [eq] at hb; omega

lemma lower_three {k bound : Nat} (cov : Covers k 1 bound) : 3 ≤ bound := by
  let s : Fin 0 → Nat := fun j => j.elim0
  let y : Box s := fun _ => 0
  let p (_ : Fin k) : Fin (0+3) × Box s := (0,y)
  let L (_ : Fin k) (_ : Fin 3) := true
  have hex : ∃ c, Fits p L c := by
    refine ⟨fun x _ => x, ?_, ?_, fun _ => rfl⟩
    · intro x _; exact (by decide : ∀ z : Fin 3, z ≠ z+1) _
    · intro x u v ha; simp [Adj] at ha
  obtain ⟨c,hc,hb⟩ := cov 0 0 s p L rfl hex
  have tri : ∀ f : Fin 3 → Fin 3, (∀ x, f x ≠ f (x+1)) →
      (∑ x, sign (f x) (f (x+1))).natAbs = 3 := by decide +kernel
  have eq : (drift c).natAbs = 3 := tri (fun x => c x y) (fun x => hc.1 x y)
  omega

lemma lower {k bound : Nat} (p : Fin 2) (cov : Covers k p.val bound) : cap k p.val ≤ bound := by
  let m := cap k p.val
  change m ≤ bound
  by_cases zero : m = 0
  · omega
  by_cases three : m = 3
  · have e : p.val = 1 := by dsimp [m,cap] at three; split at three <;> have := p.isLt <;> omega
    rw [three]; rw [e] at cov; exact lower_three cov
  have hm : 3 ≤ m ∧ m ≤ 2*k ∧ m%3=0 ∧ m%2=p.val := by
    have hp := p.isLt
    by_cases e : p.val = 0 <;> simp only [m, cap, e, ↓reduceIte] at zero three ⊢ <;> omega
  let n := m-3
  have e : n+3=m := by dsimp [n]; omega
  rw [← e]
  apply lower_large (k := k)
  · rwa [e,hm.2.2.2]
  · omega
  · omega

lemma eq_if {A B : Type} [DecidableEq A] (a b : A) (x y : B) :
    @ite B (a=b) (Classical.propDecidable _) x y = (if a=b then x else y) :=
  congrArg (fun dec => @ite B (a=b) dec x y) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_lib_25652

open PEqualNP.Outside.L_lib_25652

theorem PEqualNP.Outside.L_lib_25652 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let box := fun (d : Nat) (s : Fin d → Nat) => (j : Fin d) → Fin (s j+1)
let fits := fun {n d k : Nat} {s : Fin d → Nat} (p : Fin k → Fin (n+3) × box d s)
    (L : Fin k → Fin 3 → Bool) (c : Fin (n+3) → box d s → Fin 3) =>
  (∀ x y, c x y ≠ c (x+1) y) ∧
  (∀ x u v, (∑ j : Fin d, Nat.dist (u j).val (v j).val) = 1 → c x u ≠ c x v) ∧
  ∀ i, L i (c (p i).1 (p i).2) = true
let drift := fun {n d : Nat} {s : Fin d → Nat} (c : Fin (n+3) → box d s → Fin 3) =>
  ∑ x : Fin (n+3), if c (x+1) (fun _ => 0) = c x (fun _ => 0) + 1 then (1 : Int) else -1
let covers := fun (k parity bound : Nat) => ∀ (n d : Nat) (s : Fin d → Nat)
    (p : Fin k → Fin (n+3) × box d s) (L : Fin k → Fin 3 → Bool),
    (n+3)%2 = parity → (∃ c, fits p L c) →
    ∃ c, fits p L c ∧ (drift (n := n) (s := s) c).natAbs ≤ bound
∀ (k bound : Nat) (parity : Fin 2),
  covers k parity.val bound ↔
    (if parity.val = 0 then 6*(k/3) else 3+6*((2*k-3)/6)) ≤ bound) := by
  dsimp only
  intro k bound parity
  simp only [eq_if (A := Fin 3), eq_if (A := Nat)]
  change Covers k parity.val bound ↔ cap k parity.val ≤ bound
  exact ⟨lower parity, upper⟩
