import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_798
open PEqualNP.CircuitLowerBounds
def third (a b : Fin 3) : Fin 3 := if a = b then a + 1 else -(a + b)

theorem third_ne (a b : Fin 3) : third a b ≠ a ∧ third a b ≠ b := by
  revert a b; decide

theorem ne_add_one (a : Fin 3) : a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by
  revert a; decide

theorem fin3_shape (f : Fin 3 → Fin 3) (h1 : ¬ Function.Injective f) (h2 : ∃ t, f t ≠ f 0) :
    ∃ t1 t2 t3 : Fin 3, t1 ≠ t2 ∧ t3 ≠ t1 ∧ t3 ≠ t2 ∧ f t1 = f t2 ∧ f t3 ≠ f t1 := by
  revert f; decide

theorem fin3_eq (x y a b : Fin 3) (hab : a ≠ b) (h1 : x ≠ a) (h2 : x ≠ b) (h3 : y ≠ a)
    (h4 : y ≠ b) : x = y := by
  revert x y a b; decide

theorem rigid : ∀ (k : ℕ) (col : (Fin k → Fin 3) → Fin 3),
    (∀ u v : Fin k → Fin 3, (∀ c, u c ≠ v c) → col u ≠ col v) →
    ∃ c : Fin k, ∀ u v : Fin k → Fin 3, u c = v c → col u = col v := by
  intro k
  induction k with
  | zero =>
    intro col h
    exact absurd rfl (h Fin.elim0 Fin.elim0 (fun c => c.elim0))
  | succ k ih =>
    intro col hcol
    let F : (Fin k → Fin 3) → Fin 3 → Fin 3 := fun u t => col (Fin.cons t u)
    have hadj : ∀ u v : Fin k → Fin 3, (∀ c, u c ≠ v c) → ∀ t s, t ≠ s → F u t ≠ F v s := by
      intro u v huv t s hts
      apply hcol
      intro c
      refine Fin.cases ?_ (fun c => ?_) c
      · simpa using hts
      · simpa using huv c
    have hcol_eq : ∀ x : Fin (k+1) → Fin 3, col x = F (Fin.tail x) (x 0) := by
      intro x; simp [F]
    by_cases hA : ∃ u, Function.Injective (F u)
    · obtain ⟨u, hu⟩ := hA
      have step : ∀ a b : Fin k → Fin 3, Function.Injective (F a) → (∀ c, a c ≠ b c) →
          F b = F a := by
        intro a b ha hab
        funext s
        obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp ha) (F b s)
        by_cases hts : t = s
        · subst hts; exact ht.symm
        · exact absurd ht (hadj a b hab t s hts)
      have hall : ∀ w, F w = F u := by
        intro w
        let v : Fin k → Fin 3 := fun c => third (u c) (w c)
        have h1 : F v = F u := step u v hu (fun c => (third_ne (u c) (w c)).1.symm)
        have hv : Function.Injective (F v) := h1 ▸ hu
        have h2 : F w = F v := step v w hv (fun c => (third_ne (u c) (w c)).2)
        rw [h2, h1]
      refine ⟨0, fun x y hxy => ?_⟩
      rw [hcol_eq x, hcol_eq y, hall (Fin.tail x), hall (Fin.tail y), hxy]
    · simp only [not_exists] at hA
      have hconst : ∀ u t, F u t = F u 0 := by
        intro u t
        by_contra hne
        obtain ⟨t1, t2, t3, h12, h31, h32, he, hd⟩ := fin3_shape (F u) (hA u) ⟨t, hne⟩
        let v : Fin k → Fin 3 := fun c => u c + 1
        let v' : Fin k → Fin 3 := fun c => u c + 2
        have huv : ∀ c, u c ≠ v c := fun c => (ne_add_one (u c)).1
        have huv' : ∀ c, u c ≠ v' c := fun c => (ne_add_one (u c)).2.1
        have hvv' : ∀ c, v c ≠ v' c := fun c => (ne_add_one (u c)).2.2
        have a1 : F v t1 ≠ F u t2 := fun h => hadj u v huv t2 t1 (Ne.symm h12) h.symm
        have a2 : F v t1 ≠ F u t3 := fun h => hadj u v huv t3 t1 h31 h.symm
        have a3 : F v' t2 ≠ F u t1 := fun h => hadj u v' huv' t1 t2 h12 h.symm
        have a4 : F v' t2 ≠ F u t3 := fun h => hadj u v' huv' t3 t2 h32 h.symm
        have a5 : F v t1 ≠ F v' t2 := hadj v v' hvv' t1 t2 h12
        apply a5
        rw [← he] at a1
        exact fin3_eq _ _ (F u t1) (F u t3) (Ne.symm hd) a1 a2 a3 a4
      let g : (Fin k → Fin 3) → Fin 3 := fun u => F u 0
      have hg : ∀ u v : Fin k → Fin 3, (∀ c, u c ≠ v c) → g u ≠ g v := by
        intro u v huv
        have := hadj u v huv 0 1 (by decide)
        rwa [hconst v 1] at this
      obtain ⟨c, hc⟩ := ih g hg
      refine ⟨c.succ, fun x y hxy => ?_⟩
      rw [hcol_eq x, hcol_eq y, hconst, hconst (Fin.tail y)]
      exact hc _ _ hxy

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stp w

theorem run_nil (w : List Bool) : run [] w = w := rfl
theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (stp w g) := rfl
theorem run_append (g1 g2 : List Gate) (w : List Bool) :
    run (g1 ++ g2) w = run g2 (run g1 w) := by simp [run, List.foldl_append]

theorem run_prefix (gs : List Gate) (w : List Bool) : ∃ r, run gs w = w ++ r := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (stp w g)
    exact ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: r, by rw [run_cons, hr]; simp [stp]⟩

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih => rw [run_cons, ih]; simp [stp]; omega

theorem run_getD (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨r, hr⟩ := run_prefix gs w
  rw [hr, List.getD_append _ _ _ _ hi]

theorem stp_getD_old (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (stp w g).getD i false = w.getD i false := by
  unfold stp; rw [List.getD_append _ _ _ _ hi]

theorem stp_getD_new (w : List Bool) (g : Gate) :
    (stp w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  unfold stp; simp

theorem any_congr' (l : List ℕ) (f g : ℕ → Bool) (h : ∀ b ∈ l, f b = g b) :
    l.any f = l.any g := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
  constructor <;> rintro ⟨b, hb, hv⟩ <;> exact ⟨b, hb, by first | rwa [← h b hb] | rwa [h b hb]⟩

theorem all_congr' (l : List (List ℕ)) (f g : List ℕ → Bool) (h : ∀ b ∈ l, f b = g b) :
    l.all f = l.all g := by
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
  constructor <;> intro hv b hb
  · rw [← h b hb]; exact hv b hb
  · rw [h b hb]; exact hv b hb

def chainG : ℕ → List ℕ → ℕ → List Gate
  | _, [], _ => []
  | a, b :: l, p => ⟨GateOp.or, [a, b]⟩ :: chainG p l (p + 1)

def chainR : ℕ → List ℕ → ℕ → ℕ
  | a, [], _ => a
  | _, _ :: l, p => chainR p l (p + 1)

theorem chainG_length (a : ℕ) (l : List ℕ) (p : ℕ) : (chainG a l p).length = l.length := by
  induction l generalizing a p with
  | nil => rfl
  | cons b l ih => simp [chainG, ih]

theorem chain_spec (l : List ℕ) : ∀ (a p : ℕ) (w : List Bool), w.length = p → a < p →
    (∀ b ∈ l, b < p) →
    (run (chainG a l p) w).getD (chainR a l p) false =
      (w.getD a false || l.any (fun b => w.getD b false)) := by
  induction l with
  | nil => intro a p w _ _ _; simp [chainG, chainR, run]
  | cons b l ih =>
    intro a p w hw ha hl
    simp only [chainG, chainR, run_cons]
    have hb : b < p := hl b (by simp)
    have hlen : (stp w ⟨GateOp.or, [a, b]⟩).length = p + 1 := by simp [stp, hw]
    rw [ih p (p + 1) _ hlen (by omega) (fun b' hb' => by have := hl b' (by simp [hb']); omega)]
    have e1 : (stp w ⟨GateOp.or, [a, b]⟩).getD p false = (w.getD a false || w.getD b false) := by
      rw [← hw, stp_getD_new]; simp [GateOp.eval]
    rw [e1]
    have e2 : ∀ b' ∈ l, (stp w ⟨GateOp.or, [a, b]⟩).getD b' false = w.getD b' false := by
      intro b' hb'; exact stp_getD_old _ _ _ (by have := hl b' (by simp [hb']); omega)
    rw [any_congr' l _ _ e2]
    simp [Bool.or_assoc]

theorem chainR_lt (l : List ℕ) : ∀ (a p : ℕ), a < p → chainR a l p < p + l.length := by
  induction l with
  | nil => intro a p h; simp [chainR]; omega
  | cons b l ih => intro a p _; simp only [chainR, List.length_cons]; have := ih p (p+1) (by omega); omega

def clG : ℕ → ℕ → List (List ℕ) → List Gate
  | _, _, [] => []
  | acc, p, [] :: cls => ⟨GateOp.or, []⟩ :: ⟨GateOp.and, [acc, p]⟩ :: clG (p + 1) (p + 2) cls
  | acc, p, (b :: l) :: cls =>
      chainG b l p ++ ⟨GateOp.and, [acc, chainR b l p]⟩ :: clG (p + l.length) (p + l.length + 1) cls

def clR : ℕ → ℕ → List (List ℕ) → ℕ
  | acc, _, [] => acc
  | _, p, [] :: cls => clR (p + 1) (p + 2) cls
  | _, p, (_ :: l) :: cls => clR (p + l.length) (p + l.length + 1) cls

def cost : List ℕ → ℕ
  | [] => 2
  | _ :: l => l.length + 1

theorem clG_length (cls : List (List ℕ)) : ∀ acc p, (clG acc p cls).length = (cls.map cost).sum := by
  induction cls with
  | nil => intro acc p; rfl
  | cons L cls ih =>
    intro acc p
    cases L with
    | nil => simp [clG, cost, ih]; omega
    | cons b l => simp [clG, cost, ih, chainG_length]; omega

theorem clG_mono (cls : List (List ℕ)) : ∀ acc p, ∀ g ∈ clG acc p cls,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction cls with
  | nil => intro acc p g hg; simp [clG] at hg
  | cons L cls ih =>
    intro acc p g hg
    cases L with
    | nil =>
      simp only [clG, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · simp
      · simp
      · exact ih _ _ g hg
    | cons b l =>
      simp only [clG, List.mem_append, List.mem_cons] at hg
      rcases hg with hg | rfl | hg
      · have : ∀ a p, ∀ g ∈ chainG a l p, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
            g.inputs.length ≤ 2 := by
          clear hg
          induction l with
          | nil => intro a p g hg; simp [chainG] at hg
          | cons b' l ih2 =>
            intro a p g hg
            simp only [chainG, List.mem_cons] at hg
            rcases hg with rfl | hg
            · simp
            · exact ih2 _ _ g hg
        exact this _ _ g hg
      · simp
      · exact ih _ _ g hg

theorem clG_spec (cls : List (List ℕ)) : ∀ (acc p : ℕ) (w : List Bool), w.length = p → acc < p →
    (∀ L ∈ cls, ∀ b ∈ L, b < p) →
    (run (clG acc p cls) w).getD (clR acc p cls) false =
      (w.getD acc false && cls.all (fun L => L.any (fun b => w.getD b false))) := by
  induction cls with
  | nil => intro acc p w _ _ _; simp [clG, clR, run]
  | cons L cls ih =>
    intro acc p w hw ha hl
    have hcls : ∀ L ∈ cls, ∀ b ∈ L, b < p := fun L hL => hl L (by simp [hL])
    cases L with
    | nil =>
      simp only [clG, clR, run_cons]
      set w1 := stp w ⟨GateOp.or, []⟩
      set w2 := stp w1 ⟨GateOp.and, [acc, p]⟩
      have h1 : w1.length = p + 1 := by simp [w1, stp, hw]
      have h2 : w2.length = p + 2 := by simp [w2, stp, h1]
      rw [ih (p + 1) (p + 2) w2 h2 (by omega)
        (fun L hL b hb => by have := hcls L hL b hb; omega)]
      have e1 : w1.getD p false = false := by
        simp only [w1]; rw [← hw, stp_getD_new]; simp [GateOp.eval]
      have e2 : w2.getD (p + 1) false = false := by
        simp only [w2]; rw [← h1, stp_getD_new]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, e1]
        simp
      have e3 : ∀ i, i < p → w2.getD i false = w.getD i false := by
        intro i hi
        simp only [w2]; rw [stp_getD_old _ _ _ (by omega)]
        simp only [w1]; rw [stp_getD_old _ _ _ (by omega)]
      rw [e2]; simp
    | cons b l =>
      simp only [clG, clR, run_append, run_cons]
      set w1 := run (chainG b l p) w
      set w2 := stp w1 ⟨GateOp.and, [acc, chainR b l p]⟩
      have hb : b < p := hl (b :: l) (by simp) b (by simp)
      have hlp : ∀ b' ∈ l, b' < p := fun b' hb' => hl (b :: l) (by simp) b' (by simp [hb'])
      have h1 : w1.length = p + l.length := by simp [w1, run_length, hw, chainG_length]
      have h2 : w2.length = p + l.length + 1 := by simp [w2, stp, h1]
      rw [ih (p + l.length) (p + l.length + 1) w2 h2 (by omega)
        (fun L hL b hb => by have := hcls L hL b hb; omega)]
      have hr := chain_spec l b p w hw hb hlp
      have e2 : w2.getD (p + l.length) false =
          (w.getD acc false && (w.getD b false || l.any (fun b => w.getD b false))) := by
        simp only [w2]; rw [← h1, stp_getD_new]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
          Bool.and_true]
        rw [hr]; simp only [w1]; rw [run_getD _ _ _ (by omega)]
      have e3 : ∀ i, i < p → w2.getD i false = w.getD i false := by
        intro i hi
        simp only [w2]; rw [stp_getD_old _ _ _ (by omega)]
        simp only [w1]; rw [run_getD _ _ _ (by omega)]
      rw [e2]
      have e4 : cls.all (fun L => L.any (fun b => w2.getD b false)) =
          cls.all (fun L => L.any (fun b => w.getD b false)) := by
        apply all_congr'; intro L hL
        apply any_congr'; intro b' hb'
        exact e3 b' (hcls L hL b' hb')
      rw [e4]; simp [Bool.and_assoc]

def build (n : ℕ) (cls : List (List ℕ)) : Circuit :=
  ⟨⟨GateOp.and, []⟩ :: clG n (n + 1) cls, clR n (n + 1) cls⟩

theorem build_size (n : ℕ) (cls : List (List ℕ)) :
    (build n cls).size = 1 + (cls.map cost).sum := by
  simp [build, Circuit.size, clG_length]; omega

theorem build_mono (n : ℕ) (cls : List (List ℕ)) :
    PEqualNP.MetaComplexity.Monotone2 (build n cls) := by
  intro g hg
  simp only [build, List.mem_cons] at hg
  rcases hg with rfl | hg
  · simp
  · exact clG_mono cls _ _ g hg

theorem build_eval (n : ℕ) (cls : List (List ℕ)) (x : List Bool) (hx : x.length = n)
    (hl : ∀ L ∈ cls, ∀ b ∈ L, b < n) :
    (build n cls).eval x = true ↔ ∀ L ∈ cls, ∃ b ∈ L, x.getD b false = true := by
  have hw : (Circuit.wires (build n cls) x) =
      run (clG n (n + 1) cls) (stp x ⟨GateOp.and, []⟩) := rfl
  unfold Circuit.eval
  rw [hw]
  have hlen : (stp x ⟨GateOp.and, []⟩).length = n + 1 := by simp [stp, hx]
  have hc : (build n cls).output = clR n (n + 1) cls := rfl
  rw [hc, clG_spec cls n (n + 1) _ hlen (by omega)
    (fun L hL b hb => by have := hl L hL b hb; omega)]
  have e1 : (stp x ⟨GateOp.and, []⟩).getD n false = true := by
    rw [← hx, stp_getD_new]; simp [GateOp.eval]
  rw [e1]
  have e3 : ∀ i, i < n → (stp x ⟨GateOp.and, []⟩).getD i false = x.getD i false := by
    intro i hi; exact stp_getD_old _ _ _ (by omega)
  simp only [Bool.true_and, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h L hL
    obtain ⟨b, hb, hv⟩ := h L hL
    exact ⟨b, hb, by rw [← e3 b (hl L hL b hb)]; exact hv⟩
  · intro h L hL
    obtain ⟨b, hb, hv⟩ := h L hL
    exact ⟨b, hb, by rw [e3 b (hl L hL b hb)]; exact hv⟩

theorem tri_succ (j : ℕ) : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  have := Nat.choose_succ_succ j 1
  simp at this
  omega

theorem tri_mono {j j' : ℕ} (h : j ≤ j') : j * (j - 1) / 2 ≤ j' * (j' - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  exact Nat.choose_le_choose 2 h

theorem idx_lt {i j n : ℕ} (h1 : i < j) (h2 : j < n) :
    j * (j - 1) / 2 + i < n * (n - 1) / 2 := by
  have := tri_succ j
  have := tri_mono (show j + 1 ≤ n by omega)
  omega

def pairs (N : ℕ) : List (ℕ × ℕ) := (List.range N).flatMap (fun j => (List.range j).map (fun i => (i, j)))

theorem mem_pairs (N i j : ℕ) : (i, j) ∈ pairs N ↔ i < j ∧ j < N := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨hb, ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, h2, i, h1, rfl, rfl⟩

theorem pairs_length (N : ℕ) : (pairs N).length = N * (N - 1) / 2 := by
  induction N with
  | zero => simp [pairs]
  | succ N ih =>
    have : pairs (N + 1) = pairs N ++ (List.range N).map (fun i => (i, N)) := by
      simp [pairs, List.range_succ, List.flatMap_append]
    rw [this, List.length_append, ih, tri_succ]; simp

def idx (p : ℕ × ℕ) : ℕ := p.2 * (p.2 - 1) / 2 + p.1

def dig (c i : ℕ) : ℕ := i / 3 ^ c % 3

def diffAll (k : ℕ) (p : ℕ × ℕ) : Bool := (List.range k).all (fun c => dig c p.1 != dig c p.2)

def Elist (k : ℕ) : List ℕ := ((pairs (3 ^ k)).filter (diffAll k)).map idx

def Alist (k c : ℕ) : List ℕ := ((pairs (3 ^ k)).filter (fun p => dig c p.1 == dig c p.2)).map idx

def cls (k : ℕ) : List (List ℕ) := (Elist k).map (fun e => [e]) ++ (List.range k).map (Alist k)

theorem cls_lits (k : ℕ) : ∀ L ∈ cls k, ∀ b ∈ L, b < 3 ^ k * (3 ^ k - 1) / 2 := by
  intro L hL b hb
  simp only [cls, List.mem_append, List.mem_map, List.mem_range] at hL
  have key : ∀ q : ℕ × ℕ, q ∈ pairs (3 ^ k) → idx q < 3 ^ k * (3 ^ k - 1) / 2 := by
    rintro ⟨i, j⟩ hq
    rw [mem_pairs] at hq
    exact idx_lt hq.1 hq.2
  rcases hL with ⟨e, he, rfl⟩ | ⟨c, _, rfl⟩
  · simp only [List.mem_singleton] at hb; subst hb
    simp only [Elist, List.mem_map, List.mem_filter] at he
    obtain ⟨q, ⟨hq, _⟩, rfl⟩ := he
    exact key q hq
  · simp only [Alist, List.mem_map, List.mem_filter] at hb
    obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hb
    exact key q hq

theorem cost_le (L : List ℕ) : cost L ≤ L.length + 2 := by
  cases L <;> simp [cost]

theorem cls_cost (k : ℕ) : ((cls k).map cost).sum ≤
    3 ^ k * (3 ^ k - 1) / 2 + k * (3 ^ k * (3 ^ k - 1) / 2 + 2) := by
  have hE : ((Elist k).map (fun e => [e])).map cost = (Elist k).map (fun _ => 1) := by
    simp [List.map_map, Function.comp_def, cost]
  have hEl : (Elist k).length ≤ 3 ^ k * (3 ^ k - 1) / 2 := by
    simp only [Elist, List.length_map]
    rw [← pairs_length]; exact List.length_filter_le _ _
  have hA : ∀ c, cost (Alist k c) ≤ 3 ^ k * (3 ^ k - 1) / 2 + 2 := by
    intro c
    have : (Alist k c).length ≤ 3 ^ k * (3 ^ k - 1) / 2 := by
      simp only [Alist, List.length_map]
      rw [← pairs_length]; exact List.length_filter_le _ _
    have := cost_le (Alist k c); omega
  simp only [cls, List.map_append, List.sum_append, hE, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_one]
  have h2 : (((List.range k).map (Alist k)).map cost).sum ≤
      (((List.range k).map (Alist k)).map cost).length • (3 ^ k * (3 ^ k - 1) / 2 + 2) := by
    apply List.sum_le_length_nsmul
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨L, ⟨c, _, rfl⟩, rfl⟩ := hy
    exact hA c
  simp only [List.length_map, List.length_range, smul_eq_mul] at h2
  omega

theorem pow3_ge (k : ℕ) : 2 * k + 1 ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem size_bound (k : ℕ) (hk : 1 ≤ k) :
    1 + (3 ^ k * (3 ^ k - 1) / 2 + k * (3 ^ k * (3 ^ k - 1) / 2 + 2)) ≤
      (1 + k) * (3 ^ k) ^ 2 / 2 := by
  have hN := pow3_ge k
  set N := 3 ^ k with hNdef
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hev : N * (N - 1) % 2 = 0 := by
    rw [hm]; simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩ <;> subst hr <;> ring_nf <;> omega
  have h2M : 2 * (N * (N - 1) / 2) = N * (N - 1) := by omega
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  have hNN : N ^ 2 = N * (N - 1) + N := by rw [hm]; simp; ring
  have key : 2 + 4 * k ≤ (1 + k) * N := by nlinarith
  have : (1 + (N * (N - 1) / 2 + k * (N * (N - 1) / 2 + 2))) * 2 =
      2 + 4 * k + (1 + k) * (2 * (N * (N - 1) / 2)) := by ring
  rw [this, h2M, hNN]
  nlinarith

theorem eval_iff (k : ℕ) (X : List Bool) (hX : X.length = 3 ^ k * (3 ^ k - 1) / 2) :
    (build (3 ^ k * (3 ^ k - 1) / 2) (cls k)).eval X = true ↔
      ((∀ i j, i < j → j < 3 ^ k → (∀ c, c < k → dig c i ≠ dig c j) →
          X.getD (j * (j - 1) / 2 + i) false = true) ∧
        (∀ c, c < k → ∃ i j, i < j ∧ j < 3 ^ k ∧ dig c i = dig c j ∧
          X.getD (j * (j - 1) / 2 + i) false = true)) := by
  rw [build_eval _ _ X hX (cls_lits k)]
  constructor
  · intro h
    constructor
    · intro i j hij hj hd
      have hm : [idx (i, j)] ∈ cls k := by
        simp only [cls, List.mem_append, List.mem_map]
        left
        refine ⟨idx (i, j), ?_, rfl⟩
        simp only [Elist, List.mem_map, List.mem_filter]
        refine ⟨(i, j), ⟨(mem_pairs _ _ _).mpr ⟨hij, hj⟩, ?_⟩, rfl⟩
        simp only [diffAll, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
        exact hd
      obtain ⟨b, hb, hv⟩ := h _ hm
      simp only [List.mem_singleton] at hb
      subst hb; exact hv
    · intro c hc
      have hm : Alist k c ∈ cls k := by
        simp only [cls, List.mem_append, List.mem_map, List.mem_range]
        right; exact ⟨c, hc, rfl⟩
      obtain ⟨b, hb, hv⟩ := h _ hm
      simp only [Alist, List.mem_map, List.mem_filter] at hb
      obtain ⟨⟨i, j⟩, ⟨hq, hd⟩, rfl⟩ := hb
      rw [mem_pairs] at hq
      simp only [beq_iff_eq] at hd
      exact ⟨i, j, hq.1, hq.2, hd, hv⟩
  · rintro ⟨hP, hQ⟩ L hL
    simp only [cls, List.mem_append, List.mem_map, List.mem_range] at hL
    rcases hL with ⟨e, he, rfl⟩ | ⟨c, hc, rfl⟩
    · refine ⟨e, by simp, ?_⟩
      simp only [Elist, List.mem_map, List.mem_filter] at he
      obtain ⟨⟨i, j⟩, ⟨hq, hd⟩, rfl⟩ := he
      rw [mem_pairs] at hq
      simp only [diffAll, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hd
      exact hP i j hq.1 hq.2 hd
    · obtain ⟨i, j, hij, hj, hd, hv⟩ := hQ c hc
      refine ⟨idx (i, j), ?_, hv⟩
      simp only [Alist, List.mem_map, List.mem_filter]
      exact ⟨(i, j), ⟨(mem_pairs _ _ _).mpr ⟨hij, hj⟩, by simp [hd]⟩, rfl⟩

theorem dig_symm (k : ℕ) (i : Fin (3 ^ k)) (c : Fin k) :
    (((finFunctionFinEquiv : (Fin k → Fin 3) ≃ Fin (3 ^ k)).symm i c : Fin 3) : ℕ) =
      dig c i := by
  simp [dig, finFunctionFinEquiv_symm_apply_val]

end PEqualNP.Outside.L_clb_798

open PEqualNP.Outside.L_clb_798 in
theorem PEqualNP.Outside.L_clb_798 : (
  ∀ k : ℕ, 1 ≤ k →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (1 + k) * (3 ^ k) ^ 2 / 2 ∧
      ∀ x : Fin (3 ^ k * (3 ^ k - 1) / 2) → Bool,
        ((∃ col : Fin (3 ^ k) → Fin 3, ∀ i j : Fin (3 ^ k), (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
          C.eval (List.ofFn x) = false) ∧
        ((∀ i j : Fin (3 ^ k), (i : ℕ) < (j : ℕ) →
            (∀ c : ℕ, c < k → (i : ℕ) / 3 ^ c % 3 ≠ (j : ℕ) / 3 ^ c % 3) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
          (¬ ∃ col : Fin (3 ^ k) → Fin 3, ∀ i j : Fin (3 ^ k), (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
          C.eval (List.ofFn x) = true)
  ) := by
  intro k hk
  refine ⟨build (3 ^ k * (3 ^ k - 1) / 2) (cls k), build_mono _ _, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [build_size]
    have := cls_cost k
    have := size_bound k hk
    omega
  · rintro ⟨col', hcol'⟩
    have hX : (List.ofFn x).length = 3 ^ k * (3 ^ k - 1) / 2 := List.length_ofFn
    by_contra hne
    have ht : (build (3 ^ k * (3 ^ k - 1) / 2) (cls k)).eval (List.ofFn x) = true := by
      simpa using hne
    obtain ⟨hP, hQ⟩ := (eval_iff k _ hX).mp ht
    let e : (Fin k → Fin 3) ≃ Fin (3 ^ k) := finFunctionFinEquiv
    have hdig : ∀ (u : Fin k → Fin 3) (c : Fin k), dig c (e u) = (u c : ℕ) := by
      intro u c
      rw [← dig_symm k (e u) c]
      simp [e]
    let colV : (Fin k → Fin 3) → Fin 3 := fun u => col' (e u)
    have hprop : ∀ u v : Fin k → Fin 3, (∀ c, u c ≠ v c) → colV u ≠ colV v := by
      intro u v huv
      have hne' : ∀ c, c < k → dig c (e u) ≠ dig c (e v) := by
        intro c hc
        rw [hdig u ⟨c, hc⟩, hdig v ⟨c, hc⟩]
        exact fun h => huv ⟨c, hc⟩ (Fin.ext h)
      have hij : ((e u : ℕ)) ≠ (e v : ℕ) := by
        intro h
        exact hne' 0 hk (by rw [h])
      rcases lt_or_gt_of_ne hij with h | h
      · exact hcol' (e u) (e v) h (hP _ _ h (e v).isLt hne')
      · exact (hcol' (e v) (e u) h (hP _ _ h (e u).isLt
          (fun c hc => Ne.symm (hne' c hc)))).symm
    obtain ⟨c0, hc0⟩ := rigid k colV hprop
    obtain ⟨i, j, hij, hj, hd, hv⟩ := hQ c0 c0.isLt
    have hi : i < 3 ^ k := by omega
    apply hcol' ⟨i, hi⟩ ⟨j, hj⟩ hij hv
    have h1 := hc0 (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) (by
      apply Fin.ext
      rw [dig_symm, dig_symm]
      exact hd)
    simpa [colV] using h1
  · intro hP hnc
    have hX : (List.ofFn x).length = 3 ^ k * (3 ^ k - 1) / 2 := List.length_ofFn
    rw [eval_iff k _ hX]
    constructor
    · intro i j hij hj hd
      have hi : i < 3 ^ k := by omega
      exact hP ⟨i, hi⟩ ⟨j, hj⟩ hij hd
    · intro c hc
      by_contra hq
      apply hnc
      refine ⟨fun i => ⟨dig c i, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      intro i j hij hv heq
      apply hq
      exact ⟨i, j, hij, j.isLt, congrArg Fin.val heq, hv⟩
