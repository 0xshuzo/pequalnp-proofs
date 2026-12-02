import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_pcx_619

namespace PEqualNP.Outside.L_pcx_620.Grid
open PEqualNP.Outside.L_pcx_619.Clamp

abbrev V (W B : Nat) := Fin (W+1) × Fin (B+1)
def graph (W B : Nat) : SimpleGraph (V W B) where
  Adj u v := Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  symm := ⟨by intro u v h; simpa only [Nat.dist_comm v.1.val u.1.val,Nat.dist_comm v.2.val u.2.val] using h⟩
  loopless := ⟨by intro u; simp [Nat.dist]⟩
def point (W B x y : Nat) : V W B :=
  (⟨min x W,by omega⟩,⟨min y B,by omega⟩)
variable {W B : Nat}
theorem atPoint (v : V W B) : point W B v.1.val v.2.val=v := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [point] <;> omega
theorem rightEdge {x y : Nat} (h : x<W) :
    (graph W B).Adj (point W B x y) (point W B (x+1) y) := by
  change Nat.dist (min x W) (min (x+1) W)+Nat.dist (min y B) (min y B)=1
  unfold Nat.dist
  omega
theorem upEdge {x y : Nat} (h : y<B) :
    (graph W B).Adj (point W B x y) (point W B x (y+1)) := by
  change Nat.dist (min x W) (min x W)+Nat.dist (min y B) (min (y+1) B)=1
  unfold Nat.dist
  omega

theorem horizontal (x y d : Nat) (h : x+d≤W) :
    ∃ w : (graph W B).Walk (point W B x y) (point W B (x+d) y), w.length=d := by
  induction d with
  | zero => exact ⟨.nil,rfl⟩
  | succ d ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    exact ⟨w.concat (rightEdge (by omega)),by rw [SimpleGraph.Walk.length_concat,hw]⟩
theorem vertical (x y d : Nat) (h : y+d≤B) :
    ∃ w : (graph W B).Walk (point W B x y) (point W B x (y+d)), w.length=d := by
  induction d with
  | zero => exact ⟨.nil,rfl⟩
  | succ d ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    exact ⟨w.concat (upEdge (by omega)),by rw [SimpleGraph.Walk.length_concat,hw]⟩

theorem connected (W B : Nat) : (graph W B).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨point W B 0 0,?_⟩
  intro v
  obtain ⟨a,_⟩ := horizontal (B:=B) 0 0 v.1.val (by have := v.1.isLt; omega : 0+v.1.val≤W)
  obtain ⟨b,_⟩ := vertical (W:=W) v.1.val 0 v.2.val (by have := v.2.isLt; omega : 0+v.2.val≤B)
  have ar := a.reachable
  have br := b.reachable
  simp only [Nat.zero_add] at ar
  simp only [Nat.zero_add,atPoint] at br
  exact ar.trans br

def level (v : V W B) : ℤ := (v.1.val : ℤ)+(v.2.val : ℤ)
theorem levelUnit (W B : Nat) : unit (graph W B) level := by
  intro u v h
  change Nat.dist u.1.val v.1.val+Nat.dist u.2.val v.2.val=1 at h
  unfold Nat.dist at h
  unfold level
  rw [abs_eq (by decide : 0≤(1:ℤ))]
  omega

theorem bottomDist (a b : Fin (W+1)) (h : a≤b) :
    ((graph W B).dist (a,0) (b,0):ℤ)=(b.val:ℤ)-a.val := by
  have ab : a.val≤b.val := h
  obtain ⟨walk,len⟩ := horizontal (B:=B) a.val 0 (b.val-a.val) (by have := b.isLt;omega : a.val+(b.val-a.val)≤W)
  have pa : point W B a.val 0=(a,0) := by apply Prod.ext <;> apply Fin.ext <;> simp [point] <;> omega
  have pb : point W B (a.val+(b.val-a.val)) 0=(b,0) := by apply Prod.ext <;> apply Fin.ext <;> simp [point] <;> omega
  have upper := SimpleGraph.dist_le walk
  rw [len,pa,pb] at upper
  have lower := (dist_info (connected W B) (levelUnit W B) (b,0) (a,0)).1
  rw [SimpleGraph.dist_comm] at lower
  simp only [level,Fin.val_zero,Nat.cast_zero,add_zero] at lower
  exact le_antisymm (by omega) ((le_abs_self _).trans lower)

def nextHeight (h : ℤ) (c : Fin 3) : ℤ := if (h+1)%3 = (c.val:ℤ) then h+1 else h-1
theorem nextStep (h : ℤ) (c : Fin 3) : nextHeight h c=h+1 ∨ nextHeight h c=h-1 := by
  unfold nextHeight
  split <;> simp_all
theorem nextResidue (h : ℤ) (a b : Fin 3) (ha : h%3=(a.val:ℤ)) (hn : a≠b) :
    nextHeight h b%3=(b.val:ℤ) := by
  have diff : a.val≠b.val := fun e => hn (Fin.ext e)
  have := a.isLt
  have := b.isLt
  unfold nextHeight
  split <;> omega

def bottom (F : Nat → Nat → Fin 3) : Nat → ℤ
  | 0 => (F 0 0).val
  | i+1 => nextHeight (bottom F i) (F (i+1) 0)
def liftLine (F : Nat → Nat → Fin 3) (i : Nat) : Nat → ℤ
  | 0 => bottom F i
  | j+1 => nextHeight (liftLine F i j) (F i (j+1))

theorem lifted (f : V W B → Fin 3) (proper : ∀ u v, (graph W B).Adj u v → f u≠f v) :
    ∃ H : V W B → ℤ, (∀ v, H v%3=(f v).val) ∧ unit (graph W B) H := by
  let F (i j : Nat) := f (point W B i j)
  let L := liftLine F
  have res0 (i : Nat) (hi : i≤W) : (bottom F i)%3=((F i 0).val:ℤ) := by
    induction i with
    | zero =>
      change ((F 0 0).val : ℤ) % 3 = _
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (F 0 0).isLt)
    | succ i ih => exact nextResidue _ _ _ (ih (by omega)) (proper _ _ (rightEdge (by omega)))
  have res (i j : Nat) (hi : i≤W) (hj : j≤B) : L i j%3=((F i j).val:ℤ) := by
    induction j with
    | zero => exact res0 i hi
    | succ j ih => exact nextResidue _ _ _ (ih (by omega)) (proper _ _ (upEdge (by omega)))
  have vstep (i j : Nat) : L i (j+1)=L i j+1 ∨ L i (j+1)=L i j-1 := nextStep _ _
  have hstep (i j : Nat) (hi : i<W) (hj : j≤B) :
      L (i+1) j=L i j+1 ∨ L (i+1) j=L i j-1 := by
    induction j with
    | zero => exact nextStep _ _
    | succ j ih =>
      have old := ih (by omega)
      have a := vstep i j
      have b := vstep (i+1) j
      have e := res i (j+1) (by omega) hj
      have d := res (i+1) (j+1) (by omega) hj
      have ne : (F i (j+1)).val≠(F (i+1) (j+1)).val :=
        fun e => proper _ _ (rightEdge hi) (Fin.ext e)
      omega
  refine ⟨fun v => L v.1.val v.2.val,?_,?_⟩
  · intro v
    simpa only [F,atPoint] using res v.1.val v.2.val (by have := v.1.isLt;omega) (by have := v.2.isLt;omega)
  · intro u v e
    change Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val=1 at e
    simp only [Nat.dist] at e
    change |L u.1.val u.2.val - L v.1.val v.2.val|=1
    rw [abs_eq (by decide : 0≤(1:ℤ))]
    by_cases h : u.1.val=v.1.val
    · have h' : u.2.val+1=v.2.val ∨ v.2.val+1=u.2.val := by omega
      rcases h' with hh|hh
      · have d := vstep u.1.val u.2.val
        rw [hh,h] at d
        rw [h]
        omega
      · have d := vstep v.1.val v.2.val
        rw [hh] at d
        rw [h]
        omega
    · have k : u.2.val=v.2.val := by omega
      have h' : u.1.val+1=v.1.val ∨ v.1.val+1=u.1.val := by omega
      rcases h' with hh|hh
      · have d := hstep u.1.val v.2.val (by have := v.1.isLt;omega) (by have := v.2.isLt;omega)
        rw [hh] at d
        rw [k]
        omega
      · have d := hstep v.1.val v.2.val (by have := u.1.isLt;omega) (by have := v.2.isLt;omega)
        rw [hh] at d
        rw [k]
        omega
end PEqualNP.Outside.L_pcx_620.Grid
