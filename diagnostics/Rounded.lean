import PEqualNP.Defs
namespace PEqualNP.Outside.Rounded171443
open CircuitLowerBounds
noncomputable section
def rank (s x : ℝ) := ⌊x+s⌋₊
theorem threshold (s x : ℝ) (h : 0≤x+s) (k : Nat) : k≤rank s x ↔ (k:ℝ)≤x+s := by
  constructor
  · intro hk
    have q : (k:ℝ)≤(rank s x:ℝ) := by exact_mod_cast hk
    exact q.trans (Nat.floor_le h)
  · exact Nat.le_floor
theorem sandwich {p q : Nat} {x s : ℝ} (hs : 0≤s) (st : s<1) (l : (p:ℝ)≤x) (u : x≤q) :
    p≤rank s x ∧ rank s x≤q := by
  have hx : 0≤x+s := by have : (0:ℝ)≤p := by positivity; linarith
  refine ⟨(threshold _ _ hx _).mpr (by linarith),?_⟩
  have h : rank s x < q+1 := (Nat.floor_lt hx).mpr (by push_cast; linarith)
  omega
theorem increasing {s x y : ℝ} (hx : 0≤x+s) (e : x≤y) : rank s x≤rank s y :=
  (threshold _ _ (by linarith) _).mpr ((Nat.floor_le hx).trans (by linarith))
theorem apex {s x : ℝ} (hx : 0≤x+s) : rank s (x+1)=rank s x+1 := by
  have hy : 0≤(x+1)+s := by linarith
  have lower : ((rank s x):ℝ)≤x+s := Nat.floor_le hx
  have upper : x+s < ((rank s x):ℝ)+1 := by
    have h := (Nat.floor_lt hx).mp (Nat.lt_succ_self (rank s x))
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have lo : rank s x+1≤rank s (x+1) := (threshold _ _ hy _).mpr (by push_cast; linarith)
  have hi : rank s (x+1) < (rank s x+1)+1 := (Nat.floor_lt hy).mpr (by push_cast; linarith)
  omega
theorem union {s x y : ℝ} (hx : 0≤x+s) (hy : 0≤y+s) : rank s (max x y)=max (rank s x) (rank s y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (increasing hx h)]
  · rw [max_eq_left h,max_eq_left (increasing hy h)]

theorem exactCircuits (arity : Nat → Nat) (A : (n : Nat) → (Fin (arity n) → Bool) → ℝ)
    (s : ℝ) (δ : Nat → ℝ) (nonneg : ∀ n x, 0≤A n x+s) (pos : ∀ n, 0<δ n)
    (avoid : ∀ n x (t : Nat), δ n ≤ |s-(t-A n x)|)
    (weak : ∃ d : Nat, ∀ n (b : ℝ), ∃ C : Circuit, (∀ g∈C.gates,
       g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length≤2) ∧
       C.size≤(n+2)^d ∧ ∀ x : Fin (arity n) → Bool,
         (b+δ n≤A n x → C.eval (List.ofFn x)=true) ∧
         (A n x≤b-δ n → C.eval (List.ofFn x)=false)) :
    ∃ d : Nat, ∀ n t : Nat, MetaComplexity.HasCircuitSize (arity n)
      (fun x=>decide (t≤rank s (A n x))) ((n+2)^d) := by
  obtain ⟨d,model⟩ := weak
  refine ⟨d,?_⟩
  intro n t
  obtain ⟨C,hC,size,correct⟩ := model n ((t:ℝ)-s)
  refine ⟨C,hC,size,?_⟩
  intro x
  have gap := avoid n x t
  by_cases a : t≤rank s (A n x)
  · have cert := (threshold _ _ (nonneg n x) _).mp a
    rw [abs_of_nonneg (by linarith)] at gap
    simpa [a] using (correct x).1 (by linarith)
  · have cert : ¬(t:ℝ)≤A n x+s := fun h=>a ((threshold _ _ (nonneg n x) _).mpr h)
    rw [abs_of_nonpos (by linarith)] at gap
    simpa [a] using (correct x).2 (by linarith)
end
end PEqualNP.Outside.Rounded171443
