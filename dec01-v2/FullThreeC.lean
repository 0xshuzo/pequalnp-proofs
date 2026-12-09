import Mathlib
namespace MatchingRectangleFloor.ExactThree
abbrev V := Fin 3
abbrev C := Finset V × Finset V
def images : Fin 6 → V → V := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
def boards : Fin 15 → C := ![({0},{0,1,2}), ({1},{0,1,2}), ({0,1},{0,1}), ({0,1},{0,2}), ({0,1},{1,2}), ({2},{0,1,2}), ({0,2},{0,1}), ({0,2},{0,2}), ({0,2},{1,2}), ({1,2},{0,1}), ({1,2},{0,2}), ({1,2},{1,2}), ({0,1,2},{0}), ({0,1,2},{1}), ({0,1,2},{2})]
def rMask : Fin 15 → ℕ := ![1, 2, 12, 48, 3, 4, 10, 16, 33, 1, 2, 4, 8, 16, 32]
def cMask : Fin 15 → ℕ := ![4169, 4229, 8533, 16793, 16, 5642, 19466, 5638, 10758, 17824, 9056, 18592, 4768, 10336, 5216]
def answer : Fin 15 → V := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
def tab : Fin 6 → Fin 15 → Fin 15 := ![![0, 8, 8, 0, 4, 9, 0, 9, 9, 8, 9, 8, 0, 8, 9], ![1, 6, 1, 6, 4, 10, 10, 1, 10, 10, 6, 6, 1, 10, 6], ![2, 5, 2, 5, 2, 11, 2, 11, 2, 5, 5, 11, 5, 2, 11], ![2, 6, 2, 6, 2, 12, 2, 12, 2, 12, 6, 6, 12, 2, 6], ![3, 7, 7, 3, 3, 13, 13, 3, 3, 7, 7, 13, 7, 13, 3], ![3, 8, 8, 3, 3, 14, 14, 3, 3, 8, 14, 8, 14, 8, 3]]

theorem rows_ok : ∀ i j k : V, i≠j → i≠k → j≠k →
    ∃ r : Fin 6, images r 0=i ∧ images r 1=j ∧ images r 2=k := by decide

theorem row_exists (π : Equiv.Perm V) : ∃ r : Fin 6, ∀ i, images r i=π i := by
  obtain ⟨r,h0,h1,h2⟩ := rows_ok (π 0) (π 1) (π 2)
    (fun e => (by decide : (0:V)≠1) (π.injective e))
    (fun e => (by decide : (0:V)≠2) (π.injective e))
    (fun e => (by decide : (1:V)≠2) (π.injective e))
  exact ⟨r,by intro j; fin_cases j <;> assumption⟩

theorem cols_ok : ∀ P Q : Finset V, P.card+Q.card=4 → ∃ c : Fin 15,boards c=(P,Q) := by decide

def covers (r : Fin 6) (c l : Fin 15) : Bool :=
  (rMask l).testBit r.val && (cMask l).testBit c.val

theorem observed : ∀ r c, covers r c (tab r c)=true := by decide
theorem unique_label : ∀ r c l, covers r c l=true → tab r c=l := by decide
theorem valid_table : ∀ r c,answer (tab r c) ∈ (boards c).1 ∧
    images r (answer (tab r c))∈(boards c).2 := by decide

theorem upper :
    ∃ (leaf : Equiv.Perm V → C → Fin 15) (ans : Fin 15 → V),
    (∀ π σ p q,p.1.card+p.2.card=4 → q.1.card+q.2.card=4 →
      leaf π p=leaf σ q → leaf π q=leaf π p) ∧
    (∀ π p,p.1.card+p.2.card=4 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let row := fun π : Equiv.Perm V => (row_exists π).choose
  let col := fun p : C => if hex : ∃ c,boards c=p then hex.choose else 0
  have inside (p : C) (ok : p.1.card+p.2.card=4) : boards (col p)=p := by
    have hex : ∃ c,boards c=p := cols_ok p.1 p.2 ok
    simpa [col,hex] using hex.choose_spec
  refine ⟨fun π p => tab (row π) (col p),answer,?_,?_⟩
  · intro π σ p q _ _ eq
    have one := Bool.and_eq_true_iff.mp (observed (row π) (col p))
    have two := Bool.and_eq_true_iff.mp (observed (row σ) (col q))
    change tab (row π) (col p)=tab (row σ) (col q) at eq
    rw [←eq] at two
    exact unique_label _ _ _ (Bool.and_eq_true_iff.mpr ⟨one.1,two.2⟩)
  · intro π p ok
    have good := valid_table (row π) (col p)
    rw [inside p ok] at good
    have val := (row_exists π).choose_spec (answer (tab (row π) (col p)))
    change images (row π) _=_ at val
    rw [val] at good
    exact good

end MatchingRectangleFloor.ExactThree

namespace MatchingRectangleFloor.IntegralRectangles
open Finset
variable {R C A L : Type} [Fintype R] [Fintype C] [Fintype L] [DecidableEq L]

/-- Column-by-column upper bound on the integer weight of a rectangle having
a given row set and public answer. Negative column contributions may be discarded. -/
noncomputable def cap (w : R → C → ℤ) (allow : R → C → A → Bool)
    (U : Finset R) (j : A) (c : C) : ℤ := by
  classical
  exact if ∀ r ∈ U, allow r c j=true then max (∑ r ∈ U,w r c) 0 else 0

theorem transfer (w : R → C → ℤ) (allow : R → C → A → Bool)
    (ell : R → C → L) (ans : L → A)
    (rect : ∀ r s c d,ell r c=ell s d → ell r d=ell r c)
    (ok : ∀ r c,allow r c (ans (ell r c))=true)
    (den : ℤ) (localCap : ∀ U j, (∑ c,cap w allow U j c) ≤ den) :
    (∑ c,∑ r,w r c) ≤ (Fintype.card L : ℤ)*den := by
  classical
  let mass := fun l c => ∑ r : R, if ell r c=l then w r c else 0
  have one (l : L) : (∑ c : C,mass l c) ≤ den := by
    let U : Finset R := univ.filter (fun r => ∃ c,ell r c=l)
    apply le_trans _ (localCap U (ans l))
    apply sum_le_sum
    intro c _
    by_cases active : ∃ s,ell s c=l
    · obtain ⟨s,sc⟩ := active
      have atCol (r : R) (inside : r∈U) : ell r c=l := by
        obtain ⟨d,rd⟩ := (mem_filter.mp inside).2
        exact (rect r s d c (rd.trans sc.symm)).trans rd
      have safe : ∀ r∈U,allow r c (ans l)=true := by
        intro r hr
        simpa [atCol r hr] using ok r c
      have same : mass l c=∑ r ∈ U,w r c := by
        dsimp only [mass,U]
        rw [sum_filter]
        apply sum_congr rfl
        intro r _
        by_cases hit : ell r c=l
        · have some : ∃ z,ell r z=l := ⟨c,hit⟩
          simp [hit,some]
        · have nil : ¬∃ z,ell r z=l := fun h => hit (atCol r (mem_filter.mpr ⟨mem_univ _,h⟩))
          simp [hit,nil]
      rw [same]
      simpa only [cap,if_pos safe] using (le_max_left (∑ r ∈ U,w r c) 0)
    · have nil (r : R) : ell r c≠l := fun hit => active ⟨r,hit⟩
      have zero : mass l c=0 := by simp [mass,nil]
      rw [zero]
      unfold cap
      split <;> simp
  have all := sum_le_sum (s := (univ : Finset L)) (g := fun _ => den) (fun l _ => one l)
  have rearrange : (∑ l : L,∑ c : C,mass l c) = ∑ c,∑ r,w r c := by
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    unfold mass
    rw [sum_comm]
    simp
  rw [rearrange] at all
  simpa [nsmul_eq_mul] using all

end MatchingRectangleFloor.IntegralRectangles

namespace MatchingRectangleFloor.ExactThree
open Finset
def pq : Fin 9 → V × V := ![(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2)]
def probe : Fin 5 → Fin 6 × Fin 9 := ![(0,0), (1,0), (2,1), (3,1), (4,2)]
def den : Fin 12 → ℤ := ![6, 10, 20, 21, 21, 8, 20, 42, 42, 4, 27, 6]
def price : Fin 12 → Fin 9 → Fin 6 → ℤ
  | 0 => ![![0, 0, 2, 0, 4, 5], ![4, 5, 1, -1, 0, 2], ![1, 2, 5, 4, -2, -1], ![2, 4, 0, 1, 0, 5], ![0, 5, 4, 2, 1, -1], ![0, 0, 6, -3, 2, 4], ![5, 1, 0, 0, 5, -5], ![5, -5, 0, 6, 0, 1], ![0, 1, -3, 5, 5, 1]]
  | 1 => ![![0, 0, 7, 8, 3, 2], ![3, 2, 0, -1, 8, 7], ![8, 7, 2, 3, -2, -3], ![7, 3, -1, 8, -1, 2], ![-2, 2, 3, 7, 8, -7], ![8, -4, 2, -1, 7, 3], ![2, 8, 8, -8, 2, -2], ![2, -1, 8, 2, 0, 8], ![-5, 8, 0, 2, 2, 8]]
  | 2 => ![![0, 7, 10, 17, 3, 3], ![3, 4, 0, 0, 13, 17], ![15, 10, 5, 10, -7, -3], ![17, 3, -7, 8, -3, 7], ![0, 4, 10, 10, 16, 0], ![18, -10, 2, 0, 17, 3], ![4, 16, 16, -1, 4, -4], ![2, -2, 15, 3, -13, 13], ![-8, 16, -2, 4, 7, 13]]
  | 3 => ![![0, 0, 15, 9, 6, 12], ![2, 11, 2, 2, 8, 15], ![10, 19, 10, 2, 1, -2], ![19, 2, -2, 9, 0, 10], ![-2, 4, 6, 15, 17, -11], ![11, -2, 10, -6, 15, 6], ![11, 10, 11, -1, 4, -10], ![10, 0, 8, 12, -8, 11], ![-9, 9, -12, 12, 12, 9]]
  | 4 => ![![4, 1, 12, 2, 8, 15], ![8, 15, 0, 0, 6, 12], ![2, 11, 19, 9, 1, -2], ![13, 8, 0, 10, -8, 11], ![-1, 11, 9, 12, 4, -10], ![12, -12, 9, -9, 12, 9], ![13, 6, 4, -2, 17, -11], ![9, -2, 2, 19, 0, 10], ![-6, 10, -2, 11, 15, 6]]
  | 5 => ![![0, 0, 5, 8, 3, 0], ![4, 0, 0, 0, 8, 4], ![8, 3, 0, 5, 0, -4], ![4, 4, -1, 1, -4, 4], ![-2, 2, 3, 3, 4, -4], ![4, -2, 4, -2, 4, 4], ![0, 8, 4, 0, 4, 0], ![4, 0, 8, 0, 0, 4], ![-4, 6, 0, 2, 0, 8]]
  | 6 => ![![0, 0, 3, 13, 17, 7], ![19, 7, 0, -1, 13, 1], ![13, 1, 7, 17, -3, -6], ![1, 19, 0, 12, -1, 7], ![-1, 4, 17, 3, 16, -3], ![13, -1, 7, -8, 3, 17], ![7, 13, 13, -12, 2, -1], ![7, -7, 13, 7, -13, 13], ![-7, 12, -4, 8, 7, 13]]
  | 7 => ![![7, 0, 31, 16, 4, 26], ![4, 16, 0, 0, 26, 38], ![8, 31, 21, 11, 0, 0], ![31, 11, -31, 31, -3, 11], ![-11, 22, 11, 31, 20, -7], ![23, -4, 11, 0, 38, 4], ![34, 8, 31, 0, 11, -8], ![19, -19, 21, 21, -5, 23], ![-8, 20, -11, 11, 16, 16]]
  | 8 => ![![0, 0, 16, 4, 26, 38], ![0, 31, 16, 7, 4, 26], ![11, 21, 31, 8, 0, 0], ![21, 21, -19, 19, -5, 23], ![0, 31, 8, 34, 11, -8], ![11, -11, 20, -8, 16, 16], ![31, 11, 22, -11, 20, -7], ![31, -31, 11, 31, -3, 11], ![0, 11, -4, 23, 38, 4]]
  | 9 => ![![0, 0, 3, 1, 1, 3], ![1, 3, 0, 0, 1, 3], ![1, 3, 3, 1, -2, 0], ![3, 1, -3, 3, 0, 1], ![-1, 1, 1, 3, 3, -3], ![3, -1, 1, -1, 3, 1], ![3, 1, 3, 0, 1, -1], ![1, -1, 1, 3, 0, 3], ![-1, 3, -1, 1, 3, 1]]
  | 10 => ![![0, 2, 2, 8, 22, 19], ![24, 19, 0, -1, 8, 3], ![8, 6, 19, 21, -6, -8], ![3, 19, -2, 8, -19, 19], ![-1, 19, 25, 2, 8, 0], ![2, -2, 25, -12, 5, 22], ![19, 8, 2, 0, 19, 0], ![19, -18, 8, 19, -8, 8], ![0, 8, -13, 19, 19, 8]]
  | 11 => ![![0, 0, 1, 4, 5, 2], ![5, 2, 0, -1, 4, 1], ![4, 1, 2, 5, -1, -2], ![1, 5, -1, 1, -5, 5], ![-5, 5, 5, 1, 1, 0], ![1, 0, 5, -3, 1, 5], ![2, 4, 1, 0, 5, -1], ![5, -1, 4, 2, 0, 1], ![-1, 1, -2, 5, 2, 4]]
def guardAt : Fin 12 → Fin 5 → Option V
  | 0 => ![some 1, some 1, some 1, none, none]
  | 1 => ![some 1, some 1, some 2, none, none]
  | 2 => ![some 1, some 2, some 1, some 1, none]
  | 3 => ![some 1, some 2, some 1, some 2, some 1]
  | 4 => ![some 1, some 2, some 1, some 2, some 2]
  | 5 => ![some 1, some 2, some 2, none, none]
  | 6 => ![some 2, some 1, some 1, none, none]
  | 7 => ![some 2, some 1, some 2, some 1, some 1]
  | 8 => ![some 2, some 1, some 2, some 1, some 2]
  | 9 => ![some 2, some 1, some 2, some 2, none]
  | 10 => ![some 2, some 2, some 1, none, none]
  | 11 => ![some 2, some 2, some 2, none, none]
def validMasks : Fin 12 → Fin 9 → Fin 6 → ℕ
  | 0 => ![![2, 2, 4, 2, 4, 2], ![4, 2, 2, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 1 => ![![2, 2, 4, 2, 4, 2], ![4, 2, 4, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 2 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 2, 2, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 3 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 2, 4, 2, 4], ![2, 4, 2, 4, 2, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 4 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 2, 4, 2, 4], ![2, 4, 2, 4, 4, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 5 => ![![2, 4, 4, 2, 4, 2], ![4, 2, 4, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 6 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 2, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 7 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 4, 2, 2, 4], ![2, 4, 2, 4, 2, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 8 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 4, 2, 2, 4], ![2, 4, 2, 4, 4, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 9 => ![![4, 2, 4, 2, 4, 2], ![4, 2, 4, 4, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 10 => ![![4, 4, 4, 2, 4, 2], ![4, 2, 2, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]
  | 11 => ![![4, 4, 4, 2, 4, 2], ![4, 2, 4, 6, 2, 4], ![2, 4, 2, 4, 6, 6], ![4, 4, 5, 1, 5, 1], ![5, 1, 4, 4, 1, 5], ![1, 5, 1, 5, 4, 4], ![2, 2, 1, 3, 1, 3], ![1, 3, 2, 2, 3, 1], ![3, 1, 3, 1, 2, 2]]

def allow (t : Fin 12) (r : Fin 6) (c : Fin 9) (j : V) : Bool := (validMasks t c r).testBit j.val
def legalBit (r : Fin 6) (c : Fin 9) (j : V) : Bool := decide (j≠(pq c).1 ∧ images r j≠(pq c).2)
def fitsChoice (t : Fin 12) (k : Fin 5) (j : V) : Bool := (guardAt t k).elim true (fun i => decide (i=j))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem choose_table : ∀ s : Fin 5 → V, (∀ k,legalBit (probe k).1 (probe k).2 (s k)=true) →
    ∃ t, ∀ k,fitsChoice t k (s k)=true := by
  intro s good
  have table : ∀ a b c d e : V, legalBit (probe 0).1 (probe 0).2 a=true → legalBit (probe 1).1 (probe 1).2 b=true → legalBit (probe 2).1 (probe 2).2 c=true → legalBit (probe 3).1 (probe 3).2 d=true → legalBit (probe 4).1 (probe 4).2 e=true → ∃ t, fitsChoice t 0 a=true ∧ fitsChoice t 1 b=true ∧ fitsChoice t 2 c=true ∧ fitsChoice t 3 d=true ∧ fitsChoice t 4 e=true := by decide
  obtain ⟨t,h0,h1,h2,h3,h4⟩ := table (s 0) (s 1) (s 2) (s 3) (s 4) (good 0) (good 1) (good 2) (good 3) (good 4)
  exact ⟨t,by intro k;fin_cases k <;> assumption⟩
theorem allow_of : ∀ t r c j, legalBit r c j=true →
    (∀ k,probe k=(r,c) → fitsChoice t k j=true) → allow t r c j=true := by decide
theorem value : ∀ t,14*den t < ∑ c,∑ r,price t c r := by decide
theorem denom_pos : ∀ t,0 < den t := by decide

def score (t : Fin 12) (U : Finset (Fin 6)) (j : V) (c : Fin 9) : ℤ :=
  if ∀ r ∈ U, allow t r c j=true then max (∑ r ∈ U,price t c r) 0 else 0
private theorem budget0 : ∀ U j, (∑ c,score 0 U j c) ≤ den 0 := by decide
private theorem budget1 : ∀ U j, (∑ c,score 1 U j c) ≤ den 1 := by decide
private theorem budget2 : ∀ U j, (∑ c,score 2 U j c) ≤ den 2 := by decide
private theorem budget3 : ∀ U j, (∑ c,score 3 U j c) ≤ den 3 := by decide
private theorem budget4 : ∀ U j, (∑ c,score 4 U j c) ≤ den 4 := by decide
private theorem budget5 : ∀ U j, (∑ c,score 5 U j c) ≤ den 5 := by decide
private theorem budget6 : ∀ U j, (∑ c,score 6 U j c) ≤ den 6 := by decide
private theorem budget7 : ∀ U j, (∑ c,score 7 U j c) ≤ den 7 := by decide
private theorem budget8 : ∀ U j, (∑ c,score 8 U j c) ≤ den 8 := by decide
private theorem budget9 : ∀ U j, (∑ c,score 9 U j c) ≤ den 9 := by decide
private theorem budget10 : ∀ U j, (∑ c,score 10 U j c) ≤ den 10 := by decide
private theorem budget11 : ∀ U j, (∑ c,score 11 U j c) ≤ den 11 := by decide

theorem budget (t : Fin 12) (U : Finset (Fin 6)) (j : V) :
    (∑ c,score t U j c) ≤ den t := by
  fin_cases t
  · exact budget0 U j
  · exact budget1 U j
  · exact budget2 U j
  · exact budget3 U j
  · exact budget4 U j
  · exact budget5 U j
  · exact budget6 U j
  · exact budget7 U j
  · exact budget8 U j
  · exact budget9 U j
  · exact budget10 U j
  · exact budget11 U j

end MatchingRectangleFloor.ExactThree

namespace MatchingRectangleFloor.ExactThree
open Finset
variable {L : Type} [Fintype L] [DecidableEq L]

theorem finite_floor (ell : Fin 6 → Fin 9 → L) (ans : L → V)
    (rect : ∀ r s c d, ell r c=ell s d → ell r d=ell r c)
    (nice : ∀ r c,legalBit r c (ans (ell r c))=true) : 15 ≤ Fintype.card L := by
  let sig := fun k : Fin 5 => ans (ell (probe k).1 (probe k).2)
  obtain ⟨t,agrees⟩ := choose_table sig (fun k => nice _ _)
  have ok (r c) : allow t r c (ans (ell r c))=true := by
    apply allow_of _ _ _ _ (nice _ _)
    intro k hit
    simpa [sig,hit] using agrees k
  have limits (U : Finset (Fin 6)) (j : V) :
      (∑ c,IntegralRectangles.cap (fun r c => price t c r) (allow t) U j c) ≤ den t := by
    have eq (c) : IntegralRectangles.cap (fun r c => price t c r) (allow t) U j c=score t U j c := by
      unfold IntegralRectangles.cap score
      split_ifs <;> rfl
    simpa only [eq] using (show (∑ c,score t U j c) ≤ den t from budget t U j)
  have bound := IntegralRectangles.transfer (fun r c => price t c r) (allow t) ell ans rect ok (den t) limits
  have lb := value t
  by_contra neg
  have small : (Fintype.card L : ℤ) ≤ 14 := by exact_mod_cast (show Fintype.card L ≤ 14 by omega)
  have lose := mul_le_mul_of_nonneg_right small (denom_pos t).le
  omega

private theorem bij : ∀ r : Fin 6, Function.Bijective (images r) := by
  intro r
  apply Finite.injective_iff_bijective.mp
  exact (by decide : ∀ r : Fin 6, ∀ i j : V, images r i=images r j → i=j) r

noncomputable def perm (r : Fin 6) : Equiv.Perm V := Equiv.ofBijective (images r) (bij r)
def mid (c : Fin 9) : Finset V × Finset V := (univ.erase (pq c).1,univ.erase (pq c).2)
theorem mid_size : ∀ c,(mid c).1.card+(mid c).2.card=4 := by decide

/-- All legal matching inputs on three vertices require fifteen distinct labels,
even when only columns with two vertices on each shore are tested. -/
theorem lower (leaf : Equiv.Perm V → Finset V × Finset V → L) (ans : L → V)
    (rect : ∀ π σ p q,p.1.card+p.2.card=4 → q.1.card+q.2.card=4 →
      leaf π p=leaf σ q → leaf π q=leaf π p)
    (valid : ∀ π p,p.1.card+p.2.card=4 → ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p))∈p.2) :
    15 ≤ Fintype.card L := by
  apply finite_floor (fun r c => leaf (perm r) (mid c)) ans
  · intro r s c d eq
    exact rect _ _ _ _ (mid_size c) (mid_size d) eq
  · intro r c
    have ok := valid (perm r) (mid c) (mid_size c)
    exact decide_eq_true ⟨(mem_erase.mp ok.1).1,(mem_erase.mp ok.2).1⟩

end MatchingRectangleFloor.ExactThree
