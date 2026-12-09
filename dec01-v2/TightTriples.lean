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


namespace MatchingRectangleFloor.PairProfiles

/-- Two profiles suffice for an injection if equalities on opposite sides cannot
emanate from the same vertex towards two different neighbors. Use the first
member of each left fiber on the left and send its remaining members right. -/
theorem count {V A B : Type} [LinearOrder V] [Fintype V] [Fintype A] [Fintype B]
    (left : V → A) (right : V → B)
    (fork : ∀ v w z, v≠w → v≠z → left v=left w → right v=right z → w=z) :
    Fintype.card V ≤ Fintype.card A + Fintype.card B := by
  classical
  let later := fun v : V => ∃ u, u<v ∧ left u=left v
  let key := fun v : V => if later v then Sum.inr (right v) else Sum.inl (left v)
  have uniq : Function.Injective key := by
    intro v w same
    by_cases sv : later v
    · by_cases sw : later w
      · have rb : right v=right w := by simpa [key,sv,sw] using same
        by_contra vne
        obtain ⟨u,uv,ua⟩ := sv
        obtain ⟨z,zw,za⟩ := sw
        have uw := fork v u w (ne_of_gt uv) vne ua.symm rb
        have zv := fork w z v (ne_of_gt zw) (Ne.symm vne) za.symm rb.symm
        exact (lt_asymm (uw ▸ uv)) (zv ▸ zw)
      · simp [key,sv,sw] at same
    · by_cases sw : later w
      · simp [key,sv,sw] at same
      · have la : left v=left w := by simpa [key,sv,sw] using same
        rcases lt_trichotomy v w with vw | eq | wv
        · exact False.elim (sw ⟨v,vw,la⟩)
        · exact eq
        · exact False.elim (sv ⟨w,wv,la.symm⟩)
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective key uniq

/-- Each pair of prescribed distinct vertices may be sent to arbitrary distinct images. -/
theorem perm_two {V : Type} [DecidableEq V] {a b x y : V} (hab : a≠b) (hxy : x≠y) :
    ∃ π : Equiv.Perm V, π a=x ∧ π b=y := by
  let σ := Equiv.swap a x
  have sax : σ a=x := Equiv.swap_apply_left a x
  have bs : x≠σ b := fun eq => hab (σ.injective (sax.trans eq))
  refine ⟨σ.trans (Equiv.swap (σ b) y),?_,?_⟩
  · change Equiv.swap (σ b) y (σ a)=x
    rw [sax,Equiv.swap_apply_of_ne_of_ne bs hxy]
  · exact Equiv.swap_apply_left _ _

end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles
open Finset
abbrev V (m : ℕ) := Fin m
abbrev Col (m : ℕ) := Finset (V m) × Finset (V m)
abbrev Legal {m : ℕ} (p : Col m) := p.1.card+p.2.card = m+1

structure Game (m : ℕ) (L : Type) where
  leaf : Equiv.Perm (V m) → Col m → L
  ans : L → V m
  rect : ∀ π σ p q, Legal p → Legal q → leaf π p=leaf σ q → leaf π q=leaf π p
  correct : ∀ π p, Legal p → ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p))∈p.2

namespace Game
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

def single (w : V m) : Col m := (univ,{w})
def pairCol (a b v : V m) : Col m := ({a,b},univ.erase v)

theorem legal_single (w : V m) : Legal (single w) := by simp [Legal,single]
theorem legal_omit {a b : V m} (ab : a≠b) (v : V m) : Legal (pairCol a b v) := by
  have pos := v.isLt
  simp [Legal,pairCol,ab] <;> omega

def main (j w : V m) := G.leaf (Equiv.swap j w) (single w)
def fiber (j : V m) : Finset L := univ.filter (fun l => G.ans l=j)
def extra (j : V m) : Finset L := G.fiber j \ univ.image (G.main j)

theorem image_single (π : Equiv.Perm (V m)) (v : V m) :
    π (G.ans (G.leaf π (single v)))=v :=
  mem_singleton.mp (G.correct π (single v) (legal_single v)).2

theorem ans_main (j w : V m) : G.ans (G.main j w)=j := by
  apply (Equiv.swap j w).injective
  change Equiv.swap j w (G.ans (G.leaf (Equiv.swap j w) (single w)))=_
  rw [G.image_single,Equiv.swap_apply_left]

theorem image_main {j w : V m} {p : Col m} (legal : Legal p) (π : Equiv.Perm (V m))
    (eq : G.leaf π p = G.main j w) : π j = w := by
  have crossed := G.rect π (Equiv.swap j w) p (single w) legal (legal_single w) eq
  have img := G.image_single π w
  rw [crossed,eq,G.ans_main] at img
  exact img

theorem main_inj (j : V m) : Function.Injective (G.main j) := by
  intro u v eq
  have img := G.image_main (legal_single u) (Equiv.swap j u) eq
  simpa using img

theorem fiber_card (j : V m) : (G.fiber j).card=m+(G.extra j).card := by
  have sub : univ.image (G.main j) ⊆ G.fiber j := by
    intro l mem; obtain ⟨w,_,rfl⟩ := mem_image.mp mem
    simp [fiber,G.ans_main]
  have span : (univ.image (G.main j)).card=m := by
    rw [card_image_of_injective _ (G.main_inj j)];simp
  have d := card_sdiff_of_subset sub
  have lower := card_le_card sub
  change _ = _ + (G.fiber j \ univ.image (G.main j)).card
  omega

theorem normal {j : V m} {π : Equiv.Perm (V m)} {p : Col m} (lg : Legal p)
    (out : G.ans (G.leaf π p)=j) (ordinary : G.leaf π p ∉ G.extra j) :
    G.leaf π p=G.main j (π j) := by
  have member : G.leaf π p∈G.fiber j := by simpa [fiber] using out
  have inside : G.leaf π p∈univ.image (G.main j) := by
    by_contra absent
    exact ordinary (mem_sdiff.mpr ⟨member,absent⟩)
  obtain ⟨w,_,eq⟩ := mem_image.mp inside
  rw [G.image_main lg π eq.symm]
  exact eq.symm

noncomputable def origin (a : V m) (l : L) : V m := by
  classical
  exact if h : ∃ w, ∃ π, G.leaf π (single w)=l then h.choose else a

theorem origin_spec (a w : V m) (π : Equiv.Perm (V m)) :
    G.origin a (G.leaf π (single w))=w := by
  classical
  let l := G.leaf π (single w)
  have ex : ∃ z, ∃ σ, G.leaf σ (single z)=l := ⟨w,π,rfl⟩
  change G.origin a l=w
  simp only [origin,dif_pos ex]
  obtain ⟨σ,eq⟩ := ex.choose_spec
  have cross := G.rect π σ (single w) (single ex.choose) (legal_single w) (legal_single _) eq.symm
  have first := G.image_single π ex.choose
  rw [cross,G.image_single] at first
  exact first.symm

noncomputable def bad (a b : V m) : Finset (V m) :=
  ((G.extra a) ∪ (G.extra b)).image (G.origin a)

theorem rigid {a b j w : V m} (key : j=a ∨ j=b) (ok : w∉G.bad a b)
    (π : Equiv.Perm (V m)) (val : π j=w) :
    G.leaf π (single w)=G.main j w := by
  have out := π.injective ((G.image_single π w).trans val.symm)
  have ordinary : G.leaf π (single w) ∉ G.extra j := by
    intro hit
    have mem : G.leaf π (single w) ∈ G.extra a ∪ G.extra b := by
      rcases key with rfl | rfl
      · exact mem_union_left _ hit
      · exact mem_union_right _ hit
    exact ok (mem_image.mpr ⟨_,mem,G.origin_spec a w π⟩)
  simpa [val] using G.normal (legal_single w) out ordinary

noncomputable def profile (a b j v : V m) : Finset {l // l ∈ G.extra j} := by
  classical
  exact univ.filter (fun l => ∃ π, G.leaf π (pairCol a b v)=l.val)

theorem forced {a b v w j : V m} (ab : a≠b) (π : Equiv.Perm (V m))
    (same : G.profile a b j v=G.profile a b j w)
    (atv : G.ans (G.leaf π (pairCol a b v))=j) (atw : G.ans (G.leaf π (pairCol a b w))≠j) :
    G.leaf π (pairCol a b v)=G.main j (π j) := by
  classical
  apply G.normal (legal_omit ab v) atv
  intro extra
  let l : {l // l∈G.extra j} := ⟨_,extra⟩
  have yes : l∈G.profile a b j v := by
    simpa [profile] using (show ∃ σ, G.leaf σ (pairCol a b v)=l.val from ⟨π,rfl⟩)
  rw [same] at yes
  obtain ⟨σ,eq⟩ : ∃ σ, G.leaf σ (pairCol a b w)=l.val := by simpa [profile] using yes
  have crossed := G.rect π σ (pairCol a b v) (pairCol a b w) (legal_omit ab _) (legal_omit ab _) eq.symm
  exact atw ((congrArg G.ans crossed).trans atv)

theorem exits {a b : V m} (ab : a≠b) (π : Equiv.Perm (V m)) :
    G.ans (G.leaf π (pairCol a b (π a)))=b ∧ G.ans (G.leaf π (pairCol a b (π b)))=a := by
  constructor
  · have c := G.correct π (pairCol a b (π a)) (legal_omit ab _)
    have ans : G.ans (G.leaf π (pairCol a b (π a)))=a ∨ G.ans (G.leaf π (pairCol a b (π a)))=b := by simpa [pairCol] using c.1
    apply ans.resolve_left
    intro e
    have no := (mem_erase.mp c.2).1
    exact no (congrArg π e)
  · have c := G.correct π (pairCol a b (π b)) (legal_omit ab _)
    have ans : G.ans (G.leaf π (pairCol a b (π b)))=a ∨ G.ans (G.leaf π (pairCol a b (π b)))=b := by simpa [pairCol] using c.1
    apply ans.resolve_right
    intro e
    exact (mem_erase.mp c.2).1 (congrArg π e)

theorem no_fork {a b v w z : V m} (ab : a≠b) (vw : v≠w) (vz : v≠z)
    (ow : w∉G.bad a b) (oz : z∉G.bad a b)
    (la : G.profile a b a v=G.profile a b a w)
    (rb : G.profile a b b v=G.profile a b b z) : w=z := by
  by_contra wz
  obtain ⟨π,pw,pv⟩ := perm_two ab (Ne.symm vw)
  obtain ⟨σ,sv,sz⟩ := perm_two ab vz
  obtain ⟨τ,tw,tz⟩ := perm_two ab wz
  have ep := G.exits ab π
  have es := G.exits ab σ
  rw [pw,pv] at ep
  rw [sv,sz] at es
  have aa := G.forced ab π la ep.2 (fun eq => ab (eq.symm.trans ep.1))
  have bb := G.forced ab σ rb es.1 (fun eq => ab (es.2.symm.trans eq))
  rw [pw] at aa
  rw [sz] at bb
  have ta := G.rigid (Or.inl rfl) ow τ tw
  have tb := G.rigid (Or.inr rfl) oz τ tz
  have ca := G.rect τ π (single w) (pairCol a b v) (legal_single w) (legal_omit ab v) (ta.trans aa.symm)
  have cb := G.rect τ σ (single z) (pairCol a b v) (legal_single z) (legal_omit ab v) (tb.trans bb.symm)
  exact ab ((G.ans_main a w).symm.trans ((congrArg G.ans ((ca.trans ta).symm.trans (cb.trans tb))).trans (G.ans_main b z)))

/-- Each pair of outputs forces a logarithmic number of labels beyond
the singleton-image labels. The two profiles are priced separately. -/
theorem individual_profiles {a b : V m} (ab : a≠b) :
    m ≤ (G.extra a).card+(G.extra b).card+2^(G.extra a).card+2^(G.extra b).card := by
  classical
  let S := (G.bad a b)ᶜ
  let left := fun v : S => G.profile a b a v
  let right := fun v : S => G.profile a b b v
  have bound := count left right (by
    intro v w z vw vz la rb
    apply Subtype.ext
    apply G.no_fork ab (fun eq => vw (Subtype.ext eq)) (fun eq => vz (Subtype.ext eq)) _ _ la rb
    · exact mem_compl.mp w.property
    · exact mem_compl.mp z.property)
  have size : S.card ≤ 2^(G.extra a).card+2^(G.extra b).card := by simpa using bound
  have limit : (G.bad a b).card ≤ (G.extra a).card+(G.extra b).card :=
    card_image_le.trans (card_union_le _ _)
  have rem : S.card=m-(G.bad a b).card := by simp [S,card_compl]
  omega

end Game
end MatchingRectangleFloor.PairProfiles

namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

/-- At most one output can have h or fewer surplus labels when the image set
exceeds the two profile capacities. -/
theorem rare_small (h : ℕ) (large : 2 * h + 2 ^ (h + 1) < m)
    (a b : V m) (sa : (G.extra a).card≤h) (sb : (G.extra b).card≤h) : a=b := by
  by_contra ab
  have bound := G.individual_profiles ab
  have pa := Nat.pow_le_pow_right (by decide : 0<2) sa
  have pb := Nat.pow_le_pow_right (by decide : 0<2) sb
  rw [pow_succ] at large
  omega

/-- At every finite scale, all but one output contribute logarithmically many
labels beyond their m mandatory singleton-image labels. -/
theorem total_labels (G : Game m L) (h : ℕ) (large : 2 * h + 2 ^ (h + 1) < m) :
    m*m + (m-1)*(h+1) ≤ Fintype.card L := by
  classical
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) large
  have chosen : ∃ a : V m, ∀ b : V m, b≠a → h+1≤(G.extra b).card := by
    by_cases small : ∃ a : V m, (G.extra a).card≤h
    · obtain ⟨a,sa⟩ := small
      refine ⟨a,fun b ba => ?_⟩
      by_contra low
      exact ba (G.rare_small h large b a (by omega) sa)
    · refine ⟨⟨0,pos⟩,fun b _ => ?_⟩
      by_contra low
      exact small ⟨b,by omega⟩
  obtain ⟨a,other⟩ := chosen
  have part := Finset.card_eq_sum_card_fiberwise (f := G.ans) (s := (univ : Finset L)) (t := (univ : Finset (V m)))
    (fun l _ => Finset.mem_univ (G.ans l))
  have count : Fintype.card L=m*m+∑ j : V m,(G.extra j).card := by
    change (univ : Finset L).card=_ 
    rw [part]
    change (∑ j : V m,(G.fiber j).card)=_
    simp only [G.fiber_card,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have estimate : (∑ _j ∈ univ.erase a,(h+1)) ≤ ∑ j ∈ univ.erase a,(G.extra j).card := by
    apply sum_le_sum
    intro b hb
    exact other b (mem_erase.mp hb).1
  have num : (univ.erase a).card=m-1 := by simp
  simp only [sum_const,num,nsmul_eq_mul,Nat.cast_id] at estimate
  have tot := Finset.sum_erase_add univ (fun j => (G.extra j).card) (mem_univ a)
  omega

end MatchingRectangleFloor.PairProfiles.Game

namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
namespace ThreeRestriction
open MatchingRectangleFloor.ExactThree (images perm pq legalBit finite_floor)
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

theorem triple (e : Fin 3 ↪ Fin m) : 6 ≤ ∑ i : Fin 3, (G.extra (e i)).card := by
  classical
  let E : (Fin 3 ⊕ {z : Fin m // z ∉ Set.range e}) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun z : Fin m => z ∈ Set.range e))
  have axis (i : Fin 3) : E (Sum.inl i)=e i := rfl
  let row := fun r : Fin 6 =>
    (E.symm.trans (Equiv.sumCongr (perm r) (Equiv.refl _))).trans E
  have row_on (r : Fin 6) (i : Fin 3) : row r (e i)=e (images r i) := by
    calc
      row r (e i) = row r (E (Sum.inl i)) := by rw [axis]
      _ = E (Sum.inl ((perm r) i)) := by simp [row]
      _ = e (images r i) := rfl
  let col := fun c : Fin 9 =>
    (((univ : Finset (Fin 3)).erase (pq c).1).map e,
      (univ : Finset (Fin m)).erase (e (pq c).2))
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (e 0).isLt
  have allowed (c : Fin 9) : Legal (col c) := by
    simp [Legal,col]
    omega
  let label := fun (r : Fin 6) (c : Fin 9) => G.leaf (row r) (col c)
  let bank := fun i : Fin 3 => G.extra (e i) ∪
    (univ : Finset (Fin 3)).image (fun j => G.main (e i) (e j))
  let T := (univ : Finset (Fin 3)).biUnion bank
  have labels (r c) : label r c ∈ T := by
    have ok := (G.correct (row r) (col c) (allowed c)).1
    obtain ⟨i,_,hz⟩ := mem_map.mp ok
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    apply mem_union.mpr
    by_cases hi : label r c ∈ G.extra (e i)
    · exact Or.inl hi
    · right
      apply mem_image.mpr
      refine ⟨images r i,mem_univ _,?_⟩
      have h := G.normal (allowed c) hz.symm hi
      rw [row_on] at h
      exact h.symm
  let read := Function.invFun e
  have read_e (i : Fin 3) : read (e i)=i := Function.leftInverse_invFun e.injective i
  have bound : 15 ≤ Fintype.card T := by
    apply finite_floor (fun r c => (⟨label r c,labels r c⟩ : T))
      (fun l => read (G.ans l.val))
    · intro r s c d eq
      apply Subtype.ext
      exact G.rect (row r) (row s) (col c) (col d) (allowed c) (allowed d) (congrArg Subtype.val eq)
    · intro r c
      obtain ⟨hp,hq⟩ := G.correct (row r) (col c) (allowed c)
      obtain ⟨i,hi,hv⟩ := mem_map.mp hp
      change legalBit r c (read (G.ans (G.leaf (row r) (col c))))=true
      rw [←hv,read_e]
      apply decide_eq_true
      refine ⟨(mem_erase.mp hi).1,?_⟩
      have neq := (mem_erase.mp hq).1
      rw [←hv,row_on] at neq
      exact fun h => neq (congrArg e h)
  have upper : T.card ≤ ∑ i : Fin 3, ((G.extra (e i)).card + 3) := by
    calc T.card ≤ ∑ i : Fin 3, (bank i).card := Finset.card_biUnion_le
         _ ≤ _ := by
           apply sum_le_sum
           intro i _
           exact (card_union_le _ _).trans (Nat.add_le_add_left
             (show ((univ : Finset (Fin 3)).image (fun j => G.main (e i) (e j))).card ≤ 3 by
               simpa using (card_image_le (s := (univ : Finset (Fin 3))) (f := fun j => G.main (e i) (e j)))) _)
  have lower : 15 ≤ T.card := by simpa using bound
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  omega

end ThreeRestriction
end MatchingRectangleFloor.PairProfiles.Game

namespace MatchingRectangleFloor.PairProfiles.Game.ThreeRestriction
open Finset
open MatchingRectangleFloor.ExactThree (images perm pq legalBit finite_floor)
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

theorem all_extra (e targets : Fin 3 ↪ Fin m) (row : Fin 6 → Equiv.Perm (Fin m))
    (row_on : ∀ r i, row r (e i) = targets (images r i))
    (tight : (∑ i : Fin 3, (G.extra (e i)).card) ≤ 6)
    (i : Fin 3) {l : L} (hl : l ∈ G.extra (e i)) :
    ∃ r c, G.leaf (row r) (((univ : Finset (Fin 3)).erase (pq c).1).map e,
       (univ : Finset (Fin m)).erase (targets (pq c).2)) = l := by
  classical
  let col := fun c : Fin 9 =>
    (((univ : Finset (Fin 3)).erase (pq c).1).map e,
      (univ : Finset (Fin m)).erase (targets (pq c).2))
  have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (e 0).isLt
  have allowed (c : Fin 9) : Legal (col c) := by
    simp [Legal,col]
    omega
  let label := fun (r : Fin 6) (c : Fin 9) => G.leaf (row r) (col c)
  let bank := fun i : Fin 3 => G.extra (e i) ∪
    (univ : Finset (Fin 3)).image (fun j => G.main (e i) (targets j))
  let T := (univ : Finset (Fin 3)).biUnion bank
  have labels (r c) : label r c ∈ T := by
    have ok := (G.correct (row r) (col c) (allowed c)).1
    obtain ⟨i,_,hz⟩ := mem_map.mp ok
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    apply mem_union.mpr
    by_cases hi : label r c ∈ G.extra (e i)
    · exact Or.inl hi
    · right
      apply mem_image.mpr
      refine ⟨images r i,mem_univ _,?_⟩
      have h := G.normal (allowed c) hz.symm hi
      rw [row_on] at h
      exact h.symm
  let read := Function.invFun e
  have read_e (i : Fin 3) : read (e i)=i := Function.leftInverse_invFun e.injective i
  let D := (univ : Finset (Fin 6 × Fin 9)).image (fun rc => label rc.1 rc.2)
  have inside (r c) : label r c ∈ D := mem_image.mpr ⟨(r,c),mem_univ _,rfl⟩
  have sub : D ⊆ T := by
    intro l hl
    obtain ⟨rc,_,rfl⟩ := mem_image.mp hl
    exact labels _ _
  have bound : 15 ≤ Fintype.card D := by
    apply finite_floor (fun r c => (⟨label r c,inside r c⟩ : D))
      (fun l => read (G.ans l.val))
    · intro r s c d eq
      apply Subtype.ext
      exact G.rect (row r) (row s) (col c) (col d) (allowed c) (allowed d) (congrArg Subtype.val eq)
    · intro r c
      obtain ⟨hp,hq⟩ := G.correct (row r) (col c) (allowed c)
      obtain ⟨i,hi,hv⟩ := mem_map.mp hp
      change legalBit r c (read (G.ans (G.leaf (row r) (col c))))=true
      rw [←hv,read_e]
      apply decide_eq_true
      refine ⟨(mem_erase.mp hi).1,?_⟩
      have neq := (mem_erase.mp hq).1
      rw [←hv,row_on] at neq
      exact fun h => neq (congrArg targets h)
  have upper : T.card ≤ ∑ i : Fin 3, ((G.extra (e i)).card + 3) := by
    calc T.card ≤ ∑ i : Fin 3, (bank i).card := Finset.card_biUnion_le
         _ ≤ _ := by
           apply sum_le_sum
           intro i _
           exact (card_union_le _ _).trans (Nat.add_le_add_left
             (show ((univ : Finset (Fin 3)).image (fun j => G.main (e i) (targets j))).card ≤ 3 by
               simpa using (card_image_le (s := (univ : Finset (Fin 3))) (f := fun j => G.main (e i) (targets j)))) _)
  have lower : 15 ≤ D.card := by simpa using bound
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  have same : D = T := Finset.eq_of_subset_of_card_le sub (by omega)
  have hT : l ∈ T := mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ hl⟩
  rw [←same] at hT
  obtain ⟨rc,_,hr⟩ := mem_image.mp hT
  exact ⟨rc.1,rc.2,hr⟩

end MatchingRectangleFloor.PairProfiles.Game.ThreeRestriction

namespace MatchingRectangleFloor.PairProfiles.Game.FourBoard
open Finset
open MatchingRectangleFloor.ExactThree (images pq)
abbrev F := Fin 4
def keep : F → Fin 3 → F := ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]
def raw : F → F → Fin 6 → F → F := ![![![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1]], ![![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0]], ![![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0]], ![![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]], ![![![1, 0, 2, 3], ![1, 0, 3, 2], ![2, 0, 1, 3], ![2, 0, 3, 1], ![3, 0, 1, 2], ![3, 0, 2, 1]], ![![0, 1, 2, 3], ![0, 1, 3, 2], ![2, 1, 0, 3], ![2, 1, 3, 0], ![3, 1, 0, 2], ![3, 1, 2, 0]], ![![0, 2, 1, 3], ![0, 2, 3, 1], ![1, 2, 0, 3], ![1, 2, 3, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]], ![![0, 3, 1, 2], ![0, 3, 2, 1], ![1, 3, 0, 2], ![1, 3, 2, 0], ![2, 3, 0, 1], ![2, 3, 1, 0]]], ![![![1, 2, 0, 3], ![1, 3, 0, 2], ![2, 1, 0, 3], ![2, 3, 0, 1], ![3, 1, 0, 2], ![3, 2, 0, 1]], ![![0, 2, 1, 3], ![0, 3, 1, 2], ![2, 0, 1, 3], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 2, 1, 0]], ![![0, 1, 2, 3], ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 3, 2, 0], ![3, 0, 2, 1], ![3, 1, 2, 0]], ![![0, 1, 3, 2], ![0, 2, 3, 1], ![1, 0, 3, 2], ![1, 2, 3, 0], ![2, 0, 3, 1], ![2, 1, 3, 0]]], ![![![1, 2, 3, 0], ![1, 3, 2, 0], ![2, 1, 3, 0], ![2, 3, 1, 0], ![3, 1, 2, 0], ![3, 2, 1, 0]], ![![0, 2, 3, 1], ![0, 3, 2, 1], ![2, 0, 3, 1], ![2, 3, 0, 1], ![3, 0, 2, 1], ![3, 2, 0, 1]], ![![0, 1, 3, 2], ![0, 3, 1, 2], ![1, 0, 3, 2], ![1, 3, 0, 2], ![3, 0, 1, 2], ![3, 1, 0, 2]], ![![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 0, 2, 3], ![1, 2, 0, 3], ![2, 0, 1, 3], ![2, 1, 0, 3]]]]
def embed (a : F) : Fin 3 ↪ F := ⟨keep a,
  (by decide : ∀ a : F, ∀ x y : Fin 3, keep a x=keep a y → x=y) a⟩
noncomputable def perm (a w : F) (r : Fin 6) : Equiv.Perm F := Equiv.ofBijective (raw a w r)
  (Finite.injective_iff_bijective.mp ((by decide :
    ∀ a w r, ∀ x y : F, raw a w r x=raw a w r y → x=y) a w r))
theorem image (a w r i) : perm a w r (embed a i)=embed w (images r i) := by
  exact (by decide : ∀ a w r i, raw a w r (keep a i)=keep w (images r i)) a w r i
theorem omitted (a w r) : perm a w r a=w := by
  exact (by decide : ∀ a w r,raw a w r a=w) a w r
theorem included (a j : F) (different : a≠j) : ∃ i,embed a i=j := by
  exact (by decide : ∀ a j : F,a≠j → ∃ i,keep a i=j) a j different
theorem kept_ne (a i) : embed a i≠a := by
  exact (by decide : ∀ a i, keep a i≠a) a i
end MatchingRectangleFloor.PairProfiles.Game.FourBoard


namespace MatchingRectangleFloor.PairProfiles.Game.FourBoard
open Finset
variable {L : Type} [Fintype L] [DecidableEq L] (G : Game 4 L)

theorem uniform (small : Fintype.card L ≤ 24) (j : F) : (G.extra j).card = 2 := by
  classical
  let f := fun j : F => (G.extra j).card
  have triples (a : F) : 6 ≤ ∑ i, f (embed a i) := ThreeRestriction.triple G (embed a)
  have h0 := triples 0
  have h1 := triples 1
  have h2 := triples 2
  have h3 := triples 3
  have part := Finset.card_eq_sum_card_fiberwise (f := G.ans) (s := (univ : Finset L))
    (t := (univ : Finset F)) (fun l _ => mem_univ (G.ans l))
  have count : Fintype.card L = 16 + ∑ j : F, f j := by
    change (univ : Finset L).card = _
    rw [part]
    change (∑ j : F, (G.fiber j).card) = _
    simp only [f, G.fiber_card, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] <;> norm_num
  change f j=2
  simp [Fin.sum_univ_succ,embed,keep] at h0 h1 h2 h3 count
  rcases (by decide : ∀ j : F, j=0 ∨ j=1 ∨ j=2 ∨ j=3) j with rfl | rfl | rfl | rfl <;> omega

noncomputable def support (l : L) : Finset F := by
  classical
  exact univ.filter (fun w => ∃ (π : Equiv.Perm F) (p : Col 4),
      Legal p ∧ G.leaf π p=l ∧ π (G.ans l)=w)

theorem restricted {l : L} {σ : Equiv.Perm F} {q : Col 4} (legal : Legal q)
    (event : G.leaf σ q=l) : support G l ⊆ q.2 := by
  classical
  intro w hw
  obtain ⟨π,p,hp,hπ,hv⟩ := (mem_filter.mp hw).2
  have crossed := G.rect π σ p q hp legal (hπ.trans event.symm)
  have valid := (G.correct π q legal).2
  rw [crossed,hπ,hv] at valid
  exact valid

theorem representative (uniformity : ∀ j, (G.extra j).card=2)
    {j : F} {l : L} (hl : l∈G.extra j) (a w : F) (away : a≠j) :
    ∃ (π : Equiv.Perm F) (p : Col 4) (v : F),
      Legal p ∧ G.leaf π p=l ∧ π a=w ∧ v≠w ∧ p.2=univ.erase v := by
  classical
  obtain ⟨i,hi⟩ := included a j away
  have bound : (∑ i : Fin 3,(G.extra (embed a i)).card) ≤ 6 := by simp [uniformity]
  obtain ⟨r,c,h⟩ := ThreeRestriction.all_extra G (embed a) (embed w) (perm a w)
    (image a w) bound i (hi.symm ▸ hl)
  let v := embed w (MatchingRectangleFloor.ExactThree.pq c).2
  refine ⟨perm a w r, _, v, ?_,h,omitted a w r,kept_ne w _,rfl⟩
  simp [Legal]

theorem support_two (u : ∀ j, (G.extra j).card=2) {j : F} {l : L} (hl : l∈G.extra j) :
    (support G l).card=2 := by
  classical
  obtain ⟨a,ha⟩ := (by decide : ∀ j : F, ∃ a : F, a≠j) j
  have answer : G.ans l=j := (mem_filter.mp (mem_sdiff.mp hl).1).2
  have both (w : F) : (∃ b∈support G l,b≠w) ∧ (∃ b∉support G l,b≠w) := by
    obtain ⟨π,p,v,lg,event,pa,hv,col⟩ := representative G u hl a w ha
    constructor
    · refine ⟨π j, mem_filter.mpr ⟨mem_univ _,π,p,lg,event,by rw [answer]⟩, ?_⟩
      intro eq
      exact ha (π.injective (pa.trans eq.symm))
    · refine ⟨v,?_,hv⟩
      intro hv'
      have bad := restricted G lg event hv'
      rw [col] at bad
      exact (mem_erase.mp bad).1 rfl
  exact (by decide : ∀ S : Finset F,
    (∀ w : F, (∃ b∈S,b≠w) ∧ (∃ b∉S,b≠w)) → S.card=2) (support G l) both

theorem singleton_main (u : ∀ j,(G.extra j).card=2) (π : Equiv.Perm F) (j : F) :
    G.leaf π (single (π j))=G.main j (π j) := by
  have out : G.ans (G.leaf π (single (π j)))=j := π.injective (G.image_single π (π j))
  apply G.normal (legal_single _) out
  intro hx
  have two := support_two G u hx
  have sub := restricted G (legal_single (π j)) (show G.leaf π (single (π j))=G.leaf π (single (π j)) from rfl)
  have one := card_le_card sub
  change _ ≤ ({π j} : Finset F).card at one
  have absurdity : (2 : ℕ) ≤ 1 := by simpa only [card_singleton,two] using one
  exact (by decide : ¬ (2 : ℕ) ≤ 1) absurdity

end MatchingRectangleFloor.PairProfiles.Game.FourBoard


namespace MatchingRectangleFloor.FourProfiles
abbrev Image := Fin 4
abbrev Profile := Fin 21
def maskA : Profile → ℕ := ![3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 10, 10, 12]
def maskB : Profile → ℕ := ![3, 5, 6, 9, 10, 12, 5, 6, 9, 10, 12, 6, 9, 10, 12, 9, 10, 12, 10, 12, 12]
def row : Profile → ℕ := ![0, 0, 0, 0, 0, 32, 0, 0, 0, 512, 0, 0, 4096, 0, 0, 0, 0, 0, 0, 0, 0]
def need (i : Profile) (v w : Image) : Bool :=
  decide (w ≠ v) &&
    (!((maskA i).testBit w.val) || (maskA i).testBit v.val) &&
    (!((maskB i).testBit w.val) || (maskB i).testBit v.val)
def compatible (i j : Profile) : Bool := (row i).testBit j.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem fits (i j : Profile) :
    compatible i j = true ↔
      ∀ v w z : Image, need i v w = true → need j v z = true → w = z := by
  exact (by decide : ∀ a b : Profile, compatible a b = true ↔
        ∀ v w z : Image, need a v w = true → need b v z = true → w=z) i j

def sameSplit (a b c d : Profile) : Bool :=
  decide (a=b ∧ b=c ∧ c=d ∧ maskA a + maskB a=15 ∧
    (maskA a &&& maskB a)=0)

/- Passing all six necessary pair tests forces all outputs to use the same partition. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem four :
    ∀ a b : Profile, compatible a b=true →
      ∀ c : Profile, compatible a c=true → compatible b c=true →
        ∀ d : Profile, compatible a d=true → compatible b d=true → compatible c d=true →
          sameSplit a b c d=true := by decide

/- Every two-element support on four images is represented by one of the six masks. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem cover (s t : Finset Image) (hs : s.card=2) (ht : t.card=2) :
    ∃ i : Profile, (∀ j : Image, (maskA i).testBit j.val=decide (j∈s)) ∧
                   (∀ j : Image, (maskB i).testBit j.val=decide (j∈t)) ∨
      (∀ j : Image, (maskA i).testBit j.val=decide (j∈t)) ∧
      (∀ j : Image, (maskB i).testBit j.val=decide (j∈s)) := by
  exact (by decide : ∀ s t : Finset Image, s.card=2 → t.card=2 →
    ∃ i : Profile, (∀ j : Image, (maskA i).testBit j.val=decide (j∈s)) ∧
                   (∀ j : Image, (maskB i).testBit j.val=decide (j∈t)) ∨
      (∀ j : Image, (maskA i).testBit j.val=decide (j∈t)) ∧
      (∀ j : Image, (maskB i).testBit j.val=decide (j∈s))) s t hs ht

end MatchingRectangleFloor.FourProfiles


namespace MatchingRectangleFloor.PairProfiles.Game.FourBoard
open Finset
open MatchingRectangleFloor.FourProfiles (Profile maskA maskB need fits compatible)
variable {L : Type} [Fintype L] [DecidableEq L] (G : Game 4 L)
structure Spec (j : F) (p : Profile) where
  left : L
  right : L
  labels : G.extra j={left,right}
  insideA : ∀ w : F, (maskA p).testBit w.val=decide (w∈support G left)
  insideB : ∀ w : F, (maskB p).testBit w.val=decide (w∈support G right)

theorem give_spec (u : ∀ j,(G.extra j).card=2) (j : F) : ∃ p, Nonempty (Spec G j p) := by
  classical
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp (u j)
  have ha : a∈G.extra j := by simp [eq]
  have hb : b∈G.extra j := by simp [eq]
  obtain ⟨p,orientation⟩ := MatchingRectangleFloor.FourProfiles.cover
    (support G a) (support G b) (support_two G u ha) (support_two G u hb)
  refine ⟨p,?_⟩
  rcases orientation with ⟨A,B⟩ | ⟨A,B⟩
  · exact ⟨⟨a,b,eq,A,B⟩⟩
  · exact ⟨⟨b,a,by simpa [Finset.pair_comm] using eq,A,B⟩⟩

theorem main_fiber (u : ∀ j,(G.extra j).card=2) {j w : F} {q : Col 4}
    {ρ : Equiv.Perm F} (lg : Legal q) (occ : G.leaf ρ q=G.main j w)
    (π : Equiv.Perm F) (img : π j=w) : G.leaf π q=G.main j w := by
  have atw := singleton_main G u π j
  rw [img] at atw
  exact (G.rect π ρ (single w) q (legal_single _) lg (atw.trans occ.symm)).trans atw

theorem no_clash (u : ∀ j,(G.extra j).card=2) {a b w z : F} (ab : a≠b) (wz : w≠z)
    {q : Col 4} (lg : Legal q) {π σ : Equiv.Perm F}
    (one : G.leaf π q=G.main a w) (two : G.leaf σ q=G.main b z) : False := by
  obtain ⟨ρ,ra,rb⟩ := perm_two ab wz
  have collision := (main_fiber G u lg one ρ ra).symm.trans (main_fiber G u lg two ρ rb)
  exact ab ((G.ans_main a w).symm.trans ((congrArg G.ans collision).trans (G.ans_main b z)))

theorem own_images {π : Equiv.Perm F} {q : Col 4} (lg : Legal q) {j : F} {l : L}
    (leaf : G.leaf π q=l) (out : G.ans l=j) : π j ∈ support G l := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,π,q,lg,leaf,by rw [out]⟩

theorem required_main {j b v w : F} {p : Profile} (s : Spec G j p) (jb : j≠b)
    (test : need p v w=true) : ∃ π, G.leaf π (pairCol j b v)=G.main j w := by
  classical
  have av : w≠v := by
    by_contra e
    simp [need,e] at test
  obtain ⟨π,first,second⟩ := perm_two jb av
  have out := (G.exits jb π).2
  rw [second] at out
  have lg := legal_omit jb v
  refine ⟨π,?_⟩
  rw [←first]
  apply G.normal lg out
  intro extra
  have realized := own_images G lg (l:=G.leaf π (pairCol j b v)) rfl out
  rw [first] at realized
  have exclude : v∉support G (G.leaf π (pairCol j b v)) := by
    intro inside
    exact (mem_erase.mp (restricted G lg rfl inside)).1 rfl
  rw [s.labels,mem_insert,mem_singleton] at extra
  rcases extra with h | h
  · rw [h] at realized exclude
    simp [need,s.insideA,realized,exclude] at test
  · rw [h] at realized exclude
    simp [need,s.insideB,realized,exclude] at test

theorem pair_fits (u : ∀ j,(G.extra j).card=2) {a b : F} (ab : a≠b)
    {pa pb : Profile} (sa : Spec G a pa) (sb : Spec G b pb) : compatible pa pb=true := by
  apply (fits _ _).mpr
  intro v w z ha hb
  by_contra wz
  obtain ⟨π,hπ⟩ := required_main G sa ab ha
  obtain ⟨σ,hσ⟩ := required_main G sb (Ne.symm ab) hb
  have board : pairCol b a v=pairCol a b v := by simp [pairCol,Finset.pair_comm]
  rw [board] at hσ
  exact no_clash G u ab wz (legal_omit ab v) hπ hσ

end MatchingRectangleFloor.PairProfiles.Game.FourBoard


namespace MatchingRectangleFloor.PairProfiles.Game.FourBoard
open Finset
open MatchingRectangleFloor.FourProfiles (Profile maskA maskB need four sameSplit)
variable {L : Type} [Fintype L] [DecidableEq L] (G : Game 4 L)

theorem block_exit (u : ∀ j,(G.extra j).card=2) {a b v w z : F} (ab : a≠b) (wz : w≠z)
    {pa pb : Profile} (sa : Spec G a pa) (sb : Spec G b pb)
    (noB : (maskB pa).testBit w.val=false) (demand : need pb v z=true)
    (π : Equiv.Perm F) (piA : π a=w) (piB : π b=v) :
    G.leaf π (pairCol a b v)=sa.left := by
  classical
  have out := (G.exits ab π).2
  rw [piB] at out
  have lg := legal_omit ab v
  obtain ⟨σ,hσ⟩ := required_main G sb (Ne.symm ab) demand
  have board : pairCol b a v=pairCol a b v := by simp [pairCol,Finset.pair_comm]
  rw [board] at hσ
  have ex : G.leaf π (pairCol a b v)∈G.extra a := by
    by_contra nn
    have main := G.normal lg out nn
    rw [piA] at main
    exact no_clash G u ab wz lg main hσ
  rw [sa.labels,mem_insert,mem_singleton] at ex
  rcases ex with h | h
  · exact h
  · have present := own_images G lg h (h ▸ out)
    rw [piA] at present
    have table := sa.insideB w
    rw [noB] at table
    simp [present] at table

theorem lower (G : Game 4 L) : 25 ≤ Fintype.card L := by
  classical
  by_contra low
  have u (j : F) : (G.extra j).card=2 := uniform G (by omega) j
  choose p has using give_spec G u
  let s (j : F) : Spec G j (p j) := Classical.choice (has j)
  have bound (a b : F) (ab : a≠b) := pair_fits G u ab (s a) (s b)
  have h := four (p 0) (p 1) (bound 0 1 (by decide))
    (p 2) (bound 0 2 (by decide)) (bound 1 2 (by decide))
    (p 3) (bound 0 3 (by decide)) (bound 1 3 (by decide)) (bound 2 3 (by decide))
  simp only [sameSplit,decide_eq_true_eq] at h
  obtain ⟨eq01,eq12,eq23,apart⟩ := h
  have good : sameSplit (p 0) (p 0) (p 0) (p 0)=true := by
    apply decide_eq_true
    exact ⟨rfl,rfl,rfl,apart⟩
  obtain ⟨w,v,z,wv,wz,vz,left,forceV,forceZ⟩ :=
    (by decide : ∀ p : Profile, sameSplit p p p p=true →
      ∃ w v z : F, w≠v ∧ w≠z ∧ v≠z ∧ (maskB p).testBit w.val=false ∧
        need p v z=true ∧ need p z v=true) (p 0) good
  have ab : (0 : F) ≠ 1 := by decide
  obtain ⟨π,πa,πb⟩ := perm_two ab wv
  obtain ⟨σ,σa,σb⟩ := perm_two ab wz
  rw [eq01] at forceV forceZ
  have x := block_exit G u ab wz (s 0) (s 1) left forceV π πa πb
  have y := block_exit G u ab wv (s 0) (s 1) left forceZ σ σa σb
  have crossed := G.rect π σ _ _ (legal_omit ab v) (legal_omit ab z) (x.trans y.symm)
  obtain ⟨ρ,hρ⟩ := required_main G (s 1) (Ne.symm ab) forceZ
  have board : pairCol (1 : F) 0 z=pairCol 0 1 z := by simp [pairCol,Finset.pair_comm]
  rw [board] at hρ
  have atZ := main_fiber G u (legal_omit ab z) hρ π πb
  have atV := (G.exits ab π).2
  rw [πb] at atV
  have atZ' := G.ans_main (1:F) v
  rw [←atZ,crossed,atV] at atZ'
  exact ab atZ'

end MatchingRectangleFloor.PairProfiles.Game.FourBoard


namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
variable {m k : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)

/-- A k-output restriction retains at most k² main labels plus the surplus of its outputs. -/
theorem heredity (e : Fin k ↪ Fin m) (i₀ : Fin k) :
    ∃ (T : Finset L) (_H : Game k T),
      T.card ≤ k*k+∑ i : Fin k, (G.extra (e i)).card := by
  classical
  letI : Nonempty (Fin k) := ⟨i₀⟩
  let E : (Fin k ⊕ {z : Fin m // z ∉ Set.range e}) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun z : Fin m => z ∈ Set.range e))
  have axis (i : Fin k) : E (Sum.inl i)=e i := rfl
  let row := fun π : Equiv.Perm (Fin k) =>
    (E.symm.trans (Equiv.sumCongr π (Equiv.refl _))).trans E
  have on_row (π) (i : Fin k) : row π (e i)=e (π i) := by
    calc row π (e i) = row π (E (Sum.inl i)) := by rw [axis]
         _ = E (Sum.inl (π i)) := by simp [row]
         _ = e (π i) := rfl
  let U := (univ : Finset (Fin k)).map e
  have insideU (i : Fin k) : e i∈U := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let col := fun q : Col k => (q.1.map e,q.2.map e ∪ Uᶜ)
  have allowed (q : Col k) (hq : Legal q) : Legal (col q) := by
    have dis : Disjoint (q.2.map e) Uᶜ := disjoint_left.mpr (by
      intro a ha hc
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      exact mem_compl.mp hc (insideU i))
    have sub : k ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
    change (q.1.map e).card+(q.2.map e ∪ Uᶜ).card=m+1
    simp only [card_union_of_disjoint dis,card_map,card_compl,U,card_univ,Fintype.card_fin]
    change q.1.card+q.2.card=k+1 at hq
    omega
  let bank := fun i : Fin k => G.extra (e i) ∪
    (univ : Finset (Fin k)).image (fun j => G.main (e i) (e j))
  let T := (univ : Finset (Fin k)).biUnion bank
  have main_mem (i j : Fin k) : G.main (e i) (e j)∈T :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
  have used (π) (p : Col k) (legal : Legal p) : G.leaf (row π) (col p)∈T := by
    have lg := allowed p legal
    obtain ⟨i,_,hu⟩ := mem_map.mp (G.correct (row π) (col p) lg).1
    by_cases extra : G.leaf (row π) (col p)∈G.extra (e i)
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ extra⟩
    · have hh := G.normal lg hu.symm extra
      rw [on_row] at hh
      rw [hh]
      exact main_mem _ _
  let leaf (π : Equiv.Perm (Fin k)) (p : Col k) : T :=
    if h : Legal p then ⟨G.leaf (row π) (col p), used π p h⟩ else
      ⟨G.main (e i₀) (e i₀),main_mem i₀ i₀⟩
  have physical (π : Equiv.Perm (Fin k)) (p : Col k) (hp : Legal p) :
      (leaf π p).val = G.leaf (row π) (col p) := by
    simp only [leaf, dif_pos hp]
  let read := Function.invFun e
  have read_e (i : Fin k) : read (e i)=i := Function.leftInverse_invFun e.injective i
  refine ⟨T,⟨leaf,fun l => read (G.ans l.val),?_,?_⟩,?_⟩
  · intro π σ p q hp hq eq
    apply Subtype.ext
    have same : (leaf π p).val = (leaf σ q).val := congrArg Subtype.val eq
    rw [physical π p hp, physical σ q hq] at same
    change (leaf π q).val = (leaf π p).val
    rw [physical π q hq, physical π p hp]
    exact G.rect (row π) (row σ) (col p) (col q) (allowed _ hp) (allowed _ hq) same
  · intro π p hp
    simp only [leaf,dif_pos hp]
    obtain ⟨ha,hb⟩ := G.correct (row π) (col p) (allowed p hp)
    obtain ⟨i,hi,eq⟩ := mem_map.mp ha
    rw [←eq,on_row] at hb
    rw [←eq,read_e]
    refine ⟨hi,?_⟩
    rcases mem_union.mp hb with h | h
    · obtain ⟨j,hj,applyeq⟩ := mem_map.mp h
      rwa [←e.injective applyeq]
    · exact False.elim (mem_compl.mp h (insideU _))
  · calc T.card ≤ ∑ i : Fin k, (bank i).card := card_biUnion_le
         _ ≤ ∑ i : Fin k, ((G.extra (e i)).card+k) := by
           apply sum_le_sum
           intro i _
           exact (card_union_le _ _).trans (Nat.add_le_add_left
             (show ((univ : Finset (Fin k)).image (fun j => G.main (e i) (e j))).card ≤ k by
               simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := fun j => G.main (e i) (e j)))) _)
         _ = _ := by simp [sum_add_distrib,Nat.add_comm]
end MatchingRectangleFloor.PairProfiles.Game

namespace MatchingRectangleFloor.SampleAverage
open Finset
theorem sharp {m k B q : ℕ} (f : Fin m → ℕ) (hm : k ≤ m) (hcut : k*q < B + k)
    (localFloor : ∀ e : Fin k ↪ Fin m, B ≤ ∑ i, f (e i)) :
    B + (m-k)*q ≤ ∑ j, f j := by
  classical
  have on_set (S : Finset (Fin m)) (size : S.card= k) : B ≤ ∑ j ∈ S, f j := by
    let e : Fin k ≃ S := (S.equivFinOfCardEq size).symm
    let i : Fin k ↪ Fin m := ⟨fun x => (e x).val, fun x y h => e.injective (Subtype.ext h)⟩
    calc B ≤ ∑ x : Fin k, f (i x) := localFloor i
         _ = ∑ x : S, f x.val := Equiv.sum_comp e (fun y : S => f y.val)
         _ = ∑ x ∈ S, f x := Finset.sum_coe_sort S f
  let A := (univ : Finset (Fin m)).filter (fun i => f i < q)
  have few : A.card≤ k := by
    by_contra h
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq (s:=A) (n:= k) (by omega)
    have each : ∀ j ∈ S, f j + 1 ≤ q := by
      intro j hj
      exact (mem_filter.mp (sub hj)).2
    have sum := sum_le_sum each
    simp only [sum_add_distrib,sum_const,size,nsmul_eq_mul,mul_one] at sum
    simp only [Nat.cast_id] at sum
    have := on_set S size
    omega
  obtain ⟨S,sub,size⟩ := exists_superset_card_eq few
    (by simpa using hm : k ≤ Fintype.card (Fin m))
  have base := on_set S size
  have rest : ∑ _j ∈ Sᶜ, q ≤ ∑ j ∈ Sᶜ, f j := by
    apply sum_le_sum
    intro j hj
    by_contra low
    have hA : j ∈ A := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact (mem_compl.mp hj) (sub hA)
  rw [sum_const,card_compl,size,Fintype.card_fin,nsmul_eq_mul] at rest
  simp only [Nat.cast_id] at rest
  have part := sum_add_sum_compl S f
  exact (Nat.add_le_add base rest).trans_eq part

end MatchingRectangleFloor.SampleAverage


namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
theorem scale_four {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)
    (hm : 4 ≤ m) : m * m + (3 * m - 3) ≤ Fintype.card L := by
  classical
  have localFloor (e : Fin 4 ↪ Fin m) : 9 ≤ ∑ i, (G.extra (e i)).card := by
    obtain ⟨T,H,bound⟩ := heredity G e 0
    have low : 25 ≤ T.card := by simpa using FourBoard.lower H
    omega
  have global := MatchingRectangleFloor.SampleAverage.sharp (k:=4) (B:=9) (q:=3)
    (fun j => (G.extra j).card) hm (by decide) localFloor
  have part := Finset.card_eq_sum_card_fiberwise (f := G.ans) (s := (univ : Finset L))
    (t := (univ : Finset (V m))) (fun l _ => mem_univ (G.ans l))
  have count : Fintype.card L = m * m + ∑ j : V m, (G.extra j).card := by
    change (univ : Finset L).card = _
    rw [part]
    change (∑ j : V m, (G.fiber j).card) = _
    simp only [G.fiber_card, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [count]
  apply Nat.add_le_add_left
  change 9 + (m - 4) * 3 ≤ ∑ j : V m, (G.extra j).card at global
  omega
end MatchingRectangleFloor.PairProfiles.Game

namespace MatchingRectangleFloor.PairProfiles.Game.FourBoard.Local
open Finset
open MatchingRectangleFloor.FourProfiles (Profile maskA maskB need fits compatible sameSplit)
variable {L : Type} [Fintype L] [DecidableEq L] (G : Game 4 L)
abbrev Regular (j : F) := ∀ l ∈ G.extra j, (support G l).card = 2

theorem read_all (a : F) (tight : (∑ i, (G.extra (embed a i)).card) ≤ 6)
    {j : F} (away : a ≠ j) : Regular G j := by
  intro l hl
  classical
  have answer : G.ans l=j := (mem_filter.mp (mem_sdiff.mp hl).1).2
  obtain ⟨i,hi⟩ := included a j away
  have both (w : F) : (∃ b∈support G l,b≠w) ∧ (∃ b∉support G l,b≠w) := by
    obtain ⟨r,c,event⟩ := ThreeRestriction.all_extra G (embed a) (embed w) (perm a w)
      (image a w) tight i (hi.symm ▸ hl)
    let p : Col 4 := (((univ : Finset (Fin 3)).erase (MatchingRectangleFloor.ExactThree.pq c).1).map (embed a),
      (univ : Finset F).erase (embed w (MatchingRectangleFloor.ExactThree.pq c).2))
    have hp : Legal p := by simp [Legal,p]
    change G.leaf (perm a w r) p=l at event
    constructor
    · refine ⟨perm a w r j, own_images G hp event answer, ?_⟩
      intro eq
      exact away ((perm a w r).injective ((omitted a w r).trans eq.symm))
    · refine ⟨embed w (MatchingRectangleFloor.ExactThree.pq c).2,?_,kept_ne _ _⟩
      intro bad
      exact (mem_erase.mp (restricted G hp event bad)).1 rfl
  exact (by decide : ∀ S : Finset F,
    (∀ w : F, (∃ b∈S,b≠w) ∧ (∃ b∉S,b≠w)) → S.card=2) (support G l) both

theorem single_full (π : Equiv.Perm F) (j : F) (h : Regular G j) :
    G.leaf π (single (π j))=G.main j (π j) := by
  have out : G.ans (G.leaf π (single (π j)))=j := π.injective (G.image_single π (π j))
  apply G.normal (legal_single _) out
  intro hx
  have two := h _ hx
  have sub := restricted G (legal_single (π j)) (show G.leaf π (single (π j))=G.leaf π (single (π j)) from rfl)
  have one := card_le_card sub
  change _ ≤ ({π j} : Finset F).card at one
  have absurdity : (2 : ℕ) ≤ 1 := by simpa only [card_singleton,two] using one
  exact (by decide : ¬ (2 : ℕ) ≤ 1) absurdity

theorem full {j w : F} (h : Regular G j) {q : Col 4}
    {ρ : Equiv.Perm F} (lg : Legal q) (occ : G.leaf ρ q=G.main j w)
    (π : Equiv.Perm F) (img : π j=w) : G.leaf π q=G.main j w := by
  have atw := single_full G π j h
  rw [img] at atw
  exact (G.rect π ρ (single w) q (legal_single _) lg (atw.trans occ.symm)).trans atw

theorem clash {a b w z : F} (ra : Regular G a) (rb : Regular G b) (ab : a≠b) (wz : w≠z)
    {q : Col 4} (lg : Legal q) {π σ : Equiv.Perm F}
    (one : G.leaf π q=G.main a w) (two : G.leaf σ q=G.main b z) : False := by
  obtain ⟨ρ,ia,ib⟩ := perm_two ab wz
  have collision := (full G ra lg one ρ ia).symm.trans (full G rb lg two ρ ib)
  exact ab ((G.ans_main a w).symm.trans ((congrArg G.ans collision).trans (G.ans_main b z)))

theorem spec_two (j : F) (u : (G.extra j).card=2) (reg : Regular G j) : ∃ p, Nonempty (Spec G j p) := by
  classical
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp u
  have ha : a∈G.extra j := by simp [eq]
  have hb : b∈G.extra j := by simp [eq]
  obtain ⟨p,orientation⟩ := MatchingRectangleFloor.FourProfiles.cover
    (support G a) (support G b) (reg _ ha) (reg _ hb)
  refine ⟨p,?_⟩
  rcases orientation with ⟨A,B⟩ | ⟨A,B⟩
  · exact ⟨⟨a,b,eq,A,B⟩⟩
  · exact ⟨⟨b,a,by simpa [Finset.pair_comm] using eq,A,B⟩⟩

theorem fits_pair {a b : F} (ra : Regular G a) (rb : Regular G b) (ab : a≠b)
    {pa pb : Profile} (sa : Spec G a pa) (sb : Spec G b pb) : compatible pa pb=true := by
  apply (fits _ _).mpr
  intro v w z ha hb
  by_contra wz
  obtain ⟨π,hπ⟩ := required_main G sa ab ha
  obtain ⟨σ,hσ⟩ := required_main G sb (Ne.symm ab) hb
  have board : pairCol b a v=pairCol a b v := by simp [pairCol,Finset.pair_comm]
  rw [board] at hσ
  exact clash G ra rb ab wz (legal_omit ab v) hπ hσ

theorem block {a b v w z : F} (ra : Regular G a) (rb : Regular G b) (ab : a≠b) (wz : w≠z)
    {pa pb : Profile} (sa : Spec G a pa) (sb : Spec G b pb)
    (noB : (maskB pa).testBit w.val=false) (demand : need pb v z=true)
    (π : Equiv.Perm F) (piA : π a=w) (piB : π b=v) :
    G.leaf π (pairCol a b v)=sa.left := by
  classical
  have out := (G.exits ab π).2
  rw [piB] at out
  have lg := legal_omit ab v
  obtain ⟨σ,hσ⟩ := required_main G sb (Ne.symm ab) demand
  have board : pairCol b a v=pairCol a b v := by simp [pairCol,Finset.pair_comm]
  rw [board] at hσ
  have ex : G.leaf π (pairCol a b v)∈G.extra a := by
    by_contra nn
    have main := G.normal lg out nn
    rw [piA] at main
    exact clash G ra rb ab wz lg main hσ
  rw [sa.labels,mem_insert,mem_singleton] at ex
  rcases ex with h | h
  · exact h
  · have present := own_images G lg h (h ▸ out)
    rw [piA] at present
    have table := sa.insideB w
    rw [noB] at table
    simp [present] at table

theorem two_two {a b : F} (ab : a ≠ b) (ra : Regular G a) (rb : Regular G b)
    (ca : (G.extra a).card=2) (cb : (G.extra b).card=2) : False := by
  classical
  obtain ⟨pa,⟨sa⟩⟩ := spec_two G a ca ra
  obtain ⟨pb,⟨sb⟩⟩ := spec_two G b cb rb
  have compat := fits_pair G ra rb ab sa sb
  obtain ⟨eq01,apart⟩ := (by decide : ∀ p q : Profile, compatible p q=true →
    p=q ∧ maskA p + maskB p=15 ∧ (maskA p &&& maskB p)=0) pa pb compat
  have good : sameSplit pa pa pa pa=true := by
    apply decide_eq_true
    exact ⟨rfl,rfl,rfl,apart⟩
  obtain ⟨w,v,z,wv,wz,vz,left,forceV,forceZ⟩ :=
    (by decide : ∀ p : Profile, sameSplit p p p p=true →
      ∃ w v z : F, w≠v ∧ w≠z ∧ v≠z ∧ (maskB p).testBit w.val=false ∧
        need p v z=true ∧ need p z v=true) pa good
  obtain ⟨π,πa,πb⟩ := perm_two ab wv
  obtain ⟨σ,σa,σb⟩ := perm_two ab wz
  rw [eq01] at forceV forceZ
  have x := block G ra rb ab wz sa sb left forceV π πa πb
  have y := block G ra rb ab wv sa sb left forceZ σ σa σb
  have crossed := G.rect π σ _ _ (legal_omit ab v) (legal_omit ab z) (x.trans y.symm)
  obtain ⟨ρ,hρ⟩ := required_main G sb (Ne.symm ab) forceZ
  have board : pairCol b a z=pairCol a b z := by simp [pairCol,Finset.pair_comm]
  rw [board] at hρ
  have atZ := full G rb (legal_omit ab z) hρ π πb
  have atV := (G.exits ab π).2
  rw [πb] at atV
  have atZ' := G.ans_main b v
  rw [←atZ,crossed,atV] at atZ'
  exact ab atZ'

def M : Fin 6 → Finset F := ![{0,1},{0,2},{1,2},{0,3},{1,3},{2,3}]
abbrev NeedM (A : Finset (Fin 6)) (v w : F) := w ≠ v ∧ ∀ i ∈ A, w ∈ M i → v ∈ M i

theorem menu (j : F) (reg : Regular G j) :
    ∃ A : Finset (Fin 6), A.card ≤ (G.extra j).card ∧
      ∀ l ∈ G.extra j, ∃ i ∈ A, M i = support G l := by
  classical
  have rep (l : {l // l∈G.extra j}) : ∃ i : Fin 6, M i = support G l.val :=
    (by decide : ∀ S : Finset F, S.card=2 → ∃ i : Fin 6, M i=S)
      _ (reg _ l.property)
  let f := fun l => (rep l).choose
  refine ⟨univ.image f, ?_, ?_⟩
  · simpa using (card_image_le (s:=univ) (f:=f))
  · intro l hl
    let x : {l // l∈G.extra j} := ⟨l,hl⟩
    exact ⟨f x,mem_image.mpr ⟨x,mem_univ _,rfl⟩,(rep x).choose_spec⟩

theorem needed {a b v w : F} (ab : a≠b) {A : Finset (Fin 6)}
    (reps : ∀ l ∈ G.extra a, ∃ i∈A,M i=support G l) (force : NeedM A v w) :
    ∃ π, G.leaf π (pairCol a b v)=G.main a w := by
  classical
  obtain ⟨π,ia,ib⟩ := perm_two ab force.1
  have out := (G.exits ab π).2
  rw [ib] at out
  have lg := legal_omit ab v
  refine ⟨π,?_⟩
  rw [←ia]
  apply G.normal lg out
  intro extra
  obtain ⟨i,hm,hs⟩ := reps _ extra
  have inside := own_images G lg (l:=G.leaf π (pairCol a b v)) rfl out
  rw [ia] at inside
  have bad := force.2 i hm (hs.symm ▸ inside)
  rw [hs] at bad
  exact (mem_erase.mp (restricted G lg rfl bad)).1 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem clash13 :
    ∀ A : Finset (Fin 6), A.card ≤ 1 →
    ∀ B : Finset (Fin 6), B.card ≤ 3 →
      ∃ v w z : F, w ≠ z ∧ NeedM A v w ∧ NeedM B v z := by decide

theorem one_three {a b : F} (ab : a ≠ b) (ra : Regular G a) (rb : Regular G b)
    (ca : (G.extra a).card≤1) (cb : (G.extra b).card≤3) : False := by
  obtain ⟨A,sizeA,repA⟩ := menu G a ra
  obtain ⟨B,sizeB,repB⟩ := menu G b rb
  obtain ⟨v,w,z,ne,left,right⟩ := clash13 A (sizeA.trans ca) B (sizeB.trans cb)
  obtain ⟨π,hπ⟩ := needed G ab repA left
  obtain ⟨σ,hσ⟩ := needed G (Ne.symm ab) repB right
  have board : pairCol b a v = pairCol a b v := by simp [pairCol,Finset.pair_comm]
  rw [board] at hσ
  exact clash G ra rb ab ne (legal_omit ab v) hπ hσ

theorem smallPair :
    ∀ x y z : Fin 7, x.val+y.val+z.val ≤ 6 →
    ∃ i j : Fin 3, i ≠ j ∧
      ((![x,y,z] i).val ≤ 1 ∧ (![x,y,z] j).val ≤ 3 ∨
       (![x,y,z] i).val=2 ∧ (![x,y,z] j).val=2) := by decide

theorem strict_triple (a : F) : 7 ≤ ∑ i, (G.extra (embed a i)).card := by
  classical
  by_contra! tight
  let f (i : Fin 3) := (G.extra (embed a i)).card
  have cap : (∑ i, f i) ≤ 6 := by change (∑ i, (G.extra (embed a i)).card) ≤ 6; omega
  have sum3 : f 0 + f 1 + f 2 ≤ 6 := by simpa [Fin.sum_univ_succ, Nat.add_assoc] using cap
  let x : Fin 7 := ⟨f 0,by omega⟩
  let y : Fin 7 := ⟨f 1,by omega⟩
  let z : Fin 7 := ⟨f 2,by omega⟩
  have lut (i : Fin 3) : (![x,y,z] i).val=f i := by fin_cases i <;> rfl
  obtain ⟨i,j,ne,alts⟩ := smallPair x y z sum3
  rw [lut i,lut j] at alts
  have ri := read_all G a cap (Ne.symm (kept_ne a i))
  have rj := read_all G a cap (Ne.symm (kept_ne a j))
  have ij : embed a i ≠ embed a j := fun h => ne ((embed a).injective h)
  rcases alts with ⟨ci,cj⟩ | ⟨ci,cj⟩
  · exact one_three G ij ri rj ci cj
  · exact two_two G ij ri rj ci cj

theorem lower26 (G : Game 4 L) : 26 ≤ Fintype.card L := by
  classical
  let f := fun j : F => (G.extra j).card
  have triples (a : F) : 7 ≤ ∑ i, f (embed a i) := strict_triple G a
  have h0 := triples 0
  have h1 := triples 1
  have h2 := triples 2
  have h3 := triples 3
  have part := Finset.card_eq_sum_card_fiberwise (f := G.ans) (s := (univ : Finset L))
    (t := (univ : Finset F)) (fun l _ => mem_univ (G.ans l))
  have count : Fintype.card L = 16 + ∑ j : F, f j := by
    change (univ : Finset L).card = _
    rw [part]
    change (∑ j : F, (G.fiber j).card) = _
    simp only [f, G.fiber_card, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] <;> norm_num
  simp [Fin.sum_univ_succ,embed,keep] at h0 h1 h2 h3 count
  omega
end MatchingRectangleFloor.PairProfiles.Game.FourBoard.Local

namespace MatchingRectangleFloor.PairProfiles.Game
open Finset
theorem scale_tight {m : ℕ} {L : Type} [Fintype L] [DecidableEq L] (G : Game m L)
    (hm : 4 ≤ m) : m * m + (3 * m - 2) ≤ Fintype.card L := by
  classical
  have localFloor (e : Fin 4 ↪ Fin m) : 10 ≤ ∑ i, (G.extra (e i)).card := by
    obtain ⟨T,H,bound⟩ := heredity G e 0
    have low : 26 ≤ T.card := by simpa using FourBoard.Local.lower26 H
    omega
  have global := MatchingRectangleFloor.SampleAverage.sharp (k:=4) (B:=10) (q:=3)
    (fun j => (G.extra j).card) hm (by decide) localFloor
  have part := Finset.card_eq_sum_card_fiberwise (f := G.ans) (s := (univ : Finset L))
    (t := (univ : Finset (V m))) (fun l _ => mem_univ (G.ans l))
  have count : Fintype.card L = m * m + ∑ j : V m, (G.extra j).card := by
    change (univ : Finset L).card = _
    rw [part]
    change (∑ j : V m, (G.fiber j).card) = _
    simp only [G.fiber_card, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [count]
  apply Nat.add_le_add_left
  change 10 + (m - 4) * 3 ≤ ∑ j : V m, (G.extra j).card at global
  omega
end MatchingRectangleFloor.PairProfiles.Game
