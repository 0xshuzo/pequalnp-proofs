import PEqualNP.Defs
namespace MissingAxes
open PEqualNP.ProofComplexity
abbrev V := Fin 4 × Fin 3

def idx (v : V) : Nat := 3 * v.1.val + v.2.val
def assignment (a : Nat) (v : V) : Bool := a.testBit (idx v)
def formMask (S : Finset V) : Nat := S.fold (· ^^^ ·) 0 (fun v => 2 ^ idx v)

theorem idx_lt (v : V) : idx v < 12 := by
  have h₁ := v.1.isLt
  have h₂ := v.2.isLt
  unfold idx
  omega

theorem idx_inj : Function.Injective idx := by
  intro v w h
  have hv := v.2.isLt
  have hw := w.2.isLt
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mask_insert (S : Finset V) {v : V} (h : v ∉ S) :
    formMask (insert v S) = 2 ^ idx v ^^^ formMask S := by
  simp [formMask, Finset.fold_insert h]

theorem mask_lt (S : Finset V) : formMask S < 4096 := by
  change formMask S < 2 ^ 12
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert v S h ih =>
    rw [mask_insert S h]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) (idx_lt v)) ih

theorem bit_mask (S : Finset V) (v : V) :
    (formMask S).testBit (idx v) = decide (v ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert w S h ih =>
    rw [mask_insert S h, Nat.testBit_xor, Nat.testBit_two_pow, ih]
    by_cases hw : v = w
    · subst w
      simp [h]
    · have hidx : idx w ≠ idx v := fun e => hw (idx_inj e.symm)
      simp [hidx, hw]


open Finset
def board (m : ℕ) : Finset V := univ.filter (fun v => m.testBit (idx v) = true)
theorem board_mask (S : Finset V) : board (formMask S)=S := by ext v; simp [board,bit_mask]
def supports : Array Nat := #[7,56,448,3584,9,65,72,513,520,576,18,130,144,1026,1040,1152,36,260,288,2052,2080,2304]
def raw (t : Fin 22) : Finset V := board supports[t.val]!
def touched (S : Finset V) := univ.filter (fun t : Fin 22 => ¬Disjoint S (raw t))

def size (a : Nat) := ((List.range 12).filter (fun v => a.testBit v)).length
def tags (a : Nat) := (supports.toList.filter (fun m => (a &&& m) != 0)).length
def check (a : Nat) := decide (size a ≤ 4 ∨ 13 ≤ tags a)
private theorem p0 : ∀ r : Fin 64, check (0*64+r.val)=true := by decide +kernel
private theorem p1 : ∀ r : Fin 64, check (1*64+r.val)=true := by decide +kernel
private theorem p2 : ∀ r : Fin 64, check (2*64+r.val)=true := by decide +kernel
private theorem p3 : ∀ r : Fin 64, check (3*64+r.val)=true := by decide +kernel
private theorem p4 : ∀ r : Fin 64, check (4*64+r.val)=true := by decide +kernel
private theorem p5 : ∀ r : Fin 64, check (5*64+r.val)=true := by decide +kernel
private theorem p6 : ∀ r : Fin 64, check (6*64+r.val)=true := by decide +kernel
private theorem p7 : ∀ r : Fin 64, check (7*64+r.val)=true := by decide +kernel
private theorem p8 : ∀ r : Fin 64, check (8*64+r.val)=true := by decide +kernel
private theorem p9 : ∀ r : Fin 64, check (9*64+r.val)=true := by decide +kernel
private theorem p10 : ∀ r : Fin 64, check (10*64+r.val)=true := by decide +kernel
private theorem p11 : ∀ r : Fin 64, check (11*64+r.val)=true := by decide +kernel
private theorem p12 : ∀ r : Fin 64, check (12*64+r.val)=true := by decide +kernel
private theorem p13 : ∀ r : Fin 64, check (13*64+r.val)=true := by decide +kernel
private theorem p14 : ∀ r : Fin 64, check (14*64+r.val)=true := by decide +kernel
private theorem p15 : ∀ r : Fin 64, check (15*64+r.val)=true := by decide +kernel
private theorem p16 : ∀ r : Fin 64, check (16*64+r.val)=true := by decide +kernel
private theorem p17 : ∀ r : Fin 64, check (17*64+r.val)=true := by decide +kernel
private theorem p18 : ∀ r : Fin 64, check (18*64+r.val)=true := by decide +kernel
private theorem p19 : ∀ r : Fin 64, check (19*64+r.val)=true := by decide +kernel
private theorem p20 : ∀ r : Fin 64, check (20*64+r.val)=true := by decide +kernel
private theorem p21 : ∀ r : Fin 64, check (21*64+r.val)=true := by decide +kernel
private theorem p22 : ∀ r : Fin 64, check (22*64+r.val)=true := by decide +kernel
private theorem p23 : ∀ r : Fin 64, check (23*64+r.val)=true := by decide +kernel
private theorem p24 : ∀ r : Fin 64, check (24*64+r.val)=true := by decide +kernel
private theorem p25 : ∀ r : Fin 64, check (25*64+r.val)=true := by decide +kernel
private theorem p26 : ∀ r : Fin 64, check (26*64+r.val)=true := by decide +kernel
private theorem p27 : ∀ r : Fin 64, check (27*64+r.val)=true := by decide +kernel
private theorem p28 : ∀ r : Fin 64, check (28*64+r.val)=true := by decide +kernel
private theorem p29 : ∀ r : Fin 64, check (29*64+r.val)=true := by decide +kernel
private theorem p30 : ∀ r : Fin 64, check (30*64+r.val)=true := by decide +kernel
private theorem p31 : ∀ r : Fin 64, check (31*64+r.val)=true := by decide +kernel
private theorem p32 : ∀ r : Fin 64, check (32*64+r.val)=true := by decide +kernel
private theorem p33 : ∀ r : Fin 64, check (33*64+r.val)=true := by decide +kernel
private theorem p34 : ∀ r : Fin 64, check (34*64+r.val)=true := by decide +kernel
private theorem p35 : ∀ r : Fin 64, check (35*64+r.val)=true := by decide +kernel
private theorem p36 : ∀ r : Fin 64, check (36*64+r.val)=true := by decide +kernel
private theorem p37 : ∀ r : Fin 64, check (37*64+r.val)=true := by decide +kernel
private theorem p38 : ∀ r : Fin 64, check (38*64+r.val)=true := by decide +kernel
private theorem p39 : ∀ r : Fin 64, check (39*64+r.val)=true := by decide +kernel
private theorem p40 : ∀ r : Fin 64, check (40*64+r.val)=true := by decide +kernel
private theorem p41 : ∀ r : Fin 64, check (41*64+r.val)=true := by decide +kernel
private theorem p42 : ∀ r : Fin 64, check (42*64+r.val)=true := by decide +kernel
private theorem p43 : ∀ r : Fin 64, check (43*64+r.val)=true := by decide +kernel
private theorem p44 : ∀ r : Fin 64, check (44*64+r.val)=true := by decide +kernel
private theorem p45 : ∀ r : Fin 64, check (45*64+r.val)=true := by decide +kernel
private theorem p46 : ∀ r : Fin 64, check (46*64+r.val)=true := by decide +kernel
private theorem p47 : ∀ r : Fin 64, check (47*64+r.val)=true := by decide +kernel
private theorem p48 : ∀ r : Fin 64, check (48*64+r.val)=true := by decide +kernel
private theorem p49 : ∀ r : Fin 64, check (49*64+r.val)=true := by decide +kernel
private theorem p50 : ∀ r : Fin 64, check (50*64+r.val)=true := by decide +kernel
private theorem p51 : ∀ r : Fin 64, check (51*64+r.val)=true := by decide +kernel
private theorem p52 : ∀ r : Fin 64, check (52*64+r.val)=true := by decide +kernel
private theorem p53 : ∀ r : Fin 64, check (53*64+r.val)=true := by decide +kernel
private theorem p54 : ∀ r : Fin 64, check (54*64+r.val)=true := by decide +kernel
private theorem p55 : ∀ r : Fin 64, check (55*64+r.val)=true := by decide +kernel
private theorem p56 : ∀ r : Fin 64, check (56*64+r.val)=true := by decide +kernel
private theorem p57 : ∀ r : Fin 64, check (57*64+r.val)=true := by decide +kernel
private theorem p58 : ∀ r : Fin 64, check (58*64+r.val)=true := by decide +kernel
private theorem p59 : ∀ r : Fin 64, check (59*64+r.val)=true := by decide +kernel
private theorem p60 : ∀ r : Fin 64, check (60*64+r.val)=true := by decide +kernel
private theorem p61 : ∀ r : Fin 64, check (61*64+r.val)=true := by decide +kernel
private theorem p62 : ∀ r : Fin 64, check (62*64+r.val)=true := by decide +kernel
private theorem p63 : ∀ r : Fin 64, check (63*64+r.val)=true := by decide +kernel
theorem table (a : Fin 4096) : check a.val=true := by
  let q : Fin 64 := ⟨a.val/64,by omega⟩
  let r : Fin 64 := ⟨a.val%64,by omega⟩
  have eq : a.val=q.val*64+r.val := by dsimp [q,r]; omega
  rw [eq]
  revert r
  fin_cases q <;> first
  | exact p0
  | exact p1
  | exact p2
  | exact p3
  | exact p4
  | exact p5
  | exact p6
  | exact p7
  | exact p8
  | exact p9
  | exact p10
  | exact p11
  | exact p12
  | exact p13
  | exact p14
  | exact p15
  | exact p16
  | exact p17
  | exact p18
  | exact p19
  | exact p20
  | exact p21
  | exact p22
  | exact p23
  | exact p24
  | exact p25
  | exact p26
  | exact p27
  | exact p28
  | exact p29
  | exact p30
  | exact p31
  | exact p32
  | exact p33
  | exact p34
  | exact p35
  | exact p36
  | exact p37
  | exact p38
  | exact p39
  | exact p40
  | exact p41
  | exact p42
  | exact p43
  | exact p44
  | exact p45
  | exact p46
  | exact p47
  | exact p48
  | exact p49
  | exact p50
  | exact p51
  | exact p52
  | exact p53
  | exact p54
  | exact p55
  | exact p56
  | exact p57
  | exact p58
  | exact p59
  | exact p60
  | exact p61
  | exact p62
  | exact p63

/-- 43 is the two-parent tree price for 22 raw sources.  With at least five raw
axes omitted, even buying just one weakened initial output per affected raw
source takes the translation-and-connection price strictly above 55. -/
theorem five (a : Fin 4096) (many : 5 ≤ size a.val) : 56 ≤ 43+tags a.val := by
  have h := table a
  unfold check at h
  have b := of_decide_eq_true h
  omega
end MissingAxes
