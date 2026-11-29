import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_7870.Balanced
abbrev V := Fin 13
abbrev W := Fin 26
abbrev pt (p : V) : W := Fin.castAdd 13 p
abbrev ln (l : V) : W := Fin.natAdd 13 l
def offs : Finset V := {0,1,3,9}
def Inc (p l : V) : Prop := ∃ a ∈ offs, p = l+a
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def Avoid (S : Finset V) (l : V) := ∀ p ∈ S, ¬ Inc p l
instance (S : Finset V) (l : V) : Decidable (Avoid S l) := by unfold Avoid; infer_instance
def Closed (S : Finset V) := ∀ p ∉ S, ∃ l, Avoid S l ∧ Inc p l
def frame (S : Finset V) (i : W) : Bool :=
  decide ((∃ p ∈ S, i=pt p) ∨ ∃ l, i=ln l ∧ Avoid S l)
def pos (p l : V) (i : W) : Bool := decide (i=pt p ∨ i=ln l)
theorem parts : ∀ i : W, (∃ p, i=pt p) ∨ ∃ l, i=ln l := by decide
theorem disj : ∀ p l : V, pt p ≠ ln l := by decide
theorem pp : ∀ p q : V, pt p=pt q → p=q := by decide
theorem ll : ∀ p q : V, ln p=ln q → p=q := by decide

theorem frame_pt (S : Finset V) (p : V) : frame S (pt p)=true ↔ p∈S := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,e⟩|⟨l,e,_⟩)
    · exact (pp _ _ e) ▸ hq
    · exact (disj _ _ e).elim
  · exact fun h => Or.inl ⟨p,h,rfl⟩
theorem frame_ln (S : Finset V) (l : V) : frame S (ln l)=true ↔ Avoid S l := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨p,_,e⟩|⟨k,e,h⟩)
    · exact (disj _ _ e.symm).elim
    · exact (ll _ _ e) ▸ h
  · exact fun h => Or.inr ⟨l,rfl,h⟩

def Kind (u : Finset V) := Closed u ∧ ((∃ l, ∀ x∈u, Inc x l) ∨ ∃ p, ∀ l, Avoid u l → Inc p l)
instance (u : Finset V) : Decidable (Kind u) := by unfold Kind Closed; infer_instance

abbrev E := Fin 52
abbrev X := W → Bool
abbrev pidx (e : E) : Fin 13 := Fin.ofNat 13 (e.val % 13 + ([0,1,3,9] : List ℕ).getD (e.val / 13) 0)
abbrev lidx (e : E) : Fin 13 := Fin.ofNat 13 e.val
abbrev lv (e : E) : W := Fin.castAdd 13 (pidx e)
abbrev rv (e : E) : W := Fin.natAdd 13 (lidx e)
def ep (e : E) : X := fun v => decide (v = lv e ∨ v = rv e)
def dm (m : E) : X := fun v => ([42074634,17056265,1147395,6815755,17048596,34112530,2294790,13631510,34097192,1124388,4589580,27263020,1093712,2248776,9179160,54526040,2179233,4489361,18350129,41951408,4358466,8978722,36700258,16802144,8716932,17957444,6299844,33604288,17433864,35914888,12599688,107904,34867728,4729104,25199376,215808,2634784,9458208,50398752,431616,5261377,18908225,33696832,855041,10522754,37816450,292992,1710082,21037317,8532228,577793,3411973] : List ℕ).getD m.val 0 |>.testBit v.val
def flipped (x : X) (v : W) : X := fun j => x j || decide (j = v)
def pts (m : E) : Finset (Fin 13) := Finset.univ.filter fun p => dm m (Fin.castAdd 13 p)

def white (m : E) := (Finset.univ.filter fun i : W => dm m i=false).image (some : W → Option W)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem rows : ∀ m : E, Kind (pts m) ∧ frame (pts m) = dm m := by decide +kernel
set_option maxRecDepth 16000 in
theorem flags : ∀ e : E, Inc (pidx e) (lidx e) := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem boundary : ∀ m : E, ∀ v : W, dm m v = false → ∃ e : E,
    flipped (dm m) v (lv e) = true ∧ flipped (dm m) v (rv e) = true := by decide +kernel



def cross (m n : E) := 24 ≤ (white m ∪ white n).card ∧ (white m ∩ white n).Nonempty
instance (m n : E) : Decidable (cross m n) := by unfold cross; infer_instance
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h0 : ∀ n : E, (0 : E)≠n → cross 0 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h1 : ∀ n : E, (1 : E)≠n → cross 1 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h2 : ∀ n : E, (2 : E)≠n → cross 2 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h3 : ∀ n : E, (3 : E)≠n → cross 3 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h4 : ∀ n : E, (4 : E)≠n → cross 4 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h5 : ∀ n : E, (5 : E)≠n → cross 5 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h6 : ∀ n : E, (6 : E)≠n → cross 6 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h7 : ∀ n : E, (7 : E)≠n → cross 7 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h8 : ∀ n : E, (8 : E)≠n → cross 8 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h9 : ∀ n : E, (9 : E)≠n → cross 9 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h10 : ∀ n : E, (10 : E)≠n → cross 10 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h11 : ∀ n : E, (11 : E)≠n → cross 11 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h12 : ∀ n : E, (12 : E)≠n → cross 12 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h13 : ∀ n : E, (13 : E)≠n → cross 13 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h14 : ∀ n : E, (14 : E)≠n → cross 14 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h15 : ∀ n : E, (15 : E)≠n → cross 15 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h16 : ∀ n : E, (16 : E)≠n → cross 16 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h17 : ∀ n : E, (17 : E)≠n → cross 17 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h18 : ∀ n : E, (18 : E)≠n → cross 18 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h19 : ∀ n : E, (19 : E)≠n → cross 19 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h20 : ∀ n : E, (20 : E)≠n → cross 20 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h21 : ∀ n : E, (21 : E)≠n → cross 21 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h22 : ∀ n : E, (22 : E)≠n → cross 22 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h23 : ∀ n : E, (23 : E)≠n → cross 23 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h24 : ∀ n : E, (24 : E)≠n → cross 24 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h25 : ∀ n : E, (25 : E)≠n → cross 25 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h26 : ∀ n : E, (26 : E)≠n → cross 26 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h27 : ∀ n : E, (27 : E)≠n → cross 27 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h28 : ∀ n : E, (28 : E)≠n → cross 28 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h29 : ∀ n : E, (29 : E)≠n → cross 29 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h30 : ∀ n : E, (30 : E)≠n → cross 30 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h31 : ∀ n : E, (31 : E)≠n → cross 31 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h32 : ∀ n : E, (32 : E)≠n → cross 32 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h33 : ∀ n : E, (33 : E)≠n → cross 33 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h34 : ∀ n : E, (34 : E)≠n → cross 34 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h35 : ∀ n : E, (35 : E)≠n → cross 35 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h36 : ∀ n : E, (36 : E)≠n → cross 36 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h37 : ∀ n : E, (37 : E)≠n → cross 37 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h38 : ∀ n : E, (38 : E)≠n → cross 38 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h39 : ∀ n : E, (39 : E)≠n → cross 39 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h40 : ∀ n : E, (40 : E)≠n → cross 40 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h41 : ∀ n : E, (41 : E)≠n → cross 41 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h42 : ∀ n : E, (42 : E)≠n → cross 42 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h43 : ∀ n : E, (43 : E)≠n → cross 43 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h44 : ∀ n : E, (44 : E)≠n → cross 44 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h45 : ∀ n : E, (45 : E)≠n → cross 45 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h46 : ∀ n : E, (46 : E)≠n → cross 46 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h47 : ∀ n : E, (47 : E)≠n → cross 47 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h48 : ∀ n : E, (48 : E)≠n → cross 48 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h49 : ∀ n : E, (49 : E)≠n → cross 49 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h50 : ∀ n : E, (50 : E)≠n → cross 50 n := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem h51 : ∀ n : E, (51 : E)≠n → cross 51 n := by decide +kernel
theorem separate : ∀ m n : E, m≠n → cross m n := by
  intro m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
end PEqualNP.Outside.L_meta_7870.Balanced
