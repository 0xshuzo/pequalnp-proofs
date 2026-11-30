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



end PEqualNP.Outside.L_meta_7870.Balanced
namespace PEqualNP.Outside.L_meta_7870.Mass
abbrev V := Fin 26
def lit (u : V) : Finset Balanced.E := Finset.univ.filter fun m => Balanced.dm m u
set_option maxRecDepth 8000 in
theorem col12 : ∀u:V,(lit u).card=12 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem pair20 : ∀u v:V,u≠v → 20≤(lit u ∪ lit v).card := by decide +kernel

theorem mass (f : Finset V) (k : f.card≤2) :
    10*f.card ≤ (f.biUnion lit).card := by
  classical
  rcases Nat.eq_zero_or_pos f.card with z|p
  · simp [z]
  by_cases one : f.card=1
  · obtain ⟨z,rfl⟩:=Finset.card_eq_one.mp one
    simp [col12]
  have two : f.card=2 := by omega
  obtain ⟨u,v,ne,rfl⟩:=Finset.card_eq_two.mp two
  have bound:=pair20 u v ne
  simpa [Finset.biUnion_insert,ne] using (show 10*({u,v}:Finset V).card ≤ (lit u ∪ lit v).card by simpa [ne] using bound)

theorem ports (O A : Finset ℕ) (F : ℕ → Finset V) (live : ℕ → Finset Balanced.E)
    (k : ∀i,(F i).card≤2)
    (cov : 25 ≤ ((O.biUnion F) ∪ (A.biUnion F)).card)
    (wires : ∀i∈O, (F i).biUnion lit ⊆ live i)
    (budget : (∑ i ∈ O,(live i).card) + 936 ≤ 52 * O.card) :
    1186 ≤ 52*O.card+20*A.card := by
  classical
  have oc : 10*(O.biUnion F).card ≤ ∑ i ∈ O,(live i).card := by
    calc 10*(O.biUnion F).card ≤ 10*∑i∈O,(F i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
         _ = ∑i∈O,10*(F i).card := Finset.mul_sum ..
         _ ≤ _ := Finset.sum_le_sum (fun i hi => (mass (F i) (k i)).trans (Finset.card_le_card (wires i hi)))
  have ac := Finset.card_biUnion_le_card_mul A F 2 (fun i _=>k i)
  have cc := Finset.card_union_le (O.biUnion F) (A.biUnion F)
  omega

end PEqualNP.Outside.L_meta_7870.Mass
