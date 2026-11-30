import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.ThreeGrids
abbrev I := Fin 5
def inc (a b : Nat) : Bool := (a &&& b)==a
def forced (a b : I → Nat) (c : Nat) (i j : I) : Bool := inc c (a i ||| b j)
def safe (a b : I → Nat) (c : Nat) (i j : I) : Bool :=
  let s := a i ||| b j ||| c
  (List.finRange 5).all fun u => (u==i || !(inc (a u) s)) && (u==j || !(inc (b u) s))
def NoFit (a b : I → Nat) (c : Nat) : Prop :=
  (∃ i, ∀ j,safe a b c i j=false) ∨ (∃ j,∀ i,safe a b c i j=false) ∨
  (∃ i j k, j≠k ∧ forced a b c i j=true ∧ forced a b c i k=true) ∨
  (∃ i j k, i≠k ∧ forced a b c i j=true ∧ forced a b c k j=true)
instance (a b : I → Nat) (c : Nat) : Decidable (NoFit a b c) := by unfold NoFit; infer_instance
structure Fits (a b : I → Nat) (c : Nat) (p : I ≃ I) : Prop where
  inner : ∀ i,safe a b c i (p i)=true
  outer : ∀ i j,forced a b c i j=true → p i=j
theorem excluded {a b : I → Nat} {c : Nat} {p : I ≃ I} (h : NoFit a b c) (fit : Fits a b c p) : False := by
  rcases h with ⟨i,none⟩|⟨j,none⟩|⟨i,j,k,ne,l,r⟩|⟨i,j,k,ne,l,r⟩
  · have := none (p i)
    have := fit.inner i
    simp_all
  · obtain ⟨i,rfl⟩ := p.surjective j
    have := none i
    have := fit.inner i
    simp_all
  · exact ne ((fit.outer _ _ l).symm.trans (fit.outer _ _ r))
  · exact ne (p.injective ((fit.outer _ _ l).trans (fit.outer _ _ r).symm))
def left (z : Fin 3) : I → Nat := fun i =>
  (if z.val=0 then [3,5,6,9,10] else [3,37,38,73,74]).getD i.val 0
def right (z : Fin 3) : I → Nat := fun i =>
  (if z.val=0 then [48,80,96,144,192] else if z.val=1 then [28,112,140,144,224]
   else [56,84,140,144,224]).getD i.val 0
set_option maxRecDepth 16384
set_option maxHeartbeats 0
private theorem row0_0 : ∀ k : Fin 32, NoFit (left 0) (right 0) (0+k.val) := by decide +kernel
private theorem row0_1 : ∀ k : Fin 32, NoFit (left 0) (right 0) (32+k.val) := by decide +kernel
private theorem row0_2 : ∀ k : Fin 32, NoFit (left 0) (right 0) (64+k.val) := by decide +kernel
private theorem row0_3 : ∀ k : Fin 32, NoFit (left 0) (right 0) (96+k.val) := by decide +kernel
private theorem row0_4 : ∀ k : Fin 32, NoFit (left 0) (right 0) (128+k.val) := by decide +kernel
private theorem row0_5 : ∀ k : Fin 32, NoFit (left 0) (right 0) (160+k.val) := by decide +kernel
private theorem row0_6 : ∀ k : Fin 32, NoFit (left 0) (right 0) (192+k.val) := by decide +kernel
private theorem row0_7 : ∀ k : Fin 32, NoFit (left 0) (right 0) (224+k.val) := by decide +kernel
theorem reject0 (c : Fin 256) : NoFit (left 0) (right 0) c.val := by
  by_cases h0 : c.val<32
  · have t:=row0_0 ⟨c.val-0,by omega⟩; simpa only [show 0+(c.val-0)=c.val by omega] using t
  by_cases h1 : c.val<64
  · have t:=row0_1 ⟨c.val-32,by omega⟩; simpa only [show 32+(c.val-32)=c.val by omega] using t
  by_cases h2 : c.val<96
  · have t:=row0_2 ⟨c.val-64,by omega⟩; simpa only [show 64+(c.val-64)=c.val by omega] using t
  by_cases h3 : c.val<128
  · have t:=row0_3 ⟨c.val-96,by omega⟩; simpa only [show 96+(c.val-96)=c.val by omega] using t
  by_cases h4 : c.val<160
  · have t:=row0_4 ⟨c.val-128,by omega⟩; simpa only [show 128+(c.val-128)=c.val by omega] using t
  by_cases h5 : c.val<192
  · have t:=row0_5 ⟨c.val-160,by omega⟩; simpa only [show 160+(c.val-160)=c.val by omega] using t
  by_cases h6 : c.val<224
  · have t:=row0_6 ⟨c.val-192,by omega⟩; simpa only [show 192+(c.val-192)=c.val by omega] using t
  have t:=row0_7 ⟨c.val-224,by omega⟩; simpa only [show 224+(c.val-224)=c.val by omega] using t
private theorem row1_0 : ∀ k : Fin 32, NoFit (left 1) (right 1) (0+k.val) := by decide +kernel
private theorem row1_1 : ∀ k : Fin 32, NoFit (left 1) (right 1) (32+k.val) := by decide +kernel
private theorem row1_2 : ∀ k : Fin 32, NoFit (left 1) (right 1) (64+k.val) := by decide +kernel
private theorem row1_3 : ∀ k : Fin 32, NoFit (left 1) (right 1) (96+k.val) := by decide +kernel
private theorem row1_4 : ∀ k : Fin 32, NoFit (left 1) (right 1) (128+k.val) := by decide +kernel
private theorem row1_5 : ∀ k : Fin 32, NoFit (left 1) (right 1) (160+k.val) := by decide +kernel
private theorem row1_6 : ∀ k : Fin 32, NoFit (left 1) (right 1) (192+k.val) := by decide +kernel
private theorem row1_7 : ∀ k : Fin 32, NoFit (left 1) (right 1) (224+k.val) := by decide +kernel
theorem reject1 (c : Fin 256) : NoFit (left 1) (right 1) c.val := by
  by_cases h0 : c.val<32
  · have t:=row1_0 ⟨c.val-0,by omega⟩; simpa only [show 0+(c.val-0)=c.val by omega] using t
  by_cases h1 : c.val<64
  · have t:=row1_1 ⟨c.val-32,by omega⟩; simpa only [show 32+(c.val-32)=c.val by omega] using t
  by_cases h2 : c.val<96
  · have t:=row1_2 ⟨c.val-64,by omega⟩; simpa only [show 64+(c.val-64)=c.val by omega] using t
  by_cases h3 : c.val<128
  · have t:=row1_3 ⟨c.val-96,by omega⟩; simpa only [show 96+(c.val-96)=c.val by omega] using t
  by_cases h4 : c.val<160
  · have t:=row1_4 ⟨c.val-128,by omega⟩; simpa only [show 128+(c.val-128)=c.val by omega] using t
  by_cases h5 : c.val<192
  · have t:=row1_5 ⟨c.val-160,by omega⟩; simpa only [show 160+(c.val-160)=c.val by omega] using t
  by_cases h6 : c.val<224
  · have t:=row1_6 ⟨c.val-192,by omega⟩; simpa only [show 192+(c.val-192)=c.val by omega] using t
  have t:=row1_7 ⟨c.val-224,by omega⟩; simpa only [show 224+(c.val-224)=c.val by omega] using t
private theorem row2_0 : ∀ k : Fin 32, NoFit (left 2) (right 2) (0+k.val) := by decide +kernel
private theorem row2_1 : ∀ k : Fin 32, NoFit (left 2) (right 2) (32+k.val) := by decide +kernel
private theorem row2_2 : ∀ k : Fin 32, NoFit (left 2) (right 2) (64+k.val) := by decide +kernel
private theorem row2_3 : ∀ k : Fin 32, NoFit (left 2) (right 2) (96+k.val) := by decide +kernel
private theorem row2_4 : ∀ k : Fin 32, NoFit (left 2) (right 2) (128+k.val) := by decide +kernel
private theorem row2_5 : ∀ k : Fin 32, NoFit (left 2) (right 2) (160+k.val) := by decide +kernel
private theorem row2_6 : ∀ k : Fin 32, NoFit (left 2) (right 2) (192+k.val) := by decide +kernel
private theorem row2_7 : ∀ k : Fin 32, NoFit (left 2) (right 2) (224+k.val) := by decide +kernel
theorem reject2 (c : Fin 256) : NoFit (left 2) (right 2) c.val := by
  by_cases h0 : c.val<32
  · have t:=row2_0 ⟨c.val-0,by omega⟩; simpa only [show 0+(c.val-0)=c.val by omega] using t
  by_cases h1 : c.val<64
  · have t:=row2_1 ⟨c.val-32,by omega⟩; simpa only [show 32+(c.val-32)=c.val by omega] using t
  by_cases h2 : c.val<96
  · have t:=row2_2 ⟨c.val-64,by omega⟩; simpa only [show 64+(c.val-64)=c.val by omega] using t
  by_cases h3 : c.val<128
  · have t:=row2_3 ⟨c.val-96,by omega⟩; simpa only [show 96+(c.val-96)=c.val by omega] using t
  by_cases h4 : c.val<160
  · have t:=row2_4 ⟨c.val-128,by omega⟩; simpa only [show 128+(c.val-128)=c.val by omega] using t
  by_cases h5 : c.val<192
  · have t:=row2_5 ⟨c.val-160,by omega⟩; simpa only [show 160+(c.val-160)=c.val by omega] using t
  by_cases h6 : c.val<224
  · have t:=row2_6 ⟨c.val-192,by omega⟩; simpa only [show 192+(c.val-192)=c.val by omega] using t
  have t:=row2_7 ⟨c.val-224,by omega⟩; simpa only [show 224+(c.val-224)=c.val by omega] using t
theorem three (z : Fin 3) (c : Fin 256) (p : I ≃ I) : ¬Fits (left z) (right z) c.val p := by
  fin_cases z
  · exact excluded (reject0 c)
  · exact excluded (reject1 c)
  · exact excluded (reject2 c)
end PEqualNP.Outside.L_meta_10025.ThreeGrids
