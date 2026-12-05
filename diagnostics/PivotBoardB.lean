import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_151_aux.PivotBoard
open PEqualNP.ProofComplexity Finset
abbrev V := Fin 4 × Fin 3
def pigeon (m n : Nat) (i : Fin m) : Clause (Fin m × Fin n) := univ.image (fun j => ((i,j),true))
def collision (m n : Nat) (i k : Fin m) (j : Fin n) : Clause (Fin m × Fin n) :=
  {((i,j),false),((k,j),false)}
def raw (m n : Nat) : Finset (Clause (Fin m × Fin n)) :=
  (univ.image (pigeon m n)) ∪
    ((univ.filter (fun v : Fin m × Fin m × Fin n => v.1≠v.2.1)).image
       (fun v => collision m n v.1 v.2.1 v.2.2))
theorem raw_spec {m n : Nat} {C : Clause (Fin m×Fin n)} : C∈raw m n ↔ C∈PHP m n := by
  simp only [raw,mem_union,mem_image,mem_univ,mem_filter,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨⟨i,k,j⟩,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,k,j,ne,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,k,j,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨⟨i,k,j⟩,ne,rfl⟩

def missing : Array Nat := #[2184,1288,2128,784,1120,672,2184,1288,2128,784,1120,672,2184,1288,2128,784,1120,672,2177,1281,2114,770,1092,644,2177,1281,2114,770,1092,644,2177,1281,2114,770,1092,644,2065,1057,2058,546,1036,532,2065,1057,2058,546,1036,532,2065,1057,2058,546,1036,532,273,161,266,98,140,84,273,161,266,98,140,84,273,161,266,98,140,84]
def matchWords : Array Nat := #[0,0,0,2177,2177,2177,2065,2065,2065,273,273,273,0,0,0,2114,2114,2114,2058,2058,2058,266,266,266,0,0,0,1092,1092,1092,1036,1036,1036,140,140,140,2184,2184,2184,0,0,0,2058,2058,2058,266,266,266,2128,2128,2128,0,0,0,2065,2065,2065,273,273,273,1120,1120,1120,0,0,0,1057,1057,1057,161,161,161,2128,2128,2128,2114,2114,2114,0,0,0,98,98,98,2184,2184,2184,2177,2177,2177,0,0,0,161,161,161,1288,1288,1288,1281,1281,1281,0,0,0,273,273,273,784,784,784,770,770,770,546,546,546,0,0,0,1288,1288,1288,1281,1281,1281,1057,1057,1057,0,0,0,2184,2184,2184,2177,2177,2177,2065,2065,2065,0,0,0]

def idx (v:V) := 3*v.1.val+v.2.val
def read (w:Nat) (v:V) := w.testBit (idx v)
def left (v:V) (j:Fin 6) := read (missing[6*idx v+j.val]!)
def right (v:V) (j:Fin 6) (i:V) := if i=v then true else left v j i
def matchBoard (v u:V) := read (matchWords[12*idx v+idx u]!)
def escape (u:V) (C:Clause V) := ∀ l∈C,l.1≠u
def rest (v:V) (l:V×Bool) := l.1.1=v.1 ∧ l.1≠v ∧ l.2=true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_raw : ∀ v:V,∀ j:Fin 6,∀ C∈raw 4 3, ClauseSat (left v j) C ∨ ClauseSat (right v j) C := by
  simp only [ClauseSat]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem common_bits : ∀ v:V, ∀ l:V×Bool,
    (∀ j:Fin 6,left v j l.1≠l.2 ∧ right v j l.1≠l.2) → rest v l := by
  unfold rest
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem match_raw : ∀ v u:V,v.1≠u.1 → ∀ C∈raw 4 3, escape u C → ClauseSat (matchBoard v u) C := by
  simp only [escape,ClauseSat]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem match_rest : ∀ v u:V,v.1≠u.1 → ∀ l:V×Bool, rest v l → matchBoard v u l.1≠l.2 := by
  unfold rest
  decide +kernel

end PEqualNP.Outside.L_pcx_151_aux.PivotBoard
