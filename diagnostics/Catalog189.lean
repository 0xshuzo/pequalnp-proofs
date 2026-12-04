import PEqualNP.Defs
namespace PEqualNP.Outside.Port189
open PEqualNP.ProofComplexity
abbrev W := Fin 4 × Fin 3
abbrev L := KLine W
abbrev I := Fin 67
def label (i : I) : L := (#[{{((0,0),false)},{((1,0),false)}},{{((0,0),false)},{((2,0),false)}},{{((0,0),false)},{((3,0),false)}},{{((0,0),true)},{((0,1),true)},{((0,2),true)}},{{((0,1),false)},{((1,1),false)}},{{((0,1),false)},{((2,1),false)}},{{((0,1),false)},{((3,1),false)}},{{((0,2),false)},{((1,2),false)}},{{((0,2),false)},{((2,2),false)}},{{((0,2),false)},{((3,2),false)}},{{((1,0),false)},{((2,0),false)}},{{((1,0),false)},{((3,0),false)}},{{((1,0),true)},{((1,1),true)},{((1,2),true)}},{{((1,1),false)},{((2,1),false)}},{{((1,1),false)},{((3,1),false)}},{{((1,2),false)},{((2,2),false)}},{{((1,2),false)},{((3,2),false)}},{{((2,0),false)},{((3,0),false)}},{{((2,0),true)},{((2,1),true)},{((2,2),true)}},{{((2,1),false)},{((3,1),false)}},{{((2,2),false)},{((3,2),false)}},{{((3,0),true)},{((3,1),true)},{((3,2),true)}},{{((0,0),false)},{((1,0),false),((2,0),false)}},{{((0,0),false)},{((1,0),false),((3,0),false)}},{{((0,0),false)},{((2,0),false),((3,0),false)}},{{((0,1),false)},{((1,1),false),((2,1),false)}},{{((0,1),false)},{((1,1),false),((3,1),false)}},{{((0,1),false)},{((2,1),false),((3,1),false)}},{{((0,2),false)},{((1,2),false),((2,2),false)}},{{((0,2),false)},{((1,2),false),((3,2),false)}},{{((0,2),false)},{((2,2),false),((3,2),false)}},{{((1,0),false)},{((0,0),false),((2,0),false)}},{{((0,0),false),((1,0),false)},{((2,0),false)}},{{((1,0),false)},{((0,0),false),((3,0),false)}},{{((0,0),false),((1,0),false)},{((3,0),false)}},{{((1,0),false)},{((2,0),false),((3,0),false)}},{{((1,1),false)},{((0,1),false),((2,1),false)}},{{((0,1),false),((1,1),false)},{((2,1),false)}},{{((1,1),false)},{((0,1),false),((3,1),false)}},{{((0,1),false),((1,1),false)},{((3,1),false)}},{{((1,1),false)},{((2,1),false),((3,1),false)}},{{((1,2),false)},{((0,2),false),((2,2),false)}},{{((0,2),false),((1,2),false)},{((2,2),false)}},{{((1,2),false)},{((0,2),false),((3,2),false)}},{{((0,2),false),((1,2),false)},{((3,2),false)}},{{((1,2),false)},{((2,2),false),((3,2),false)}},{{((2,0),false)},{((0,0),false),((3,0),false)}},{{((0,0),false),((2,0),false)},{((3,0),false)}},{{((2,0),false)},{((1,0),false),((3,0),false)}},{{((1,0),false),((2,0),false)},{((3,0),false)}},{{((2,1),false)},{((0,1),false),((3,1),false)}},{{((0,1),false),((2,1),false)},{((3,1),false)}},{{((2,1),false)},{((1,1),false),((3,1),false)}},{{((1,1),false),((2,1),false)},{((3,1),false)}},{{((2,2),false)},{((0,2),false),((3,2),false)}},{{((0,2),false),((2,2),false)},{((3,2),false)}},{{((2,2),false)},{((1,2),false),((3,2),false)}},{{((1,2),false),((2,2),false)},{((3,2),false)}},{{((0,0),false),((1,0),false)},{((2,0),false),((3,0),false)}},{{((0,1),false),((1,1),false)},{((2,1),false),((3,1),false)}},{{((0,2),false),((1,2),false)},{((2,2),false),((3,2),false)}},{{((0,0),false),((2,0),false)},{((1,0),false),((3,0),false)}},{{((1,0),false),((2,0),false)},{((0,0),false),((3,0),false)}},{{((0,1),false),((2,1),false)},{((1,1),false),((3,1),false)}},{{((1,1),false),((2,1),false)},{((0,1),false),((3,1),false)}},{{((0,2),false),((2,2),false)},{((1,2),false),((3,2),false)}},{{((1,2),false),((2,2),false)},{((0,2),false),((3,2),false)}}] : Array L)[i.val]!
def grp (i : I) : Finset (Fin 22) := (#[{0},{1},{2},{3},{4},{5},{6},{7},{8},{9},{10},{11},{12},{13},{14},{15},{16},{17},{18},{19},{20},{21},{0,1},{0,2},{1,2},{4,5},{4,6},{5,6},{7,8},{7,9},{8,9},{0,10},{1,10},{0,11},{2,11},{10,11},{4,13},{5,13},{4,14},{6,14},{13,14},{7,15},{8,15},{7,16},{9,16},{15,16},{1,17},{2,17},{10,17},{11,17},{5,19},{6,19},{13,19},{14,19},{8,20},{9,20},{15,20},{16,20},{1,2,10,11},{5,6,13,14},{8,9,15,16},{0,2,10,17},{0,1,11,17},{4,6,13,19},{4,5,14,19},{7,9,15,20},{7,8,16,20}] : Array (Finset (Fin 22)))[i.val]!
def examples (i : Fin 22) : List ℕ := (#[[1289,2185],[1121,2129],[673,785],[672,784,1120,1288,2128,2184],[786,2130],[674,2186],[1122,1290],[676,1124],[788,1292],[2132,2188],[1100,2122],[652,778],[644,770,1092,1281,2114,2177],[660,2193],[1108,1297],[802,1313],[2146,2209],[596,610],[532,546,1036,1057,2058,2065],[1164,1185],[2314,2321],[84,98,140,161,266,273]] : Array (List ℕ))[i.val]!
def asg (m : ℕ) (v : W) : Bool := m.testBit (3*v.1.val+v.2.val)
def isSat (m : ℕ) (R : L) : Bool := decide (∃ t∈R,∀ l∈t, asg m l.1=l.2)
def closed (s : Finset (Fin 22)) (r : L) : Prop := ∀ j ∈ s, ∀ b∈examples j,isSat b r=false
instance (s : Finset (Fin 22)) (r : L) : Decidable (closed s r) := by unfold closed;infer_instance
def negs (t : KTerm W) : L := t.image fun l => ({(l.1,!l.2)} : KTerm W)
def introOut (a b : L) (t u : KTerm W) := (a.erase t ∪ b.erase u) ∪ {t ∪ u}
def cutOut (a b : L) (t : KTerm W) := a.erase t ∪ (b \ negs t)
def opts (a b : L) : Finset L :=
 (a.biUnion (fun t => b.biUnion (fun u => if (t∪u).card≤2 then {introOut a b t u} else ∅))) ∪
 (a.biUnion (fun t => if t.Nonempty ∧ negs t⊆b then {cutOut a b t} else ∅))
theorem intro_mem {a b r : L} (h : IsResKAndIntro a b r) (wf : ∀ t∈r,t.card≤2) : r∈opts a b := by
 obtain ⟨t,u,ht,hu,rfl⟩ := h
 have k := wf (t∪u) (by simp)
 apply Finset.mem_union_left
 exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_biUnion.mpr ⟨u,hu,by simp [k,introOut]⟩⟩
theorem cut_mem {a b r : L} (h : IsResKCut a b r) : r∈opts a b := by
 obtain ⟨t,ht,ne,all,rfl⟩ := h
 have sub : negs t ⊆ b := by
  intro u hu
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hu
  exact all l hl
 apply Finset.mem_union_right
 exact Finset.mem_biUnion.mpr ⟨t,ht,by rw [if_pos ⟨ne,sub⟩]; exact Finset.mem_singleton_self _⟩
def dest (i j : I) : I := (#[0,22,23,0,0,0,0,0,0,0,31,33,0,0,0,0,0,0,0,0,0,0,22,23,0,0,0,0,0,0,0,31,0,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,62,0,0,0,0,22,1,24,0,0,0,0,0,0,0,32,0,0,0,0,0,0,46,0,0,0,0,22,0,24,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,62,0,0,0,0,23,24,2,0,0,0,0,0,0,0,0,34,0,0,0,0,0,47,0,0,0,0,0,23,24,0,0,0,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,58,0,0,61,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,25,26,0,0,0,0,0,0,36,38,0,0,0,0,0,0,0,0,0,0,25,26,0,0,0,0,0,0,0,0,0,36,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,64,0,0,0,0,0,0,25,5,27,0,0,0,0,0,0,37,0,0,0,0,0,50,0,0,0,0,0,25,0,27,0,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,0,59,0,0,0,0,64,0,0,0,0,0,0,26,27,6,0,0,0,0,0,0,0,39,0,0,0,0,51,0,0,0,0,0,0,26,27,0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,59,0,0,0,63,0,0,0,0,0,0,0,0,0,0,7,28,29,0,0,0,0,0,41,43,0,0,0,0,0,0,0,0,0,0,0,28,29,0,0,0,0,0,0,0,0,0,0,0,41,0,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,66,0,0,0,0,0,0,0,28,8,30,0,0,0,0,0,42,0,0,0,0,54,0,0,0,0,0,0,0,28,0,30,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,54,0,0,0,0,0,60,0,0,0,0,0,66,0,0,0,0,0,0,0,29,30,9,0,0,0,0,0,0,44,0,0,0,55,0,0,0,0,0,0,0,0,29,30,0,0,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,0,0,0,0,0,0,0,55,0,0,0,0,60,0,0,0,0,65,0,31,32,0,0,0,0,0,0,0,0,10,35,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0,31,32,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,58,0,0,61,0,0,0,0,0,33,0,34,0,0,0,0,0,0,0,35,11,0,0,0,0,0,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,34,35,0,0,0,0,0,0,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,0,58,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,0,0,0,0,0,0,0,13,40,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,0,0,40,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,0,0,0,59,0,0,0,63,0,0,0,0,0,0,0,38,0,39,0,0,0,0,0,0,40,14,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,39,40,0,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,59,0,0,0,0,64,0,0,0,0,0,0,0,0,0,41,42,0,0,0,0,0,0,15,45,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,42,0,0,45,0,0,0,0,0,0,0,0,0,0,56,0,0,0,60,0,0,0,0,65,0,0,0,0,0,0,0,0,43,0,44,0,0,0,0,0,45,16,0,0,0,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,44,45,0,0,0,0,0,0,0,0,0,0,0,57,0,0,60,0,0,0,0,0,66,0,46,47,0,0,0,0,0,0,0,48,49,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,47,48,49,0,0,0,0,0,0,0,0,0,0,0,61,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,51,0,0,0,0,0,0,52,53,0,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,51,52,53,0,0,0,0,0,0,0,0,0,63,64,0,0,0,0,0,0,0,0,0,0,54,55,0,0,0,0,0,56,57,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,54,55,56,57,0,0,0,0,0,0,0,65,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,23,0,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,24,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,25,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,26,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,27,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,29,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,30,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,35,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40,40,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,42,0,0,0,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,44,0,0,0,0,0,0,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,45,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,48,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,0,0,0,0,0,49,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,0,0,52,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,53,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,56,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,57,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,0,0,0,66,0,58,58,0,0,0,0,0,0,0,58,58,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,58,0,58,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0,59,59,0,0,0,0,0,0,59,59,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,59,0,59,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,60,0,0,0,0,0,60,60,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,60,0,60,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,61,0,61,0,0,0,0,0,0,0,61,0,0,0,0,0,0,61,0,0,0,0,0,61,0,0,0,0,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,61,0,0,0,0,0,0,0,0,0,0,0,0,61,0,0,0,0,0,62,62,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,62,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,63,0,63,0,0,0,0,0,0,63,0,0,0,0,0,63,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,63,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0,64,64,0,0,0,0,0,0,0,0,64,0,0,0,0,64,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,65,0,65,0,0,0,0,0,65,0,0,0,0,65,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,66,66,0,0,0,0,0,0,0,66,0,0,0,66,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,0,66,0,0,66,0,0,0,0,0,0,0,0,66] : Array I)[i.val*67+j.val]!
def Check (i j : I) : Prop := Disjoint (grp i) (grp j) → ∀ r∈opts (label i) (label j),
 closed (grp i ∪ grp j) r → grp (dest i j)=grp i ∪ grp j ∧ label (dest i j)=r
instance (i j : I) : Decidable (Check i j) := by unfold Check;infer_instance
set_option maxRecDepth 8000 in
theorem prices : ∀ i:I,(grp i).card≤4 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row0 : ∀ j:I, Check 0 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row1 : ∀ j:I, Check 1 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row2 : ∀ j:I, Check 2 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row3 : ∀ j:I, Check 3 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row4 : ∀ j:I, Check 4 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row5 : ∀ j:I, Check 5 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row6 : ∀ j:I, Check 6 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row7 : ∀ j:I, Check 7 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row8 : ∀ j:I, Check 8 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row9 : ∀ j:I, Check 9 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row10 : ∀ j:I, Check 10 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row11 : ∀ j:I, Check 11 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row12 : ∀ j:I, Check 12 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row13 : ∀ j:I, Check 13 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row14 : ∀ j:I, Check 14 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row15 : ∀ j:I, Check 15 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row16 : ∀ j:I, Check 16 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row17 : ∀ j:I, Check 17 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row18 : ∀ j:I, Check 18 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row19 : ∀ j:I, Check 19 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row20 : ∀ j:I, Check 20 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row21 : ∀ j:I, Check 21 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row22 : ∀ j:I, Check 22 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row23 : ∀ j:I, Check 23 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row24 : ∀ j:I, Check 24 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row25 : ∀ j:I, Check 25 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row26 : ∀ j:I, Check 26 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row27 : ∀ j:I, Check 27 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row28 : ∀ j:I, Check 28 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row29 : ∀ j:I, Check 29 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row30 : ∀ j:I, Check 30 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row31 : ∀ j:I, Check 31 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row32 : ∀ j:I, Check 32 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row33 : ∀ j:I, Check 33 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row34 : ∀ j:I, Check 34 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row35 : ∀ j:I, Check 35 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row36 : ∀ j:I, Check 36 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row37 : ∀ j:I, Check 37 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row38 : ∀ j:I, Check 38 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row39 : ∀ j:I, Check 39 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row40 : ∀ j:I, Check 40 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row41 : ∀ j:I, Check 41 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row42 : ∀ j:I, Check 42 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row43 : ∀ j:I, Check 43 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row44 : ∀ j:I, Check 44 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row45 : ∀ j:I, Check 45 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row46 : ∀ j:I, Check 46 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row47 : ∀ j:I, Check 47 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row48 : ∀ j:I, Check 48 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row49 : ∀ j:I, Check 49 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row50 : ∀ j:I, Check 50 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row51 : ∀ j:I, Check 51 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row52 : ∀ j:I, Check 52 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row53 : ∀ j:I, Check 53 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row54 : ∀ j:I, Check 54 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row55 : ∀ j:I, Check 55 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row56 : ∀ j:I, Check 56 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row57 : ∀ j:I, Check 57 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row58 : ∀ j:I, Check 58 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row59 : ∀ j:I, Check 59 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row60 : ∀ j:I, Check 60 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row61 : ∀ j:I, Check 61 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row62 : ∀ j:I, Check 62 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row63 : ∀ j:I, Check 63 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row64 : ∀ j:I, Check 64 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row65 : ∀ j:I, Check 65 j := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem row66 : ∀ j:I, Check 66 j := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem covers : ∀ i j:I,Check i j := by
 intro i
 by_cases h : i = 0
 · subst i; exact row0
 by_cases h : i = 1
 · subst i; exact row1
 by_cases h : i = 2
 · subst i; exact row2
 by_cases h : i = 3
 · subst i; exact row3
 by_cases h : i = 4
 · subst i; exact row4
 by_cases h : i = 5
 · subst i; exact row5
 by_cases h : i = 6
 · subst i; exact row6
 by_cases h : i = 7
 · subst i; exact row7
 by_cases h : i = 8
 · subst i; exact row8
 by_cases h : i = 9
 · subst i; exact row9
 by_cases h : i = 10
 · subst i; exact row10
 by_cases h : i = 11
 · subst i; exact row11
 by_cases h : i = 12
 · subst i; exact row12
 by_cases h : i = 13
 · subst i; exact row13
 by_cases h : i = 14
 · subst i; exact row14
 by_cases h : i = 15
 · subst i; exact row15
 by_cases h : i = 16
 · subst i; exact row16
 by_cases h : i = 17
 · subst i; exact row17
 by_cases h : i = 18
 · subst i; exact row18
 by_cases h : i = 19
 · subst i; exact row19
 by_cases h : i = 20
 · subst i; exact row20
 by_cases h : i = 21
 · subst i; exact row21
 by_cases h : i = 22
 · subst i; exact row22
 by_cases h : i = 23
 · subst i; exact row23
 by_cases h : i = 24
 · subst i; exact row24
 by_cases h : i = 25
 · subst i; exact row25
 by_cases h : i = 26
 · subst i; exact row26
 by_cases h : i = 27
 · subst i; exact row27
 by_cases h : i = 28
 · subst i; exact row28
 by_cases h : i = 29
 · subst i; exact row29
 by_cases h : i = 30
 · subst i; exact row30
 by_cases h : i = 31
 · subst i; exact row31
 by_cases h : i = 32
 · subst i; exact row32
 by_cases h : i = 33
 · subst i; exact row33
 by_cases h : i = 34
 · subst i; exact row34
 by_cases h : i = 35
 · subst i; exact row35
 by_cases h : i = 36
 · subst i; exact row36
 by_cases h : i = 37
 · subst i; exact row37
 by_cases h : i = 38
 · subst i; exact row38
 by_cases h : i = 39
 · subst i; exact row39
 by_cases h : i = 40
 · subst i; exact row40
 by_cases h : i = 41
 · subst i; exact row41
 by_cases h : i = 42
 · subst i; exact row42
 by_cases h : i = 43
 · subst i; exact row43
 by_cases h : i = 44
 · subst i; exact row44
 by_cases h : i = 45
 · subst i; exact row45
 by_cases h : i = 46
 · subst i; exact row46
 by_cases h : i = 47
 · subst i; exact row47
 by_cases h : i = 48
 · subst i; exact row48
 by_cases h : i = 49
 · subst i; exact row49
 by_cases h : i = 50
 · subst i; exact row50
 by_cases h : i = 51
 · subst i; exact row51
 by_cases h : i = 52
 · subst i; exact row52
 by_cases h : i = 53
 · subst i; exact row53
 by_cases h : i = 54
 · subst i; exact row54
 by_cases h : i = 55
 · subst i; exact row55
 by_cases h : i = 56
 · subst i; exact row56
 by_cases h : i = 57
 · subst i; exact row57
 by_cases h : i = 58
 · subst i; exact row58
 by_cases h : i = 59
 · subst i; exact row59
 by_cases h : i = 60
 · subst i; exact row60
 by_cases h : i = 61
 · subst i; exact row61
 by_cases h : i = 62
 · subst i; exact row62
 by_cases h : i = 63
 · subst i; exact row63
 by_cases h : i = 64
 · subst i; exact row64
 by_cases h : i = 65
 · subst i; exact row65
 have h : i=66 := by omega
 subst i; exact row66

theorem raw_group : ∀ j : Fin 22, grp (⟨j.val, by omega⟩ : I) = {j} := by decide +kernel

inductive ClosedTree : Finset (Fin 22) → L → Prop where
 | raw (j : Fin 22) : ClosedTree {j} (label ⟨j.val,by omega⟩)
 | merge {s t : Finset (Fin 22)} {a b r : L} :
   ClosedTree s a → ClosedTree t b → Disjoint s t →
   (IsResKAndIntro a b r ∨ IsResKCut a b r) →
   (∀ T∈r,T.card≤2) → closed (s ∪ t) r → ClosedTree (s ∪ t) r

theorem classify {s r} (h : ClosedTree s r) : ∃ i : I, grp i=s ∧ label i=r := by
 induction h with
 | raw j => exact ⟨⟨j.val,by omega⟩,raw_group j,rfl⟩
 | merge h1 h2 hd hop hw hc ih1 ih2 =>
   obtain ⟨i,rfl,rfl⟩ := ih1
   obtain ⟨j,rfl,rfl⟩ := ih2
   have hm := hop.elim (fun h => intro_mem h hw) cut_mem
   exact ⟨dest i j,covers i j hd _ hm hc⟩

theorem four {s r} (h : ClosedTree s r) : s.card≤4 := by
 obtain ⟨i,rfl,_⟩ := classify h
 exact prices i

end PEqualNP.Outside.Port189
