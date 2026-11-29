import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9792.FoldInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {n m : Nat}
def wire (f : Fin n → Fin m) (i : Nat) : Nat :=
  if h : i < n then (f ⟨i,h⟩).val else m+(i-n)
def gate (f : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (wire f)⟩
def project (f : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (gate f),wire f C.output⟩
theorem size (f : Fin n → Fin m) (C : Circuit) : (project f C).size=C.size := by
  simp [project,Circuit.size]
theorem mono (f : Fin n → Fin m) {C : Circuit} (h : Monotone2 C) : Monotone2 (project f C) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  simpa [gate] using h a ha
theorem lookup (f : Fin n → Fin m) (x : Fin m→Bool) (history : List Bool) (i : Nat) :
    (List.ofFn x ++ history).getD (wire f i) false =
    (List.ofFn (fun j => x (f j)) ++ history).getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i<n
  · rw [wire,dif_pos h,List.getElem?_append_left (by simp),
        List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_ofFn,h]
  · rw [wire,dif_neg h,List.getElem?_append_right (by simp),
        List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]
theorem fold (f : Fin n → Fin m) (x : Fin m→Bool) (gs : List Gate) (old : List Bool) :
    ∃ t : List Bool,
      (gs.map (gate f)).foldl step (List.ofFn x ++ old)=List.ofFn x ++ t ∧
      gs.foldl step (List.ofFn (fun j=>x (f j)) ++ old)=List.ofFn (fun j=>x (f j)) ++ t := by
  induction gs generalizing old with
  | nil => exact ⟨old,rfl,rfl⟩
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun i=>(List.ofFn (fun j=>x (f j)) ++ old).getD i false)
    obtain ⟨t,hl,hr⟩ := ih (old++[b])
    have rem : step (List.ofFn x ++ old) (gate f g)=List.ofFn x ++ (old++[b]) := by
      simp only [step,gate,b,List.map_map,Function.comp_def,lookup,List.append_assoc]
    have orig : step (List.ofFn (fun j=>x (f j)) ++ old) g=List.ofFn (fun j=>x (f j)) ++ (old++[b]) := by
      simp [step,b,List.append_assoc]
    refine ⟨t,?_,?_⟩
    · simpa only [List.map_cons,List.foldl_cons,rem] using hl
    · simpa only [List.foldl_cons,orig] using hr

theorem exactEval (f : Fin n → Fin m) (C : Circuit) (x : Fin m→Bool) :
    (project f C).eval (List.ofFn x) = C.eval (List.ofFn (fun j=>x (f j))) := by
  obtain ⟨t,h1,h2⟩ := fold f x C.gates []
  simp only [List.append_nil] at h1 h2
  change ((C.gates.map (gate f)).foldl step (List.ofFn x)).getD (wire f C.output) false =
    (C.gates.foldl step (List.ofFn (fun j=>x (f j)))).getD C.output false
  rw [h1,h2,lookup]
end PEqualNP.Outside.L_meta_9792.FoldInputs
namespace PEqualNP.Outside.L_meta_9792.FoldInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
def mapping (i : Fin 24) : Fin 21 := ([10, 11, 0, 1, 2, 3, 4, 5, 6, 15, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List (Fin 21)).getD i.val 0
def fullEdges : List (Nat×Nat) := [(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
def smallEdges : List (Nat×Nat) := [(0, 10), (0, 14), (0, 20), (1, 10), (1, 11), (1, 15), (2, 11), (2, 12), (2, 16), (3, 10), (3, 12), (3, 13), (3, 17), (4, 11), (4, 13), (4, 14), (4, 18), (5, 12), (5, 14), (5, 15), (5, 19), (6, 13), (6, 15), (6, 16), (6, 20), (7, 15), (7, 17), (7, 18), (8, 10), (8, 16), (8, 18), (8, 19), (9, 11), (9, 17), (9, 19), (9, 20), (10, 12), (10, 18), (10, 20), (11, 13), (11, 19), (14, 15), (15, 16), (15, 17)]
theorem edgeImage : ∀u v : Fin 21,(u.val,v.val)∈smallEdges ↔
    ∃a b : Fin 24,(a.val,b.val)∈fullEdges ∧
      ((mapping a=u ∧ mapping b=v) ∨ (mapping a=v ∧ mapping b=u)) ∧ u.val<v.val := by
  decide +kernel
theorem imagesDistinct : ∀a b : Fin 24,(a.val,b.val)∈fullEdges→mapping a≠mapping b := by decide +kernel

def computes {k : Nat} (E : List (Nat×Nat)) (C : Circuit) :=
  ∀x : Fin k→Bool,C.eval (List.ofFn x)=true ↔ ∃u v : Fin k,(u.val,v.val)∈E ∧ x u=true ∧ x v=true

theorem diagonal {C : Circuit} (ok : computes (k:=24) fullEdges C) :
    computes (k:=21) smallEdges (project mapping C) := by
  intro x
  rw [exactEval,ok]
  constructor
  · rintro ⟨a,b,ab,ha,hb⟩
    by_cases lt : (mapping a).val<(mapping b).val
    · exact ⟨mapping a,mapping b,(edgeImage _ _).mpr ⟨a,b,ab,Or.inl ⟨rfl,rfl⟩,lt⟩,ha,hb⟩
    · have ne := imagesDistinct a b ab
      have diff : (mapping a).val≠(mapping b).val := fun e=>ne (Fin.ext e)
      exact ⟨mapping b,mapping a,(edgeImage _ _).mpr ⟨a,b,ab,Or.inr ⟨rfl,rfl⟩,by omega⟩,hb,ha⟩
  · rintro ⟨u,v,uv,hu,hv⟩
    obtain ⟨a,b,ab,h,_⟩ := (edgeImage u v).mp uv
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨a,b,ab,by simpa [ha] using hu,by simpa [hb] using hv⟩
    · exact ⟨a,b,ab,by simpa [ha] using hv,by simpa [hb] using hu⟩
theorem transfer (h : ¬∃C : Circuit,Monotone2 C ∧ C.size≤53 ∧ computes (k:=21) smallEdges C) :
    ¬∃C : Circuit,Monotone2 C ∧ C.size≤53 ∧ computes (k:=24) fullEdges C := by
  rintro ⟨C,ao,len,ok⟩
  exact h ⟨project mapping C,mono _ ao,by simpa [size] using len,diagonal ok⟩
end PEqualNP.Outside.L_meta_9792.FoldInputs
