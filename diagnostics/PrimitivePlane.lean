import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_229_aux.Dense
noncomputable section
abbrev E := Fin 4 × Fin 4 → ℂ

def entry (u : ℂ) (v : Fin 2 → ℂ) : Fin 4 → Fin 4 → ℂ :=
 ![![v 0,v 1,u*v 0,u*v 1],![-v 1,u*v 0,u*v 1,-v 0],![-u*v 0,-u*v 1,-v 0,-v 1],![-u*v 1,v 0,v 1,-u*v 0]]

def param (u : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] E where
 toFun v p := entry u v p.1 p.2
 map_add' v w := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> simp [entry] <;> ring
 map_smul' z v := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> simp [entry] <;> ring

theorem inject (u : ℂ) : Function.Injective (param u) := by
 intro v w h
 have A : v 0=w 0 := congrFun h (0,0)
 have B : v 1=w 1 := congrFun h (0,1)
 funext i
 fin_cases i <;> assumption

theorem value (u : ℂ) (hu : u^2= -1) (v : Fin 2 → ℂ) :
 Matrix.permanent (Matrix.of fun (i j : Fin 4) => (if i=j then (2:ℂ) else 1) + param u v (i,j))=65 := by
 simp [PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,param,entry]
 linear_combination (u^2*(v 0)^4 + u^2*(v 1)^4 + (v 0)^4 - 10*(v 0)^2 - 12*(v 0)*(v 1) + (v 1)^4 - 10*(v 1)^2)*hu

theorem denseTwo : ∃ L : Submodule ℂ E,Module.finrank ℂ L=2 ∧
 (∀ t∈L,Matrix.permanent (Matrix.of fun (i j : Fin 4) => (if i=j then (2:ℂ) else 1)+t (i,j))=65) ∧
 ∃ v∈L,∀ p,v p≠0 := by
 let u := Complex.I
 refine ⟨LinearMap.range (param u),by rw [LinearMap.finrank_range_of_inj (inject u),Module.finrank_fin_fun],?_,?_⟩
 · rintro w ⟨v,rfl⟩
   exact value u Complex.I_sq v
 · refine ⟨param u (fun _=>1),⟨_,rfl⟩,?_⟩
   rintro ⟨i,j⟩
   fin_cases i <;> fin_cases j <;> simp [param,entry,u]

end
end PEqualNP.Outside.L_gct_229_aux.Dense
