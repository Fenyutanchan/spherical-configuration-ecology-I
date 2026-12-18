import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic.FinCases

/- Shared seven-gap infrastructure adapted and namespaced from M526,
   PR #812, exact acdcf0ad0867cdd1457b7e3ce1ac7f44621ba115, CC BY-NC 4.0. -/
namespace Sphere.Proofs.M529Work.Geo

noncomputable section

private abbrev V := ℝ × ℝ
private def ex : V := (1,0)
private def ey : V := (0,1)

private lemma coord_split (x y : ℝ) : (x,y) = x • ex + y • ey := by
  ext <;> simp [ex, ey]

private lemma mlSplit {n : ℕ} (B : V [×n]→L[ℝ] ℝ)
    (v : Fin n → V) (i : Fin n) (x y : ℝ) :
    B (Function.update v i (x,y)) =
     x*B (Function.update v i ex) + y*B (Function.update v i ey) := by
  rw [coord_split x y, B.map_update_add, B.map_update_smul, B.map_update_smul]
  rfl

lemma diagonal_linear_form (B : V [×1]→L[ℝ] ℝ) :
    ∃ a b : ℝ, ∀ x y, B (fun _ => (x,y)) = a*x+b*y := by
  have up (z : V) : Function.update ![ex] (0 : Fin 1) z = ![z] := by
    funext i
    fin_cases i
    simp
  refine ⟨B ![ex], B ![ey], fun x y => ?_⟩
  have e : (fun _ : Fin 1 => (x,y)) = ![(x,y)] := by
    funext i
    fin_cases i
    rfl
  rw [e]
  have h := mlSplit B ![ex] 0 x y
  simp only [up] at h
  rw [h]
  ring

lemma diagonal_quadratic_form (B : V [×2]→L[ℝ] ℝ) :
    ∃ a b c : ℝ, ∀ x y, B (fun _ => (x,y)) = a*x^2+b*x*y+c*y^2 := by
  have up0 (v z : V) : Function.update ![ex,v] (0 : Fin 2) z = ![z,v] := by
    funext i
    fin_cases i <;> simp
  have up1 (v z : V) : Function.update ![v,ex] (1 : Fin 2) z = ![v,z] := by
    funext i
    fin_cases i <;> simp
  have h0 (v : V) (x y : ℝ) : B ![(x,y),v] = x*B ![ex,v]+y*B ![ey,v] := by
    simpa only [up0] using mlSplit B ![ex,v] 0 x y
  have h1 (v : V) (x y : ℝ) : B ![v,(x,y)] = x*B ![v,ex]+y*B ![v,ey] := by
    simpa only [up1] using mlSplit B ![v,ex] 1 x y
  refine ⟨B ![ex,ex], B ![ex,ey] + B ![ey,ex], B ![ey,ey], fun x y => ?_⟩
  have e : (fun _ : Fin 2 => (x,y)) = ![(x,y),(x,y)] := by
    funext i
    fin_cases i <;> rfl
  rw [e, h0, h1 ex, h1 ey]
  ring

lemma diagonal_cubic_form (B : V [×3]→L[ℝ] ℝ) :
    ∃ a b c d : ℝ, ∀ x y, B (fun _ => (x,y)) = a*x^3+b*x^2*y+c*x*y^2+d*y^3 := by
  have up0 (u v z : V) : Function.update ![ex,u,v] (0 : Fin 3) z = ![z,u,v] := by
    funext i
    fin_cases i <;> simp
  have up1 (u v z : V) : Function.update ![u,ex,v] (1 : Fin 3) z = ![u,z,v] := by
    funext i
    fin_cases i <;> simp
  have up2 (u v z : V) : Function.update ![u,v,ex] (2 : Fin 3) z = ![u,v,z] := by
    funext i
    fin_cases i <;> simp
  have h0 (u v : V) (x y : ℝ) : B ![(x,y),u,v] = x*B ![ex,u,v]+y*B ![ey,u,v] := by
    simpa only [up0] using mlSplit B ![ex,u,v] 0 x y
  have h1 (u v : V) (x y : ℝ) : B ![u,(x,y),v] = x*B ![u,ex,v]+y*B ![u,ey,v] := by
    simpa only [up1] using mlSplit B ![u,ex,v] 1 x y
  have h2 (u v : V) (x y : ℝ) : B ![u,v,(x,y)] = x*B ![u,v,ex]+y*B ![u,v,ey] := by
    simpa only [up2] using mlSplit B ![u,v,ex] 2 x y
  refine ⟨B ![ex,ex,ex], B ![ex,ex,ey]+B ![ex,ey,ex]+B ![ey,ex,ex],
    B ![ex,ey,ey]+B ![ey,ex,ey]+B ![ey,ey,ex], B ![ey,ey,ey], fun x y => ?_⟩
  have e : (fun _ : Fin 3 => (x,y)) = ![(x,y),(x,y),(x,y)] := by
    funext i
    fin_cases i <;> rfl
  rw [e, h0, h1 ex, h1 ey, h2 ex ex, h2 ex ey, h2 ey ex, h2 ey ey]
  ring

end

end Sphere.Proofs.M529Work.Geo
