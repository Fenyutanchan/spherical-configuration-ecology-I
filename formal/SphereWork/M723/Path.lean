import SphereWork.M723.Check

/-! # M723：反序路径到达的盒 -/

namespace Sphere.Work.M723

/-- 反序路径到达的盒：`stR ((j, b) :: P) = (stR P).split j b`。 -/
def stR : List (Nat × Bool) → St
  | [] => root
  | (j, b) :: P => (stR P).split j b

end Sphere.Work.M723
