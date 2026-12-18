import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import SphereWork.M732.Stationary
import SphereWork.M732.Domain

/-!
## M732 低端的镜面驻点

沿用 Phat-137 稿件 §10.4.4 与 `cert/mirror/stationary/variation.hpp`
中的十组边和共同变分。原始版本为 c7d822174b75d0a6b5f76a475f8cb72caa0b5cf2，
许可 CC BY-NC 4.0。这里重新构造闭盒覆盖与速度证书。

* `Realize` 与 `Coordinates` 从给定构型恢复平均高度及高度半差。
  `Links`、`Pairing` 逐边核对切向速度及其导数，保留重复边。
* `Cert.region` 由 428 次闭区间切分、21 个空盒和 408 个有效盒组成。
  每个有效盒只给出三个关于 (h,k,d) 的二次型，同时覆盖全部方向。
  `Robust`、`AffineCheck` 处理交叉项的四种符号及一阶项共享的四个坐标。
* `FiniteCheck` 核验一次到三十一次，`Ratio`、`TailCheck` 与 `Remainder`
  证明其余所有次数的统一下界。`Velocity` 给出零次和一次的恒等式。
* `Stationary` 直接使用 M401 的导数展开，由严格正的一次项导出矛盾。
-/

namespace Sphere.Proofs
open Sphere.Tasks M732Work

theorem verifiedM732 (hM202 : M202) (hM401 : M401) (hM201 : M201) : M732 := by
  intro f c a b m h k d
  dsimp only
  intro hf hc hl hm hs
  obtain ⟨p,he,hh,hk,hd⟩ := realize hc hl hm
  rw [← he] at hc hm hs
  rw [← hh,← hk,← hd]
  exact rigid hM401 Cert.region hf hc hm hs

end Sphere.Proofs
