import SphereWork.M636.Complete
import SphereWork.M636.ReplayBatched

namespace Sphere.Work.M636

theorem m636_certified : Sphere.Tasks.M636 :=
  m636_from_replay verified_distinct_batched


end Sphere.Work.M636
