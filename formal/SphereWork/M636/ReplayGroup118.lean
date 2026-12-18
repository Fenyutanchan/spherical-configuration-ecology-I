import SphereWork.M636.ReplayMaterialize

-- 48 leaves
namespace Sphere.Work.M636.Batched
set_option maxRecDepth 20000
set_option maxHeartbeats 0
m636_materialize "101"
m636_materialize "001001001"
end Sphere.Work.M636.Batched
