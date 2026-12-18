import SphereWork.M636.ReplayMaterialize

-- 2 leaves
namespace Sphere.Work.M636.Batched
set_option maxRecDepth 20000
set_option maxHeartbeats 0
m636_materialize "001000001001111010110"
m636_materialize "001000001001111010111"
end Sphere.Work.M636.Batched
