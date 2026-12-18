import SphereWork.M636.ReplayMaterialize

-- 50 leaves
namespace Sphere.Work.M636.Batched
set_option maxRecDepth 20000
set_option maxHeartbeats 0
m636_materialize "001000001011000111"
m636_materialize "11100000000"
end Sphere.Work.M636.Batched
