import SphereWork.M636.ReplayMaterialize

-- 50 leaves
namespace Sphere.Work.M636.Batched
set_option maxRecDepth 20000
set_option maxHeartbeats 0
m636_materialize "00100100000001010"
m636_materialize "001000001011001101"
end Sphere.Work.M636.Batched
