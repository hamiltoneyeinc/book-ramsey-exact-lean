module
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Block3

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C1
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

theorem swept : sweep 9 3 1 Loss9Block3.rejects = true := by
  decide +kernel

end LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C1
