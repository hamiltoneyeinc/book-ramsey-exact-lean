module
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Block2

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C2
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

theorem swept : sweep 9 2 2 Loss9Block2.rejects = true := by
  decide +kernel

end LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C2
