module
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Block4

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C14
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

theorem swept : sweep 9 4 14 Loss9Block4.rejects = true := by
  decide +kernel

end LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C14
