module
public import LeapsInBounds.Proofs.BookRamsey915.Loss11Block5

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss11Case5C10
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

theorem swept : sweep 11 5 10 Loss11Block5.rejects = true := by
  decide +kernel

end LeapsInBounds.Proofs.BookRamsey915.Loss11Case5C10
