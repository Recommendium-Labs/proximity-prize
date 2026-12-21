import ProximityPrize.SubmissionLower.ScalarList7060
import ProximityPrize.SubmissionLower.Protocol7060

set_option Elab.async false
set_option autoImplicit false
namespace Koala7060.Protocol

theorem claim_of_marks (h : MarkBound mcaCap) :
    ProximityPrize.Benchmark.ProtocolClaim 7060 95 299 :=
  claim_of_frontier_caps Koala7060.ProfileList.scalar_list h

end Koala7060.Protocol
