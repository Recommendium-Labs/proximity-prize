import ProximityPrize.SubmissionLower.ScalarSource7060
import ProximityPrize.SubmissionLower.KListCore7060

set_option Elab.async false
set_option autoImplicit false
namespace Koala7060.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala7060.ScalarSource.small_equation w)

end Koala7060.ProfileList
