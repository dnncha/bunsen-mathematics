import TokenData

namespace GirthFourteen

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem tokenChecked : bases.all tokenTest = true := by decide +kernel

#print axioms tokenChecked

end GirthFourteen
