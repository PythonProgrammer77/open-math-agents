import CertTest

namespace Sun

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem value18432 : chunk 10 18432 = true := by decide +kernel
theorem value19456 : chunk 10 19456 = true := by decide +kernel
theorem value20480 : chunk 10 20480 = true := by decide +kernel
theorem value21504 : chunk 10 21504 = true := by decide +kernel
theorem value22528 : chunk 10 22528 = true := by decide +kernel
theorem value23552 : chunk 10 23552 = true := by decide +kernel
theorem value24576 : chunk 10 24576 = true := by decide +kernel
theorem value25600 : chunk 10 25600 = true := by decide +kernel
theorem value26624 : chunk 10 26624 = true := by decide +kernel
theorem value27648 : chunk 10 27648 = true := by decide +kernel
theorem value28672 : chunk 10 28672 = true := by decide +kernel
theorem value29696 : chunk 10 29696 = true := by decide +kernel
theorem value30720 : chunk 10 30720 = true := by decide +kernel
theorem value31744 : chunk 10 31744 = true := by decide +kernel
theorem value32768 : chunk 10 32768 = true := by decide +kernel
theorem value33792 : chunk 10 33792 = true := by decide +kernel
theorem value34816 : chunk 10 34816 = true := by decide +kernel
theorem value35840 : chunk 10 35840 = true := by decide +kernel

end Sun
