import CertTest

namespace Sun

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem value92160 : chunk 10 92160 = true := by decide +kernel
theorem value93184 : chunk 10 93184 = true := by decide +kernel
theorem value94208 : chunk 10 94208 = true := by decide +kernel
theorem value95232 : chunk 10 95232 = true := by decide +kernel
theorem value96256 : chunk 10 96256 = true := by decide +kernel
theorem value97280 : chunk 10 97280 = true := by decide +kernel
theorem value98304 : chunk 10 98304 = true := by decide +kernel
theorem value99328 : chunk 9 99328 = true := by decide +kernel
theorem value99840 : chunk 7 99840 = true := by decide +kernel
theorem value99968 : chunk 5 99968 = true := by decide +kernel
theorem value100000 : chunk 0 100000 = true := by decide +kernel

end Sun
