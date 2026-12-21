import CertTest

namespace Sun

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem value0 : chunk 10 0 = true := by decide +kernel
theorem value1024 : chunk 10 1024 = true := by decide +kernel
theorem value2048 : chunk 10 2048 = true := by decide +kernel
theorem value3072 : chunk 10 3072 = true := by decide +kernel
theorem value4096 : chunk 10 4096 = true := by decide +kernel
theorem value5120 : chunk 10 5120 = true := by decide +kernel
theorem value6144 : chunk 10 6144 = true := by decide +kernel
theorem value7168 : chunk 10 7168 = true := by decide +kernel
theorem value8192 : chunk 10 8192 = true := by decide +kernel
theorem value9216 : chunk 10 9216 = true := by decide +kernel
theorem value10240 : chunk 10 10240 = true := by decide +kernel
theorem value11264 : chunk 10 11264 = true := by decide +kernel
theorem value12288 : chunk 10 12288 = true := by decide +kernel
theorem value13312 : chunk 10 13312 = true := by decide +kernel
theorem value14336 : chunk 10 14336 = true := by decide +kernel
theorem value15360 : chunk 10 15360 = true := by decide +kernel
theorem value16384 : chunk 10 16384 = true := by decide +kernel
theorem value17408 : chunk 10 17408 = true := by decide +kernel

end Sun
