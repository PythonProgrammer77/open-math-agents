import CertTest

namespace Sun

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem value36864 : chunk 10 36864 = true := by decide +kernel
theorem value37888 : chunk 10 37888 = true := by decide +kernel
theorem value38912 : chunk 10 38912 = true := by decide +kernel
theorem value39936 : chunk 10 39936 = true := by decide +kernel
theorem value40960 : chunk 10 40960 = true := by decide +kernel
theorem value41984 : chunk 10 41984 = true := by decide +kernel
theorem value43008 : chunk 10 43008 = true := by decide +kernel
theorem value44032 : chunk 10 44032 = true := by decide +kernel
theorem value45056 : chunk 10 45056 = true := by decide +kernel
theorem value46080 : chunk 10 46080 = true := by decide +kernel
theorem value47104 : chunk 10 47104 = true := by decide +kernel
theorem value48128 : chunk 10 48128 = true := by decide +kernel
theorem value49152 : chunk 10 49152 = true := by decide +kernel
theorem value50176 : chunk 10 50176 = true := by decide +kernel
theorem value51200 : chunk 10 51200 = true := by decide +kernel
theorem value52224 : chunk 10 52224 = true := by decide +kernel
theorem value53248 : chunk 10 53248 = true := by decide +kernel
theorem value54272 : chunk 10 54272 = true := by decide +kernel

end Sun
