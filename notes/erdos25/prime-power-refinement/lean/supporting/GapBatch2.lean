import GapGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem gapCert2 : gapVerify (pt 0 0 3 6 11) (.reject (pt 0 0 3 6 0) 1617 (.reject (pt 0 0 3 5 0) 1617 (.finish 3311))) = true := by decide
#print axioms gapCert2
theorem gapCert6 : gapVerify (pt 0 0 4 5 9) (.finish 12089) = true := by decide
#print axioms gapCert6
theorem gapCert10 : gapVerify (pt 1 0 1 6 12) (.reject (pt 1 0 0 6 0) 1617 (.reject (pt 1 0 0 5 0) 1617 (.finish 3311))) = true := by decide
#print axioms gapCert10
theorem gapCert14 : gapVerify (pt 1 0 2 4 11) (.reject (pt 1 0 2 4 0) 1617 (.reject (pt 1 0 2 3 0) 1617 (.reject (pt 1 0 2 2 0) 1617 (.reject (pt 1 0 2 1 0) 3311 (.reject (pt 1 0 2 0 0) 3311 (.finish 12089)))))) = true := by decide
#print axioms gapCert14
theorem gapCert18 : gapVerify (pt 1 0 2 5 10) (.reject (pt 1 0 2 0 0) 301 (.finish 3311)) = true := by decide
#print axioms gapCert18
theorem gapCert22 : gapVerify (pt 1 0 3 3 10) (.finish 1617) = true := by decide
#print axioms gapCert22
end Board5460
