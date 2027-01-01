import GapGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem gapCert1 : gapVerify (pt 0 0 3 6 10) (.reject (pt 0 0 3 6 0) 3311 (.finish 12089)) = true := by decide
#print axioms gapCert1
theorem gapCert5 : gapVerify (pt 0 0 4 4 12) (.finish 3311) = true := by decide
#print axioms gapCert5
theorem gapCert9 : gapVerify (pt 1 0 1 6 11) (.reject (pt 1 0 0 6 0) 1617 (.reject (pt 1 0 0 5 0) 3311 (.finish 0))) = true := by decide
#print axioms gapCert9
theorem gapCert13 : gapVerify (pt 1 0 2 4 10) (.reject (pt 1 0 2 4 0) 1617 (.reject (pt 1 0 2 3 0) 3311 (.reject (pt 1 0 2 2 0) 3311 (.reject (pt 1 0 2 0 0) 12089 (.finish 0))))) = true := by decide
#print axioms gapCert13
theorem gapCert17 : gapVerify (pt 1 0 2 5 9) (.reject (pt 1 0 2 0 0) 1617 (.finish 12089)) = true := by decide
#print axioms gapCert17
theorem gapCert21 : gapVerify (pt 1 0 3 3 9) (.finish 3311) = true := by decide
#print axioms gapCert21
end Board5460
