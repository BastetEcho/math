import GapGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem gapCert0 : gapVerify (pt 0 0 3 5 12) (.reject (pt 0 0 3 5 12) 0 (.reject (pt 0 0 3 5 11) 0 (.split (pt 0 0 3 5 0) (.split (pt 0 0 3 4 0) (.finish 0) (.split (pt 0 0 2 5 0) (.finish 0) (.reject (pt 0 0 3 0 12) 1617 (.finish 3311)))) (.reject (pt 0 0 3 0 12) 1617 (.reject (pt 0 0 3 0 11) 1617 (.reject (pt 0 0 3 0 10) 1617 (.finish 3311))))))) = true := by decide
#print axioms gapCert0
theorem gapCert4 : gapVerify (pt 0 0 4 4 11) (.finish 12089) = true := by decide
#print axioms gapCert4
theorem gapCert8 : gapVerify (pt 1 0 1 6 10) (.reject (pt 1 0 1 6 0) 3311 (.reject (pt 1 0 1 0 0) 12089 (.finish 0))) = true := by decide
#print axioms gapCert8
theorem gapCert12 : gapVerify (pt 1 0 2 4 9) (.reject (pt 1 0 2 4 0) 3311 (.finish 47257)) = true := by decide
#print axioms gapCert12
theorem gapCert16 : gapVerify (pt 1 0 2 5 8) (.reject (pt 1 0 2 0 0) 3311 (.finish 0)) = true := by decide
#print axioms gapCert16
theorem gapCert20 : gapVerify (pt 1 0 3 2 12) (.finish 3311) = true := by decide
#print axioms gapCert20
end Board5460
