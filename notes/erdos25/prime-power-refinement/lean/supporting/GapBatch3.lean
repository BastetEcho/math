import GapGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem gapCert3 : gapVerify (pt 0 0 3 6 12) (.reject (pt 0 0 3 6 0) 1617 (.reject (pt 0 0 3 5 0) 1617 (.finish 3311))) = true := by decide
#print axioms gapCert3
theorem gapCert7 : gapVerify (pt 1 0 1 5 12) (.reject (pt 1 0 1 5 12) 0 (.reject (pt 1 0 1 5 11) 0 (.split (pt 1 0 1 0 0) (.finish 0) (.split (pt 1 0 0 5 0) (.finish 0) (.reject (pt 1 0 1 4 12) 147 (.split (pt 0 0 1 5 0) (.finish 0) (.reject (pt 1 0 1 0 12) 1617 (.reject (pt 1 0 1 0 11) 1617 (.reject (pt 1 0 1 0 10) 1617 (.finish 6321)))))))))) = true := by decide
#print axioms gapCert7
theorem gapCert11 : gapVerify (pt 1 0 2 3 12) (.reject (pt 1 0 2 3 12) 0 (.reject (pt 1 0 2 3 11) 0 (.reject (pt 1 0 2 3 10) 147 (.reject (pt 1 0 2 3 9) 301 (.reject (pt 1 0 2 3 8) 1617 (.split (pt 1 0 2 0 0) (.finish 0) (.split (pt 1 0 0 3 0) (.finish 0) (.reject (pt 1 0 2 2 12) 147 (.reject (pt 1 0 2 2 11) 1617 (.reject (pt 1 0 2 2 10) 1617 (.split (pt 0 0 2 3 0) (.finish 0) (.reject (pt 1 0 0 0 12) 3311 (.finish 6321))))))))))))) = true := by decide
#print axioms gapCert11
theorem gapCert15 : gapVerify (pt 1 0 2 4 12) (.reject (pt 1 0 2 4 0) 301 (.reject (pt 1 0 2 3 0) 301 (.reject (pt 1 0 2 2 0) 1617 (.reject (pt 1 0 2 0 0) 1617 (.reject (pt 1 0 1 0 0) 3311 (.finish 0)))))) = true := by decide
#print axioms gapCert15
theorem gapCert19 : gapVerify (pt 1 0 2 6 6) (.finish 23079) = true := by decide
#print axioms gapCert19
end Board5460
