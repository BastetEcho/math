import CertGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem cert0 : verifyList (pt 0 0 3 5 12) [(pt 0 0 3 4 9,1617),(pt 0 0 3 5 0,3311),(pt 0 0 2 5 0,3311)] 0 = true := by decide
#print axioms cert0
theorem cert4 : verifyList (pt 0 0 4 4 11) [] 12089 = true := by decide
#print axioms cert4
theorem cert8 : verifyList (pt 1 0 1 6 10) [(pt 1 0 0 4 5,3311)] 0 = true := by decide
#print axioms cert8
theorem cert12 : verifyList (pt 1 0 2 4 9) [(pt 1 0 1 3 0,6321)] 0 = true := by decide
#print axioms cert12
theorem cert16 : verifyList (pt 1 0 2 5 8) [(pt 0 0 1 2 5,1617)] 0 = true := by decide
#print axioms cert16
theorem cert20 : verifyList (pt 1 0 3 3 9) [] 3311 = true := by decide
#print axioms cert20
end Board5460

