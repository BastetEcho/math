import CertGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem cert2 : verifyList (pt 0 0 3 6 11) [(pt 0 0 1 0 8,1617)] 0 = true := by decide
#print axioms cert2
theorem cert6 : verifyList (pt 0 0 4 5 9) [] 12089 = true := by decide
#print axioms cert6
theorem cert10 : verifyList (pt 1 0 1 6 12) [(pt 0 0 0 6 11,147),(pt 0 0 1 2 10,1617),(pt 0 0 1 3 4,1617)] 0 = true := by decide
#print axioms cert10
theorem cert14 : verifyList (pt 1 0 2 4 11) [(pt 0 0 2 3 8,301),(pt 0 0 2 4 5,1099),(pt 1 0 0 3 9,1617),(pt 1 0 0 4 6,1617),(pt 1 0 1 0 11,1617),(pt 1 0 1 1 6,3311),(pt 1 0 1 2 1,47257)] 0 = true := by decide
#print axioms cert14
theorem cert18 : verifyList (pt 1 0 2 6 6) [] 23079 = true := by decide
#print axioms cert18
end Board5460

