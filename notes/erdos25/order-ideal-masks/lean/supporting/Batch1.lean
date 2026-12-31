import CertGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem cert1 : verifyList (pt 0 0 3 6 10) [(pt 0 0 1 1 0,3311)] 0 = true := by decide
#print axioms cert1
theorem cert5 : verifyList (pt 0 0 4 4 12) [] 3311 = true := by decide
#print axioms cert5
theorem cert9 : verifyList (pt 1 0 1 6 11) [(pt 0 0 1 5 10,301),(pt 0 0 1 6 8,1099),(pt 1 0 0 2 8,1617),(pt 1 0 0 3 3,23079)] 0 = true := by decide
#print axioms cert9
theorem cert13 : verifyList (pt 1 0 2 4 10) [(pt 1 0 1 2 7,1617),(pt 1 0 1 3 2,3311)] 0 = true := by decide
#print axioms cert13
theorem cert17 : verifyList (pt 1 0 2 5 9) [(pt 0 0 0 3 8,1099),(pt 0 0 0 4 6,3311),(pt 0 0 0 5 5,12089),(pt 0 0 1 0 2,23079)] 0 = true := by decide
#print axioms cert17
end Board5460

