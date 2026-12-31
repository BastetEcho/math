import CertGeneric
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem cert3 : verifyList (pt 0 0 3 6 12) [] 1617 = true := by decide
#print axioms cert3
theorem cert7 : verifyList (pt 1 0 1 5 12) [(pt 1 0 1 4 10,1617),(pt 1 0 1 5 5,1617),(pt 1 0 1 3 12,1617),(pt 1 0 1 4 7,3311),(pt 1 0 1 5 0,6321),(pt 1 0 0 4 0,12089)] 0 = true := by decide
#print axioms cert7
theorem cert11 : verifyList (pt 1 0 2 3 12) [(pt 1 0 2 2 8,1617),(pt 1 0 2 3 0,3311),(pt 1 0 1 2 0,12089)] 0 = true := by decide
#print axioms cert11
theorem cert15 : verifyList (pt 1 0 2 4 12) [(pt 0 0 1 2 11,147),(pt 0 0 1 3 7,301),(pt 0 0 1 4 5,1617),(pt 0 0 2 1 9,1617),(pt 0 0 2 2 5,3311),(pt 0 0 2 3 2,6321),(pt 0 0 2 4 0,47257)] 0 = true := by decide
#print axioms cert15
theorem cert19 : verifyList (pt 1 0 3 2 12) [] 3311 = true := by decide
#print axioms cert19
end Board5460

