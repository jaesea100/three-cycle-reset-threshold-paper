import EqualSmall
namespace Binary.EqBlock
open Small
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
theorem small2_2 {b : Nat → Nat} (M : Model 2 b) (e : b 0=2) : Upper (2*2+3) b :=
  useCert M 2 e (.done 2 [0, 2, 1, 1, 2, 0, 1, 1, 2, 0]) (by decide +kernel)
theorem small2_4 {b : Nat → Nat} (M : Model 2 b) (e : b 0=4) : Upper (2*2+3) b :=
  useCert M 4 e (.fork 4 0 (.done 2 [4, 1, 1, 0, 1, 1, 1, 1, 4]) (.done 4 [0, 2, 1, 1, 2, 1, 1, 2, 0])) (by decide +kernel)
theorem small4_6 {b : Nat → Nat} (M : Model 4 b) (e : b 0=6) : Upper (2*4+3) b :=
  useCert M 6 e (.fork 4 1 (.done 2 [8, 3, 3, 5, 1, 0, 3, 3, 8]) (.fork 4 3 (.done 2 [8, 3, 3, 2, 0, 2, 0, 3, 8]) (.done 6 [8, 3, 3, 2, 1, 3, 3, 6, 0]))) (by decide +kernel)
theorem small5_2 {b : Nat → Nat} (M : Model 5 b) (e : b 0=2) : Upper (2*5+3) b :=
  useCert M 2 e (.done 2 [3, 5, 4, 4, 5, 3, 4, 4, 5, 3]) (by decide +kernel)
theorem small5_7 {b : Nat → Nat} (M : Model 5 b) (e : b 0=7) : Upper (2*5+3) b :=
  useCert M 7 e (.fork 4 0 (.done 2 [3, 3, 1, 4, 4, 11, 4, 4, 10]) (.fork 4 4 (.fork 5 2 (.done 2 [3, 2, 2, 4, 4, 7, 1, 4, 4, 7, 0]) (.fork 6 1 (.fork 7 0 (.done 2 [10, 4, 4, 0, 4, 4, 4, 4, 10]) (.fork 7 4 (.done 4 [10, 2, 0, 1, 4, 2, 0, 1, 4, 2, 0, 0]) (.fork 8 1 (.done 7 [10, 4, 4, 5, 4, 4, 5, 0]) (.fork 8 3 (.done 7 [10, 4, 4, 5, 4, 4, 5, 0]) (.fork 8 6 (.done 7 [10, 4, 4, 5, 4, 4, 5, 0]) (.done 2 [10, 4, 4, 4, 2, 4, 10])))))) (.fork 6 3 (.done 2 [10, 2, 1, 0, 4, 1, 4, 1, 0, 4, 10]) (.done 2 [10, 1, 3, 4, 8, 1, 3, 4, 7])))) (.done 7 [6, 1, 4, 4, 8, 4, 4, 8, 0]))) (by decide +kernel)
end Binary.EqBlock
