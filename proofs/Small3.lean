import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert3_0_1_2 : Cert := (.done 2 [1, 0, 2, 0, 0, 0, 2, 0, 1])
def cert3_1_0_2 : Cert := (.done 2 [1, 0, 2, 4, 2, 3])
def cert3_3_4_2 : Cert := (.fork 4 1 (.done 2 [3, 1, 0, 1, 0, 0, 1]) (.fork 5 0 (.done 2 [3, 0, 0, 3, 0, 0, 3]) (.done 4 [0, 0, 1, 1, 0, 1, 0, 0])))
def cert3_4_3_2 : Cert := (.done 2 [3, 2, 0, 1, 2, 0, 1])
def data3 : Data := fun x y j =>
  if x==0 && y==1 && j==2 then cert3_0_1_2 else
  if x==1 && y==0 && j==2 then cert3_1_0_2 else
  if x==3 && y==4 && j==2 then cert3_3_4_2 else
  if x==4 && y==3 && j==2 then cert3_4_3_2 else
  .done 0 []
theorem ok3 : test 3 data3=true := by decide +kernel
#print axioms ok3
end Binary.Small
