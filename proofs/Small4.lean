import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert4_0_2_1 : Cert := (.done 2 [4, 3, 0, 1, 0, 3, 0, 2])
def cert4_0_2_3 : Cert := (.fork 4 1 (.done 2 [4, 3, 2, 0, 3, 4]) (.fork 4 3 (.done 2 [4, 3, 1, 2, 0, 4]) (.done 6 [1, 1, 3, 2, 3, 2, 0])))
def cert4_2_0_1 : Cert := (.fork 4 1 (.done 2 [2, 0, 3, 5, 3, 4]) (.fork 4 3 (.fork 5 0 (.done 0 [0, 0, 0, 3, 1, 0, 3, 1, 0]) (.done 2 [4, 1, 1, 1, 2, 3, 4])) (.done 6 [0, 0, 3, 2, 3, 2, 0])))
def cert4_2_0_3 : Cert := (.fork 4 1 (.done 2 [4, 3, 2, 0, 3, 0, 4]) (.fork 4 3 (.fork 5 0 (.done 0 [1, 1, 3, 1, 0, 3, 1, 0]) (.done 2 [4, 1, 1, 1, 0, 4])) (.done 6 [4, 3, 2, 3, 2, 0])))
def cert4_4_5_1 : Cert := (.fork 4 0 (.done 2 [4, 2, 1, 2, 1, 1, 2]) (.done 4 [2, 1, 0, 3, 2, 0, 0]))
def cert4_4_5_3 : Cert := (.fork 4 0 (.done 2 [4, 3, 2, 0, 4]) (.fork 5 2 (.done 2 [2, 0, 1, 4, 1, 1, 4]) (.done 5 [0, 1, 2, 2, 1, 2, 1, 0])))
def cert4_5_4_1 : Cert := (.done 2 [4, 3, 1, 0, 3, 0, 3])
def cert4_5_4_3 : Cert := (.done 2 [4, 3, 1, 2, 3, 4])
def data4 : Data := fun x y j =>
  if x==0 && y==2 && j==1 then cert4_0_2_1 else
  if x==0 && y==2 && j==3 then cert4_0_2_3 else
  if x==2 && y==0 && j==1 then cert4_2_0_1 else
  if x==2 && y==0 && j==3 then cert4_2_0_3 else
  if x==4 && y==5 && j==1 then cert4_4_5_1 else
  if x==4 && y==5 && j==3 then cert4_4_5_3 else
  if x==5 && y==4 && j==1 then cert4_5_4_1 else
  if x==5 && y==4 && j==3 then cert4_5_4_3 else
  .done 0 []
theorem ok4 : test 4 data4=true := by decide +kernel
#print axioms ok4
end Binary.Small
