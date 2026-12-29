import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert5_1_2_0 : Cert := (.fork 4 0 (.fork 5 2 (.done 2 [1, 1, 4, 2, 1, 4, 2, 0]) (.done 2 [5, 2, 2, 2, 0, 4, 5])) (.fork 4 4 (.fork 5 2 (.done 2 [0, 1, 1, 4, 2, 1, 4, 2, 0]) (.done 2 [5, 2, 2, 2, 0, 4, 5])) (.done 7 [1, 1, 4, 3, 4, 3, 0])))
def cert5_1_2_4 : Cert := (.fork 4 0 (.fork 5 2 (.done 2 [5, 4, 2, 1, 4, 2, 0]) (.done 2 [5, 2, 2, 2, 1, 5])) (.fork 4 4 (.fork 5 2 (.done 2 [5, 4, 2, 1, 4, 2, 0]) (.done 2 [5, 2, 2, 2, 1, 5])) (.done 7 [5, 4, 3, 4, 3, 0])))
def cert5_2_1_0 : Cert := (.fork 4 0 (.done 2 [2, 1, 4, 3, 1, 4, 5]) (.fork 4 4 (.fork 5 1 (.done 1 [0, 0, 2, 4, 2, 3, 1, 2, 0]) (.fork 5 3 (.done 2 [0, 0, 2, 2, 0, 2, 2, 0, 2, 1]) (.done 2 [5, 2, 2, 1, 3, 5]))) (.done 7 [1, 1, 4, 3, 4, 3, 0])))
def cert5_2_1_4 : Cert := (.fork 4 0 (.done 2 [5, 4, 3, 1, 4, 5]) (.fork 4 4 (.done 2 [5, 4, 2, 3, 1, 5]) (.done 7 [5, 4, 3, 4, 3, 0])))
def cert5_2_3_0 : Cert := (.done 2 [5, 0, 0, 0, 5, 0, 0, 5])
def cert5_2_3_4 : Cert := (.done 2 [5, 0, 1, 2, 0, 1, 5])
def cert5_3_2_0 : Cert := (.done 2 [5, 4, 2, 0, 0, 4, 5])
def cert5_3_2_4 : Cert := (.done 2 [5, 4, 2, 0, 1, 5])
def cert5_5_6_0 : Cert := (.fork 4 2 (.done 2 [5, 3, 2, 3, 0, 5]) (.done 5 [3, 2, 1, 4, 3, 1, 0]))
def cert5_5_6_4 : Cert := (.done 2 [5, 4, 6, 4, 0, 3])
def cert5_6_5_0 : Cert := (.done 2 [5, 4, 2, 0, 4, 5])
def cert5_6_5_4 : Cert := (.done 2 [5, 4, 0, 4, 4, 5])
def data5 : Data := fun x y j =>
  if x==1 && y==2 && j==0 then cert5_1_2_0 else
  if x==1 && y==2 && j==4 then cert5_1_2_4 else
  if x==2 && y==1 && j==0 then cert5_2_1_0 else
  if x==2 && y==1 && j==4 then cert5_2_1_4 else
  if x==2 && y==3 && j==0 then cert5_2_3_0 else
  if x==2 && y==3 && j==4 then cert5_2_3_4 else
  if x==3 && y==2 && j==0 then cert5_3_2_0 else
  if x==3 && y==2 && j==4 then cert5_3_2_4 else
  if x==5 && y==6 && j==0 then cert5_5_6_0 else
  if x==5 && y==6 && j==4 then cert5_5_6_4 else
  if x==6 && y==5 && j==0 then cert5_6_5_0 else
  if x==6 && y==5 && j==4 then cert5_6_5_4 else
  .done 0 []
theorem ok5 : test 5 data5=true := by decide +kernel
#print axioms ok5
end Binary.Small
