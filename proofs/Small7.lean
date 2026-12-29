import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert7_0_2_1 : Cert := (.done 2 [7, 6, 0, 4, 0, 6, 0, 5])
def cert7_0_2_3 : Cert := (.fork 4 1 (.done 2 [7, 6, 5, 0, 6, 7]) (.fork 4 3 (.done 2 [7, 6, 1, 5, 0, 7]) (.done 2 [7, 6, 5, 0, 6, 7])))
def cert7_0_2_6 : Cert := (.done 2 [7, 6, 0, 4, 0, 6, 0, 5])
def cert7_0_5_1 : Cert := (.done 2 [7, 6, 4, 6, 2, 0, 5])
def cert7_0_5_3 : Cert := (.done 2 [7, 6, 4, 6, 2, 7])
def cert7_0_5_6 : Cert := (.done 2 [7, 6, 4, 2, 3, 7])
def cert7_2_0_1 : Cert := (.fork 4 1 (.done 2 [5, 0, 6, 8, 6, 7]) (.fork 4 3 (.fork 5 0 (.done 0 [4, 1, 6, 4, 0, 6, 4, 0]) (.fork 5 4 (.fork 6 2 (.done 2 [7, 6, 3, 1, 6, 3, 0]) (.fork 6 5 (.fork 7 1 (.done 1 [2, 3, 3, 2, 2, 3, 2, 0]) (.fork 7 3 (.done 2 [2, 3, 3, 2, 2, 3, 2, 1]) (.done 2 [7, 6, 2, 3, 2, 7]))) (.done 2 [7, 3, 5, 2, 3, 5, 1]))) (.done 2 [4, 1, 6, 8, 6, 7]))) (.done 2 [5, 0, 6, 8, 6, 7])))
def cert7_2_0_3 : Cert := (.done 2 [7, 6, 3, 6, 0, 7])
def cert7_2_0_6 : Cert := (.done 2 [7, 6, 0, 6, 3, 7])
def cert7_5_0_1 : Cert := (.done 2 [7, 6, 1, 2, 2, 6, 7])
def cert7_5_0_3 : Cert := (.done 2 [7, 2, 0, 7, 2, 0, 7])
def cert7_5_0_6 : Cert := (.done 2 [7, 6, 1, 2, 3, 7])
def cert7_7_8_1 : Cert := (.fork 4 0 (.done 2 [7, 5, 1, 5, 2, 7]) (.done 2 [5, 4, 0, 6, 5, 0, 5]))
def cert7_7_8_3 : Cert := (.fork 4 0 (.done 2 [7, 6, 5, 0, 7]) (.fork 4 4 (.done 2 [7, 5, 4, 5, 2, 7]) (.done 7 [5, 4, 3, 6, 5, 3, 0])))
def cert7_7_8_6 : Cert := (.fork 4 0 (.done 2 [7, 6, 5, 0, 7]) (.fork 4 4 (.done 2 [7, 6, 5, 3, 7]) (.fork 5 2 (.done 2 [7, 4, 2, 1, 7]) (.fork 5 5 (.fork 6 1 (.done 7 [7, 3, 1, 3, 1, 3, 0]) (.fork 6 3 (.done 7 [7, 3, 1, 3, 1, 3, 0]) (.fork 6 6 (.done 6 [3, 2, 1, 4, 3, 1, 4, 3, 0]) (.done 7 [5, 2, 5, 2, 5, 0])))) (.done 8 [2, 4, 5, 8, 6, 4, 0])))))
def cert7_8_7_1 : Cert := (.done 2 [7, 6, 4, 0, 6, 0, 6])
def cert7_8_7_3 : Cert := (.done 2 [7, 6, 4, 2, 6, 7])
def cert7_8_7_6 : Cert := (.fork 4 2 (.done 2 [7, 6, 4, 3, 2, 6]) (.fork 4 5 (.fork 5 0 (.done 2 [7, 4, 1, 1, 6]) (.fork 5 4 (.done 2 [7, 6, 2, 3, 6, 7]) (.done 7 [2, 4, 4, 2, 3, 4, 4, 0]))) (.fork 5 0 (.done 2 [7, 4, 3, 0, 7]) (.fork 5 4 (.done 8 [7, 4, 4, 3, 4, 0]) (.done 7 [7, 6, 4, 3, 5, 4, 0])))))
def data7 : Data := fun x y j =>
  if x==0 && y==2 && j==1 then cert7_0_2_1 else
  if x==0 && y==2 && j==3 then cert7_0_2_3 else
  if x==0 && y==2 && j==6 then cert7_0_2_6 else
  if x==0 && y==5 && j==1 then cert7_0_5_1 else
  if x==0 && y==5 && j==3 then cert7_0_5_3 else
  if x==0 && y==5 && j==6 then cert7_0_5_6 else
  if x==2 && y==0 && j==1 then cert7_2_0_1 else
  if x==2 && y==0 && j==3 then cert7_2_0_3 else
  if x==2 && y==0 && j==6 then cert7_2_0_6 else
  if x==5 && y==0 && j==1 then cert7_5_0_1 else
  if x==5 && y==0 && j==3 then cert7_5_0_3 else
  if x==5 && y==0 && j==6 then cert7_5_0_6 else
  if x==7 && y==8 && j==1 then cert7_7_8_1 else
  if x==7 && y==8 && j==3 then cert7_7_8_3 else
  if x==7 && y==8 && j==6 then cert7_7_8_6 else
  if x==8 && y==7 && j==1 then cert7_8_7_1 else
  if x==8 && y==7 && j==3 then cert7_8_7_3 else
  if x==8 && y==7 && j==6 then cert7_8_7_6 else
  .done 0 []
theorem ok7 : test 7 data7=true := by decide +kernel
#print axioms ok7
end Binary.Small
