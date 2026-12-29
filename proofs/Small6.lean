import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert6_0_1_2 : Cert := (.done 2 [4, 0, 5, 0, 3, 0, 5, 0, 4])
def cert6_0_1_5 : Cert := (.done 2 [4, 0, 5, 0, 3, 0, 5, 0, 4])
def cert6_1_0_2 : Cert := (.done 2 [4, 0, 5, 7, 5, 6])
def cert6_1_0_5 : Cert := (.done 2 [4, 0, 5, 7, 5, 6])
def cert6_1_4_2 : Cert := (.done 2 [6, 1, 1, 8, 1, 1, 6])
def cert6_1_4_5 : Cert := (.done 2 [6, 1, 2, 3, 1, 2, 6])
def cert6_4_1_2 : Cert := (.done 2 [6, 5, 0, 1, 1, 5, 0, 4])
def cert6_4_1_5 : Cert := (.done 2 [6, 5, 0, 1, 2, 0, 4])
def cert6_6_7_2 : Cert := (.fork 4 1 (.done 2 [6, 4, 0, 4, 1, 6]) (.fork 4 3 (.done 2 [6, 4, 3, 4, 1, 6]) (.done 6 [4, 3, 2, 5, 4, 2, 0])))
def cert6_6_7_5 : Cert := (.fork 4 1 (.done 2 [6, 5, 4, 2, 6]) (.fork 4 3 (.done 2 [6, 5, 4, 2, 6]) (.fork 5 0 (.done 2 [6, 3, 1, 0, 6]) (.fork 5 4 (.done 2 [4, 2, 3, 7, 5, 6]) (.done 7 [1, 3, 4, 7, 5, 3, 0])))))
def cert6_7_6_2 : Cert := (.done 2 [6, 5, 3, 1, 5, 0, 4])
def cert6_7_6_5 : Cert := (.done 2 [6, 5, 7, 5, 0, 4])
def data6 : Data := fun x y j =>
  if x==0 && y==1 && j==2 then cert6_0_1_2 else
  if x==0 && y==1 && j==5 then cert6_0_1_5 else
  if x==1 && y==0 && j==2 then cert6_1_0_2 else
  if x==1 && y==0 && j==5 then cert6_1_0_5 else
  if x==1 && y==4 && j==2 then cert6_1_4_2 else
  if x==1 && y==4 && j==5 then cert6_1_4_5 else
  if x==4 && y==1 && j==2 then cert6_4_1_2 else
  if x==4 && y==1 && j==5 then cert6_4_1_5 else
  if x==6 && y==7 && j==2 then cert6_6_7_2 else
  if x==6 && y==7 && j==5 then cert6_6_7_5 else
  if x==7 && y==6 && j==2 then cert6_7_6_2 else
  if x==7 && y==6 && j==5 then cert6_7_6_5 else
  .done 0 []
theorem ok6 : test 6 data6=true := by decide +kernel
#print axioms ok6
end Binary.Small
