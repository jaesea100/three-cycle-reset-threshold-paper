import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert8_1_2_0 : Cert := (.fork 4 0 (.fork 5 2 (.done 2 [4, 1, 7, 5, 1, 7, 5, 0]) (.fork 5 5 (.fork 6 1 (.done 1 [3, 1, 1, 7, 4, 2, 7, 4, 0]) (.fork 6 3 (.done 2 [3, 1, 1, 4, 0, 4, 2, 7, 4, 1]) (.fork 6 6 (.fork 7 0 (.done 0 [8, 4, 3, 0, 4, 3, 0]) (.fork 7 4 (.done 2 [8, 4, 3, 3, 4, 3, 2]) (.done 2 [8, 7, 3, 4, 3, 8]))) (.done 0 [8, 4, 6, 0, 4, 6, 0])))) (.fork 6 1 (.done 1 [3, 2, 7, 4, 2, 7, 4, 0]) (.fork 6 3 (.done 2 [3, 2, 4, 0, 4, 2, 7, 4, 1]) (.fork 6 6 (.fork 7 0 (.done 0 [8, 4, 3, 0, 4, 3, 0]) (.fork 7 4 (.done 2 [8, 4, 3, 3, 4, 3, 2]) (.done 2 [8, 7, 3, 4, 3, 8]))) (.done 0 [8, 4, 6, 0, 4, 6, 0])))))) (.fork 4 4 (.fork 5 2 (.done 2 [8, 7, 5, 1, 7, 5, 0]) (.fork 5 5 (.fork 6 1 (.done 1 [8, 7, 4, 2, 7, 4, 0]) (.fork 6 3 (.done 2 [8, 4, 0, 4, 2, 7, 4, 1]) (.fork 6 6 (.fork 7 0 (.done 0 [8, 4, 3, 0, 4, 3, 0]) (.fork 7 4 (.done 2 [8, 4, 3, 3, 4, 3, 2]) (.done 2 [8, 7, 3, 4, 3, 8]))) (.done 2 [8, 4, 6, 3, 4, 6, 2])))) (.fork 6 1 (.done 1 [3, 2, 7, 4, 2, 7, 4, 0]) (.fork 6 3 (.done 2 [3, 2, 7, 4, 5, 4, 0, 2]) (.fork 6 6 (.fork 7 0 (.done 0 [8, 4, 3, 0, 4, 3, 0]) (.fork 7 4 (.done 2 [8, 4, 3, 3, 4, 3, 2]) (.done 2 [8, 7, 3, 4, 3, 8]))) (.done 2 [8, 4, 6, 3, 4, 6, 2])))))) (.fork 4 7 (.fork 5 2 (.done 2 [4, 1, 7, 5, 1, 7, 5, 0]) (.fork 5 5 (.fork 6 1 (.done 1 [3, 1, 1, 7, 4, 2, 7, 4, 0]) (.fork 6 3 (.done 2 [4, 1, 4, 0, 6, 4, 0, 8]) (.fork 6 6 (.done 2 [4, 1, 4, 3, 6, 4, 3, 8]) (.fork 7 0 (.done 0 [8, 4, 4, 2, 3, 4, 4, 2, 0]) (.fork 7 4 (.done 2 [8, 3, 1, 9, 3, 1, 8]) (.done 2 [1, 1, 4, 6, 3, 4, 6, 8])))))) (.fork 6 1 (.done 1 [3, 2, 7, 4, 2, 7, 4, 0]) (.fork 6 3 (.done 2 [3, 2, 4, 0, 6, 4, 0, 8]) (.fork 6 6 (.done 2 [3, 2, 4, 3, 6, 4, 3, 8]) (.fork 7 0 (.fork 8 2 (.done 2 [2, 1, 1, 7, 2, 1, 7, 2, 0]) (.fork 8 5 (.done 0 [8, 5, 2, 2, 0, 2, 2, 0]) (.done 2 [8, 7, 1, 5, 2, 5, 5]))) (.fork 7 4 (.done 2 [8, 5, 3, 1, 3, 3, 1, 8]) (.done 2 [1, 1, 4, 6, 3, 4, 6, 8])))))))) (.done 10 [8, 7, 6, 7, 6, 0]))))
def cert8_1_2_4 : Cert := (.done 2 [8, 7, 4, 7, 1, 8])
def cert8_1_2_7 : Cert := (.done 2 [8, 7, 1, 7, 4, 8])
def cert8_2_1_0 : Cert := (.fork 4 0 (.done 2 [5, 1, 7, 6, 1, 7, 8]) (.fork 4 4 (.fork 5 1 (.done 1 [8, 7, 5, 6, 1, 5, 0]) (.fork 5 3 (.done 2 [8, 5, 0, 2, 5, 0, 5, 1]) (.fork 5 6 (.done 2 [8, 7, 2, 5, 3, 8]) (.done 2 [8, 5, 6, 2, 5, 6, 2])))) (.done 2 [5, 1, 7, 6, 1, 7, 8])))
def cert8_2_1_4 : Cert := (.fork 4 0 (.done 2 [8, 7, 6, 1, 7, 8]) (.fork 4 4 (.done 2 [8, 7, 2, 6, 1, 8]) (.done 2 [8, 7, 6, 1, 7, 8])))
def cert8_2_1_7 : Cert := (.fork 4 0 (.done 2 [5, 1, 7, 6, 1, 7, 8]) (.fork 4 4 (.done 2 [8, 7, 2, 7, 3, 1, 8]) (.done 2 [5, 1, 7, 6, 1, 7, 8])))
def cert8_2_3_0 : Cert := (.done 2 [8, 0, 0, 0, 8, 0, 0, 8])
def cert8_2_3_4 : Cert := (.done 2 [8, 0, 1, 2, 0, 1, 8])
def cert8_2_3_7 : Cert := (.done 2 [8, 0, 0, 0, 8, 0, 0, 8])
def cert8_2_6_0 : Cert := (.fork 4 0 (.done 2 [5, 1, 7, 6, 1, 7, 8]) (.fork 4 4 (.done 2 [6, 2, 1, 0, 8, 2, 1, 8]) (.done 2 [5, 1, 7, 6, 1, 7, 8])))
def cert8_2_6_4 : Cert := (.fork 4 0 (.done 2 [8, 7, 6, 1, 7, 8]) (.fork 4 4 (.done 2 [6, 2, 1, 0, 8, 2, 1, 8]) (.done 2 [8, 7, 6, 1, 7, 8])))
def cert8_2_6_7 : Cert := (.done 2 [8, 3, 0, 9, 3, 0, 6])
def cert8_3_2_0 : Cert := (.done 2 [8, 7, 2, 0, 0, 7, 8])
def cert8_3_2_4 : Cert := (.done 2 [8, 7, 2, 0, 1, 8])
def cert8_3_2_7 : Cert := (.done 2 [8, 7, 2, 0, 4, 8])
def cert8_6_2_0 : Cert := (.done 2 [8, 7, 2, 3, 0, 7, 8])
def cert8_6_2_4 : Cert := (.done 2 [8, 3, 1, 8, 3, 1, 8])
def cert8_6_2_7 : Cert := (.done 2 [8, 7, 2, 3, 4, 8])
def cert8_8_9_0 : Cert := (.fork 4 2 (.done 2 [8, 6, 2, 6, 0, 8]) (.done 2 [6, 5, 1, 7, 6, 1, 6]))
def cert8_8_9_4 : Cert := (.done 2 [8, 7, 9, 7, 0, 6])
def cert8_8_9_7 : Cert := (.done 2 [8, 7, 9, 7, 0, 6])
def cert8_9_8_0 : Cert := (.done 2 [8, 7, 5, 0, 7, 8])
def cert8_9_8_4 : Cert := (.done 2 [8, 7, 0, 7, 7, 8])
def cert8_9_8_7 : Cert := (.done 2 [8, 7, 0, 7, 7, 8])
def data8 : Data := fun x y j =>
  if x==1 && y==2 && j==0 then cert8_1_2_0 else
  if x==1 && y==2 && j==4 then cert8_1_2_4 else
  if x==1 && y==2 && j==7 then cert8_1_2_7 else
  if x==2 && y==1 && j==0 then cert8_2_1_0 else
  if x==2 && y==1 && j==4 then cert8_2_1_4 else
  if x==2 && y==1 && j==7 then cert8_2_1_7 else
  if x==2 && y==3 && j==0 then cert8_2_3_0 else
  if x==2 && y==3 && j==4 then cert8_2_3_4 else
  if x==2 && y==3 && j==7 then cert8_2_3_7 else
  if x==2 && y==6 && j==0 then cert8_2_6_0 else
  if x==2 && y==6 && j==4 then cert8_2_6_4 else
  if x==2 && y==6 && j==7 then cert8_2_6_7 else
  if x==3 && y==2 && j==0 then cert8_3_2_0 else
  if x==3 && y==2 && j==4 then cert8_3_2_4 else
  if x==3 && y==2 && j==7 then cert8_3_2_7 else
  if x==6 && y==2 && j==0 then cert8_6_2_0 else
  if x==6 && y==2 && j==4 then cert8_6_2_4 else
  if x==6 && y==2 && j==7 then cert8_6_2_7 else
  if x==8 && y==9 && j==0 then cert8_8_9_0 else
  if x==8 && y==9 && j==4 then cert8_8_9_4 else
  if x==8 && y==9 && j==7 then cert8_8_9_7 else
  if x==9 && y==8 && j==0 then cert8_9_8_0 else
  if x==9 && y==8 && j==4 then cert8_9_8_4 else
  if x==9 && y==8 && j==7 then cert8_9_8_7 else
  .done 0 []
theorem ok8 : test 8 data8=true := by decide +kernel
#print axioms ok8
end Binary.Small
