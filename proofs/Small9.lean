import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert9_0_1_2 : Cert := (.done 2 [7, 0, 8, 0, 6, 0, 8, 0, 7])
def cert9_0_1_5 : Cert := (.done 2 [7, 0, 8, 5, 8, 2, 0, 7])
def cert9_0_1_8 : Cert := (.done 2 [7, 0, 8, 2, 8, 5, 0, 7])
def cert9_1_0_2 : Cert := (.done 2 [7, 0, 8, 10, 8, 9])
def cert9_1_0_5 : Cert := (.done 2 [7, 0, 8, 10, 8, 9])
def cert9_1_0_8 : Cert := (.done 2 [7, 0, 8, 10, 8, 9])
def cert9_1_4_2 : Cert := (.done 2 [9, 1, 1, 11, 1, 1, 9])
def cert9_1_4_5 : Cert := (.done 2 [9, 1, 2, 3, 1, 2, 9])
def cert9_1_4_8 : Cert := (.done 2 [9, 1, 5, 3, 1, 5, 9])
def cert9_3_7_2 : Cert := (.fork 4 2 (.fork 5 0 (.done 2 [7, 2, 4, 7, 2, 4, 7]) (.fork 5 4 (.done 2 [4, 0, 0, 2, 1, 10, 6, 0, 0]) (.fork 5 7 (.done 7 [9, 8, 2, 4, 4, 6, 0]) (.done 2 [7, 2, 7, 2, 0, 9])))) (.fork 4 5 (.done 2 [7, 3, 2, 11, 3, 2, 9]) (.fork 4 8 (.done 2 [9, 7, 4, 4, 9]) (.done 11 [2, 2, 8, 7, 8, 7, 0]))))
def cert9_3_7_5 : Cert := (.fork 4 2 (.fork 5 0 (.done 2 [9, 2, 4, 7, 2, 4, 7]) (.fork 5 4 (.done 2 [7, 2, 1, 10, 6, 0, 3]) (.fork 5 7 (.done 7 [9, 8, 5, 4, 4, 6, 0]) (.done 2 [9, 2, 7, 4, 9])))) (.fork 4 5 (.done 2 [7, 3, 2, 11, 3, 2, 9]) (.fork 4 8 (.done 2 [9, 7, 4, 4, 9]) (.done 11 [2, 5, 8, 7, 8, 7, 0]))))
def cert9_3_7_8 : Cert := (.done 2 [7, 0, 5, 11, 4, 1, 7])
def cert9_4_1_2 : Cert := (.done 2 [9, 8, 0, 1, 1, 8, 0, 7])
def cert9_4_1_5 : Cert := (.done 2 [9, 8, 0, 1, 2, 0, 7])
def cert9_4_1_8 : Cert := (.done 2 [9, 8, 0, 1, 5, 0, 7])
def cert9_7_3_2 : Cert := (.done 2 [9, 8, 0, 1, 8, 0, 7])
def cert9_7_3_5 : Cert := (.done 2 [9, 8, 0, 4, 8, 0, 7])
def cert9_7_3_8 : Cert := (.done 2 [9, 8, 0, 5, 0, 7])
def cert9_9_10_2 : Cert := (.fork 4 1 (.done 2 [9, 7, 0, 7, 1, 9]) (.fork 4 3 (.done 2 [9, 7, 3, 7, 1, 9]) (.done 2 [7, 6, 2, 8, 7, 2, 7])))
def cert9_9_10_5 : Cert := (.fork 4 1 (.done 2 [9, 8, 7, 2, 9]) (.fork 4 3 (.done 2 [9, 8, 7, 2, 9]) (.fork 4 6 (.done 2 [9, 7, 6, 7, 4, 9]) (.done 9 [9, 8, 9, 7, 5, 0]))))
def cert9_9_10_8 : Cert := (.fork 4 1 (.done 2 [9, 8, 7, 2, 9]) (.fork 4 3 (.done 2 [9, 8, 7, 2, 9]) (.fork 4 6 (.done 2 [9, 8, 7, 5, 9]) (.fork 5 0 (.done 2 [9, 6, 4, 0, 9]) (.fork 5 4 (.done 2 [9, 6, 4, 3, 9]) (.fork 5 7 (.fork 6 2 (.done 9 [9, 5, 3, 5, 3, 5, 0]) (.fork 6 5 (.done 9 [9, 5, 5, 4, 1, 5, 0]) (.fork 6 8 (.done 8 [9, 8, 5, 3, 6, 5, 0]) (.done 9 [7, 4, 7, 4, 7, 0])))) (.done 10 [9, 8, 10, 8, 6, 0])))))))
def cert9_10_9_2 : Cert := (.done 2 [9, 8, 6, 1, 8, 0, 7])
def cert9_10_9_5 : Cert := (.done 2 [9, 8, 10, 8, 0, 7])
def cert9_10_9_8 : Cert := (.done 2 [9, 8, 10, 8, 0, 7])
def data9 : Data := fun x y j =>
  if x==0 && y==1 && j==2 then cert9_0_1_2 else
  if x==0 && y==1 && j==5 then cert9_0_1_5 else
  if x==0 && y==1 && j==8 then cert9_0_1_8 else
  if x==1 && y==0 && j==2 then cert9_1_0_2 else
  if x==1 && y==0 && j==5 then cert9_1_0_5 else
  if x==1 && y==0 && j==8 then cert9_1_0_8 else
  if x==1 && y==4 && j==2 then cert9_1_4_2 else
  if x==1 && y==4 && j==5 then cert9_1_4_5 else
  if x==1 && y==4 && j==8 then cert9_1_4_8 else
  if x==3 && y==7 && j==2 then cert9_3_7_2 else
  if x==3 && y==7 && j==5 then cert9_3_7_5 else
  if x==3 && y==7 && j==8 then cert9_3_7_8 else
  if x==4 && y==1 && j==2 then cert9_4_1_2 else
  if x==4 && y==1 && j==5 then cert9_4_1_5 else
  if x==4 && y==1 && j==8 then cert9_4_1_8 else
  if x==7 && y==3 && j==2 then cert9_7_3_2 else
  if x==7 && y==3 && j==5 then cert9_7_3_5 else
  if x==7 && y==3 && j==8 then cert9_7_3_8 else
  if x==9 && y==10 && j==2 then cert9_9_10_2 else
  if x==9 && y==10 && j==5 then cert9_9_10_5 else
  if x==9 && y==10 && j==8 then cert9_9_10_8 else
  if x==10 && y==9 && j==2 then cert9_10_9_2 else
  if x==10 && y==9 && j==5 then cert9_10_9_5 else
  if x==10 && y==9 && j==8 then cert9_10_9_8 else
  .done 0 []
theorem ok9 : test 9 data9=true := by decide +kernel
#print axioms ok9
end Binary.Small
