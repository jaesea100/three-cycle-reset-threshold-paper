import SmallCheck
namespace Binary.Small
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def cert10_0_2_1 : Cert := (.done 2 [10, 9, 0, 7, 0, 9, 0, 8])
def cert10_0_2_3 : Cert := (.fork 4 1 (.done 2 [10, 9, 8, 0, 9, 10]) (.fork 4 3 (.done 2 [10, 9, 1, 8, 0, 10]) (.done 2 [10, 9, 8, 0, 9, 10])))
def cert10_0_2_6 : Cert := (.done 2 [10, 9, 0, 7, 0, 9, 0, 8])
def cert10_0_2_9 : Cert := (.done 2 [10, 9, 0, 7, 0, 9, 0, 8])
def cert10_0_5_1 : Cert := (.done 2 [10, 2, 2, 12, 2, 2, 0, 8])
def cert10_0_5_3 : Cert := (.done 2 [10, 2, 2, 12, 2, 2, 10])
def cert10_0_5_6 : Cert := (.done 2 [10, 2, 3, 4, 2, 3, 10])
def cert10_0_5_9 : Cert := (.done 2 [10, 9, 4, 2, 6, 10])
def cert10_2_0_1 : Cert := (.fork 4 1 (.done 2 [8, 0, 9, 11, 9, 10]) (.fork 4 3 (.fork 5 0 (.done 0 [7, 1, 9, 7, 0, 9, 7, 0]) (.fork 5 4 (.fork 6 2 (.done 2 [10, 9, 6, 1, 9, 6, 0]) (.fork 6 5 (.fork 7 1 (.done 2 [5, 3, 9, 11, 9, 10]) (.fork 7 3 (.done 2 [10, 5, 0, 11, 5, 0, 10]) (.fork 7 6 (.fork 8 0 (.done 0 [4, 4, 9, 4, 0, 9, 4, 0]) (.fork 8 4 (.done 2 [4, 4, 9, 4, 3, 4, 1, 4, 2]) (.fork 8 7 (.done 2 [10, 4, 4, 4, 2, 9, 10]) (.done 2 [4, 4, 4, 7, 1, 2, 9, 10])))) (.done 2 [5, 3, 9, 5, 6, 2, 10])))) (.fork 6 8 (.fork 7 1 (.done 1 [5, 3, 6, 5, 2, 6, 5, 0]) (.fork 7 3 (.done 2 [5, 3, 6, 5, 2, 6, 5, 1]) (.fork 7 6 (.done 2 [10, 6, 5, 5, 6, 5, 4]) (.done 2 [5, 3, 9, 5, 6, 5, 10])))) (.done 2 [10, 6, 8, 2, 6, 8, 1])))) (.done 2 [7, 1, 9, 11, 9, 10]))) (.done 2 [8, 0, 9, 11, 9, 10])))
def cert10_2_0_3 : Cert := (.done 2 [10, 9, 3, 9, 0, 10])
def cert10_2_0_6 : Cert := (.done 2 [10, 9, 0, 9, 3, 10])
def cert10_2_0_9 : Cert := (.done 2 [10, 9, 0, 9, 6, 10])
def cert10_4_8_1 : Cert := (.done 2 [10, 9, 11, 9, 0, 8])
def cert10_4_8_3 : Cert := (.fork 4 1 (.fork 5 2 (.done 2 [8, 3, 5, 8, 3, 5, 8]) (.fork 5 5 (.done 2 [8, 3, 2, 11, 7, 1, 1]) (.fork 5 8 (.done 8 [10, 9, 3, 5, 5, 7, 0]) (.done 2 [8, 3, 8, 5, 10])))) (.fork 4 3 (.done 3 [8, 4, 0, 9, 4, 0, 0]) (.fork 4 6 (.done 2 [8, 4, 3, 12, 4, 3, 10]) (.fork 4 9 (.done 2 [10, 8, 5, 5, 10]) (.done 12 [3, 3, 9, 8, 9, 8, 0])))))
def cert10_4_8_6 : Cert := (.done 2 [10, 9, 11, 9, 0, 8])
def cert10_4_8_9 : Cert := (.done 2 [8, 1, 6, 12, 5, 2, 8])
def cert10_5_0_1 : Cert := (.done 2 [10, 9, 1, 2, 2, 9, 10])
def cert10_5_0_3 : Cert := (.done 2 [10, 2, 0, 10, 2, 0, 10])
def cert10_5_0_6 : Cert := (.done 2 [10, 9, 1, 2, 3, 10])
def cert10_5_0_9 : Cert := (.done 2 [10, 9, 1, 2, 6, 10])
def cert10_8_4_1 : Cert := (.done 2 [10, 9, 1, 2, 9, 10])
def cert10_8_4_3 : Cert := (.done 2 [10, 9, 3, 9, 0, 10])
def cert10_8_4_6 : Cert := (.done 2 [10, 9, 1, 5, 9, 10])
def cert10_8_4_9 : Cert := (.done 2 [10, 9, 1, 6, 10])
def cert10_10_11_1 : Cert := (.fork 4 0 (.done 2 [10, 8, 1, 8, 2, 10]) (.done 2 [8, 7, 0, 9, 8, 0, 8]))
def cert10_10_11_3 : Cert := (.fork 4 0 (.done 2 [10, 9, 8, 0, 10]) (.fork 4 4 (.done 2 [10, 8, 4, 8, 2, 10]) (.done 2 [8, 7, 3, 10, 9, 10])))
def cert10_10_11_6 : Cert := (.fork 4 0 (.done 2 [10, 9, 8, 0, 10]) (.fork 4 4 (.done 2 [10, 9, 8, 3, 10]) (.fork 4 7 (.fork 5 2 (.done 2 [10, 7, 2, 1, 10]) (.fork 5 5 (.fork 6 1 (.done 2 [9, 6, 0, 4, 6, 0, 8]) (.fork 6 3 (.done 2 [9, 6, 3, 5, 2, 10]) (.fork 6 6 (.fork 7 0 (.done 2 [10, 5, 1, 4, 10]) (.fork 7 4 (.done 2 [10, 9, 5, 3, 10]) (.done 2 [10, 8, 6, 5, 4, 10]))) (.done 2 [10, 6, 5, 8, 5, 10])))) (.fork 5 8 (.fork 6 1 (.done 2 [10, 6, 3, 4, 1, 2, 10]) (.fork 6 3 (.done 2 [10, 6, 3, 4, 1, 2, 10]) (.fork 6 6 (.done 2 [8, 8, 7, 5, 5, 10]) (.fork 6 9 (.fork 7 0 (.done 2 [10, 9, 5, 0, 10]) (.fork 7 4 (.done 2 [10, 9, 5, 3, 10]) (.fork 7 7 (.done 2 [10, 9, 5, 6, 10]) (.done 2 [10, 9, 5, 7, 5, 10])))) (.done 12 [9, 5, 8, 8, 5, 0]))))) (.done 11 [5, 7, 5, 7, 7, 5, 0])))) (.done 10 [10, 9, 10, 8, 6, 0]))))
def cert10_10_11_9 : Cert := (.fork 4 0 (.done 2 [10, 9, 8, 0, 10]) (.fork 4 4 (.done 2 [10, 9, 8, 3, 10]) (.fork 4 7 (.done 2 [10, 9, 8, 6, 10]) (.fork 5 2 (.done 2 [10, 7, 5, 1, 10]) (.fork 5 5 (.done 2 [10, 7, 5, 4, 10]) (.fork 5 8 (.fork 6 1 (.done 10 [10, 6, 4, 6, 4, 6, 0]) (.fork 6 3 (.done 10 [10, 6, 4, 6, 4, 6, 0]) (.fork 6 6 (.done 10 [10, 6, 6, 5, 2, 6, 0]) (.fork 6 9 (.done 9 [10, 9, 6, 4, 7, 6, 0]) (.done 10 [8, 5, 8, 5, 8, 0]))))) (.done 11 [10, 9, 11, 9, 7, 0])))))))
def cert10_11_10_1 : Cert := (.done 2 [10, 9, 7, 0, 9, 0, 9])
def cert10_11_10_3 : Cert := (.done 2 [10, 9, 7, 2, 9, 10])
def cert10_11_10_6 : Cert := (.fork 4 2 (.done 2 [10, 8, 6, 7, 2, 9]) (.fork 4 5 (.fork 5 0 (.done 2 [10, 7, 1, 1, 9]) (.fork 5 4 (.done 2 [10, 9, 8, 7, 3, 10]) (.done 2 [10, 8, 6, 6, 4, 10]))) (.fork 4 8 (.fork 5 0 (.done 2 [10, 7, 3, 0, 10]) (.fork 5 4 (.done 2 [10, 7, 3, 3, 10]) (.fork 5 7 (.fork 6 1 (.done 2 [9, 6, 2, 1, 0, 6, 0, 9]) (.fork 6 3 (.done 2 [10, 9, 6, 2, 10]) (.fork 6 6 (.done 2 [10, 9, 6, 5, 10]) (.fork 6 9 (.fork 7 2 (.done 2 [10, 5, 2, 4, 2, 9]) (.fork 7 5 (.done 2 [10, 5, 4, 0, 4, 9, 10]) (.done 2 [10, 9, 7, 3, 5, 10]))) (.done 12 [10, 6, 7, 6, 6, 0]))))) (.done 10 [10, 9, 7, 6, 6, 0])))) (.done 11 [10, 8, 6, 8, 6, 0]))))
def cert10_11_10_9 : Cert := (.fork 4 2 (.done 2 [10, 9, 7, 6, 2, 9]) (.fork 4 5 (.done 2 [10, 9, 7, 6, 5, 9]) (.fork 4 8 (.fork 5 0 (.done 2 [10, 7, 4, 1, 9]) (.fork 5 4 (.done 2 [10, 7, 4, 4, 9]) (.fork 5 7 (.fork 6 1 (.done 2 [10, 6, 3, 1, 0, 5, 0, 9]) (.fork 6 3 (.done 2 [10, 6, 3, 5, 4, 3, 9]) (.fork 6 6 (.done 2 [10, 9, 4, 5, 9, 10]) (.done 2 [10, 9, 7, 4, 6, 10])))) (.done 10 [10, 9, 5, 6, 7, 7, 0])))) (.fork 5 0 (.done 2 [10, 7, 6, 0, 10]) (.fork 5 4 (.done 2 [10, 7, 6, 3, 10]) (.fork 5 7 (.done 11 [10, 7, 7, 6, 7, 0]) (.done 10 [10, 9, 11, 9, 7, 0])))))))
def data10 : Data := fun x y j =>
  if x==0 && y==2 && j==1 then cert10_0_2_1 else
  if x==0 && y==2 && j==3 then cert10_0_2_3 else
  if x==0 && y==2 && j==6 then cert10_0_2_6 else
  if x==0 && y==2 && j==9 then cert10_0_2_9 else
  if x==0 && y==5 && j==1 then cert10_0_5_1 else
  if x==0 && y==5 && j==3 then cert10_0_5_3 else
  if x==0 && y==5 && j==6 then cert10_0_5_6 else
  if x==0 && y==5 && j==9 then cert10_0_5_9 else
  if x==2 && y==0 && j==1 then cert10_2_0_1 else
  if x==2 && y==0 && j==3 then cert10_2_0_3 else
  if x==2 && y==0 && j==6 then cert10_2_0_6 else
  if x==2 && y==0 && j==9 then cert10_2_0_9 else
  if x==4 && y==8 && j==1 then cert10_4_8_1 else
  if x==4 && y==8 && j==3 then cert10_4_8_3 else
  if x==4 && y==8 && j==6 then cert10_4_8_6 else
  if x==4 && y==8 && j==9 then cert10_4_8_9 else
  if x==5 && y==0 && j==1 then cert10_5_0_1 else
  if x==5 && y==0 && j==3 then cert10_5_0_3 else
  if x==5 && y==0 && j==6 then cert10_5_0_6 else
  if x==5 && y==0 && j==9 then cert10_5_0_9 else
  if x==8 && y==4 && j==1 then cert10_8_4_1 else
  if x==8 && y==4 && j==3 then cert10_8_4_3 else
  if x==8 && y==4 && j==6 then cert10_8_4_6 else
  if x==8 && y==4 && j==9 then cert10_8_4_9 else
  if x==10 && y==11 && j==1 then cert10_10_11_1 else
  if x==10 && y==11 && j==3 then cert10_10_11_3 else
  if x==10 && y==11 && j==6 then cert10_10_11_6 else
  if x==10 && y==11 && j==9 then cert10_10_11_9 else
  if x==11 && y==10 && j==1 then cert10_11_10_1 else
  if x==11 && y==10 && j==3 then cert10_11_10_3 else
  if x==11 && y==10 && j==6 then cert10_11_10_6 else
  if x==11 && y==10 && j==9 then cert10_11_10_9 else
  .done 0 []
theorem ok10 : test 10 data10=true := by decide +kernel
#print axioms ok10
end Binary.Small
