from fractions import Fraction as F
from triple_load import donors
table=donors()
records=table[12,3,4]
print('Order-12 edge totals by blue-triple load',sorted({(h,l) for h,l,_ in records}))
print('Order-9 largest total',max(h for h,*_ in table[9,4,4]))
assert min(h for h,*_ in records)==20 and min(h for h,l,_ in records if l<=1)==21
assert max(h for h,*_ in table[9,4,4])==17
val=2*(F(5,20)+F(5,21))-F(7,8)-F(1,17)
assert val==F(121,2856) and F(3,67)-val==F(461,191352)
print('Central h<=8 score',val,'gap',F(3,67)-val)
