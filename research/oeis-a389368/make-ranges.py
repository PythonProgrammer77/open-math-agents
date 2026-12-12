import sys
B=int(sys.argv[1]);cap=int(sys.argv[2]) if len(sys.argv)>2 else 130000000
f=1
for t in range(1,B+1):
 f*=5;q=1<<((f-1).bit_length()-1);v=3*t*(f//5)//(f-q)
 if v<=cap: print(t,v)
