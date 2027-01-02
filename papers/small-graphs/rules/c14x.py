# the two lists of stiff graphs on 14 vertices agree; first run: ./search 14 0 0 4 8 > L14.txt
from cls import *
import collections
irr={canon(g6(l.split()[0]))[0]:l.split()[0] for l in open('s3.14.txt')}
S=set();lo=0;small=0
for a in load('L14.txt'):
    if len(a)<14:small+=1;continue
    if core(a):lo+=1;continue
    S.add(canon(a)[0])
print(len(S),S==set(irr),'core',lo,'small',small)
