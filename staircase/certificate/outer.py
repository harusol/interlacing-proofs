"""Certify the two extreme brackets in rank 29 on top of a full root record."""
import json
from pathlib import Path
from fractions import Fraction as Q
from full import check, data_hash, dyadic_sign, verify, process

HERE=Path(__file__).resolve().parent.parent
BANDS={29:(107,1230925,1230765)}

def outer(n,cached=None):
    c=json.loads((HERE/f'evidence/roots{n}.json').read_text())
    if cached is None:
        _,f,g=process(n,c['a'],*c['patterns'],certificate=c)
    else:
        f,g=cached
        check(c['sha256']==[data_hash(f),data_hash(g)],'wrong coefficient file')
    pts=[Q(v,1<<k) for v,k in c['dyadics']]
    seq,wrong=verify(f,g,pts)
    check(wrong==[len(seq)-1,len(seq)] and seq.endswith('ggf'), 'wrong interlacing defect')
    e,F,G=BANDS[n]
    intervals=[]
    for h,m in ((f,F),(g,G)):
        x=Q(m*10**e)
        y=Q((m+1)*10**e)
        check(x>pts[-3] and dyadic_sign(h,x)*dyadic_sign(h,y)==-1,'extreme bracket')
        # Only one zero remains in each row beyond points[-3].
        intervals.append((-int(y),-int(x)))
    check(intervals[0][1]<intervals[1][0],'leftmost first')
    return intervals

if __name__=='__main__':
    print('Intervals, lower then upper:', outer(29))
