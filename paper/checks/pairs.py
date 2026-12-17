"""Enumerate all ordered pairs by set membership. No prior code or data used."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import csv
root=Path(__file__).resolve().parent
def verify():
    classes=range(1,6)
    def select(x,y,blocks):
        for block in blocks:
            if x in block:return x
            if y in block:return y
        raise AssertionError
    rows=[(x,y,select(x,y,[{4,5},{2,3},{1}]),select(x,y,[{5},{3,4},{1,2}]))
          for y in classes for x in classes]
    assert len(set(r[:2] for r in rows))==25
    hist=[Counter(r[t] for r in rows) for t in (2,3)]
    for row in rows:assert all(i in row[:2] for i in row[2:])
    vals=[[F(tab[j],25) for j in classes] for tab in hist]
    mix=[(a+b)/2 for a,b in zip(*vals)]
    assert mix==[F(n,50) for n in (3,6,10,14,17)] and sum(mix)==1
    with (root/'pairs.csv').open('w',newline='',encoding='utf-8') as f:
        c=csv.writer(f);c.writerow(['first','second','heads_output','tails_output']);c.writerows(rows)
    for key,v in zip(('Heads','Tails','Mixture'),vals+[mix]):
        print(key,' '.join(str(100*t)+'%' for t in v))
    return vals+[mix]
if __name__=='__main__':verify()
