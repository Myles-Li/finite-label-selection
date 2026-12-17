"""Draw Figure 1 directly from the partition formulas (no plotting dependency)."""
from pathlib import Path
from fractions import Fraction as F

def svg():
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="385" viewBox="0 0 1040 385">']
    navy, teal, rust, grid = '#19374E','#00736B','#A2462F','#C7D3D8'
    def text(x,y,t,c=navy,anchor="middle",fs=21):
        out.append(f'<text font-family="Libertinus Serif" x="{x}" y="{y}" font-size="{fs}" fill="{c}" text-anchor="{anchor}">{t}</text>')
    def line(points,c,w=1.2,dash='none'):
        xy=' '.join(f'{x:.4f},{y:.4f}' for x,y in points)
        out.append(f'<polyline points="{xy}" stroke="{c}" stroke-width="{w}" fill="none" stroke-linejoin="round" stroke-dasharray="{dash}"/>')
    def B(t,g):
        if t<=g[0]:return g[0]**2
        a,b=(g[0],g[1]) if t<=g[1] else (g[1],1)
        return (a+b)*t-a*b
    g=(.2,.6);g1=(.14,.525);g2=(.24,.685)
    for x0,limit in [(50,1),(584,.08)]:
        X=lambda x:x0+440*x
        Y=lambda y:279-224*y/limit
        text(x0,26,'(a)  A fixed three-label rule' if limit==1 else '(b)  Mixing two three-label rules',anchor='start',fs=24)
        for i in range(5):
            y=limit*i/4
            line([(X(0),Y(y)),(X(1),Y(y))],grid)
            text(X(0)-9,Y(y)+6,str(round(y,3)).removesuffix('.0'),anchor='end',fs=18)
        for i in range(6):
            x=i/5
            text(X(x),304,f'{x:.1f}',fs=18)
        text(X(.5),332,'Cumulative proposal mass',fs=19)
        def plot(f,c,w=3,dash='none'):
            line([(X(i/800),Y(f(i/800))) for i in range(801)],c,w,dash)
        def key(x,label,c,dash='none'):
            a=X(x)
            line([(a,365),(a+43,365)],c,3.6,dash)
            text(a+51,371,label,c,'start',20)
        if limit==1:
            plot(lambda t:t*t,navy,3)
            plot(lambda t:B(t,g),teal,4)
            for t in g:
                line([(X(t),Y(t*t)),(X(t),Y(0))],navy,1.2,'4,3')
                out.append(f'<circle cx="{X(t)}" cy="{Y(t*t)}" r="4.3" fill="{teal}"/>')
            key(.09,'Power curve',navy);key(.56,'Profile',teal)
        else:
            plot(lambda t:B(t,g1)-t*t,navy,2.8,'10,5')
            plot(lambda t:B(t,g2)-t*t,rust,3,'3,4')
            plot(lambda t:(B(t,g1)+B(t,g2))/2-t*t,teal,4)
            key(.01,'Loss 1',navy,'10,5');key(.36,'Loss 2',rust,'3,4');key(.71,'Mean',teal)
    return '\n'.join(out+['</svg>'])+'\n'

if __name__=='__main__':
    Path(__file__).with_name('profiles.svg').write_bytes(svg().encode('ascii'))
