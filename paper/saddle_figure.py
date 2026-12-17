"""Graph of the optimal three-label partition lottery. No external dependencies."""
from math import sqrt
from pathlib import Path
def svg():
    r=3/(2+4*sqrt(3)); l=.25+5*r/12;h=.75+r/6;v=r*r/3
    def mean(x):
        if x<r:return v+x*x*(24*r*l-48*r*r+(8*r+4)*x-x*x)/(48*r*r)
        if x<l:return v-(x-l)**2
        if x<h:return v
        return v-(x-h)**2
    def fixed(x):
        if x<.2:return .04-x*x
        if x<=.6:return (x-.2)*(.6-x)
        return (x-.6)*(1-x)
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="354" viewBox="0 0 960 354">']
    X=lambda x:75+850*x
    Y=lambda y:275-5500*y
    navy,green,grid='#162F47','#006960','#CBD6DC'
    def line(points,color,width,dash='none'):
        xy=' '.join(f'{x:.4f},{y:.4f}' for x,y in points)
        out.append(f'<polyline points="{xy}" fill="none" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash}"/>')
    def text(x,y,t,c=navy,align='middle'):
        out.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{c}" text-anchor="{align}" font-family="Libertinus Serif" font-size="21">{t}</text>')
    out.append(f'<rect x="{X(l)}" y="{Y(.041)}" width="{X(h)-X(l)}" height="225.5" fill="#E7F4F0"/>')
    for i in range(5):
        y=i/100
        line([(75,Y(y)),(925,Y(y))],grid,1.2)
        text(62,Y(y)+6,f'{y:.2f}',navy,'end')
    for i in range(6):text(X(i/5),301,f'{i/5:.1f}')
    text(X(.5),338,'Cumulative proposal mass')
    for f,col,dash,x,name in [(fixed,navy,'10,6',85,'Best fixed loss'),(mean,green,'none',337,'Optimal mean loss')]:
        line([(X(i/1000),Y(f(i/1000))) for i in range(1001)],col,3.8,dash)
        line([(x,21),(x+42,21)],col,3.8,dash)
        text(x+53,27,name,col,'start')
    text(746,27,'Shading marks the plateau',green)
    for x in [0,l,h]:
        out.append(f'<circle cx="{X(x)}" cy="{Y(v)}" r="5" fill="{green}"/>')
    return '\n'.join(out+['</svg>'])+'\n'
if __name__=='__main__':Path(__file__).with_name('saddle.svg').write_bytes(svg().encode('ascii'))
