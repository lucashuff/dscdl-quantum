"""Regenerate the two original vector diagrams for the paper (ReportLab 4.4.9)."""
from pathlib import Path
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

ROOT = Path(__file__).resolve().parent
fonts = Path(reportlab.__file__).parent / "fonts"
for name, suffix in (("Vera",""), ("VeraB","Bd")):
    pdfmetrics.registerFont(TTFont(name, str(fonts/("Vera"+suffix+".ttf"))))
INK = "#162F45"
TEAL = "#006F68"
BLUE = "#24568B"
GRAY = "#4B6070"
LIGHT = "#D5DFE5"
WHITE = "#FFFFFF"
PINK = "#F6DED0"
WARM = "#954220"


def begin(name, h, title):
    global c
    c = Canvas(str(ROOT/name), pagesize=(440,h), pageCompression=1,
               initialFontName="Vera", initialFontSize=8)
    c.setTitle(title)
    c.setSubject("Quantum Pseudo-Telepathy with Bound Entanglement")
    c.setCreator("ReportLab")
    c.setAuthor("Lucas Huff")
    c.setLineCap(1)


def label(x,y,s,size=8,bold=False,color=INK,mid=False):
    c.setFillColor(HexColor(color))
    c.setFont("VeraB" if bold else "Vera", size)
    (c.drawCentredString if mid else c.drawString)(x,y,s)


def segment(x,y,u,v,color=LIGHT,w=0.8):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)
    c.line(x,y,u,v)


def box(x,y,w,h,col):
    c.setFillColor(HexColor(col))
    c.rect(x,y,w,h,fill=1,stroke=0)


def question():
    begin("question.pdf", 136, "Figure 1. Block Selection and a Path Through the Question Tree")
    label(4,122,"BLOCKS",8,True,TEAL)
    label(91,122,"ONE PATH THROUGH THE CHOSEN TREE",8,True,TEAL)
    for n, text in enumerate(["4","12","19","..."]):
        y = 95-20*n
        box(4,y-3,42,17,TEAL if n==1 else "#E6EFF1")
        label(25,y+2,text,9,True,WHITE if n==1 else INK,True)
    label(4,12,"121 of 241",8,True,GRAY)
    segment(49,80,73,80,TEAL,1.2)
    for v in [4,-4]:
        segment(73,80,69,80+v,TEAL,1.2)
    triples = ((0,2,4),(0,1,3),(1,3,4),(0,2,4))
    path = (2,0,1,1)
    for i,(letters,d) in enumerate(zip(triples,path)):
        x=95+87*i
        label(x+27,103,"Slot "+str(i),8,True,GRAY,True)
        for j,val in enumerate(letters):
            box(x+j*20,70,17,18,TEAL if j==d else "#E6EFF1")
            label(x+8.5+j*20,75,str(val),9,True,WHITE if j==d else INK,True)
            label(x+8.5+j*20,55,str(j),7.4,j==d,TEAL if j==d else GRAY,True)
        if i < 3:
            segment(x+59,79,x+82,79,GRAY)
            segment(x+82,79,x+79,82,GRAY)
            segment(x+82,79,x+79,76,GRAY)
    segment(91,43,414,43)
    label(92,26,"Local ranks",8,True,GRAY)
    label(163,26,"(1, 2, 0, 1, 1)",9,True,INK)
    label(92,10,"Board point",8,True,GRAY)
    label(163,10,"(12, 4, 0, 3, 2)",9,True,TEAL)
    label(266,26,"Each triple depends on the",8,False,GRAY)
    label(266,11,"letters selected so far.",8,False,GRAY)
    c.showPage()
    c.save()


def geometry():
    begin("geometry.pdf", 151, "Figure 2. The Tiles State and the Four-Pair Block")
    label(4,138,"A    TILES ON ONE PAIR",8,True,TEAL)
    label(222,138,"B    FOUR PAIRS IN A BLOCK",8,True,TEAL)
    u,v,s=9,15,35
    boxes=[(0,2,2,1,"#D8EFEB"),(2,1,1,2,"#DBE8F5"),(1,0,2,1,"#F5E0CD"),(0,0,1,2,"#E7E3F1")]
    for j,(x,y,w,h,col) in enumerate(boxes):
        box(u+x*s+1,v+y*s+1,w*s-2,h*s-2,col)
    for i,row in enumerate(((0,0,1),(3,None,1),(3,2,2))):
        for k,val in enumerate(row):
            x=u+(k+.5)*s
            y=v+(2.5-i)*s
            label(x,y-3.6,str(val) if val is not None else "*",11,True,
                  WARM if val is None else INK,True)
        if i<2:
            for j in range(3):
                segment(u+j*s+s-1,v+(2-i)*s,u+j*s+s+1,v+(2-i)*s,WHITE)
    label(124,98,"Equal entries",8,True)
    label(124,85,"on each domino",8,False,GRAY)
    label(124,62,"Center",8,True,WARM)
    label(124,49,"fixed by the",8,False,GRAY)
    label(124,36,"zero sum",8,False,GRAY)
    segment(207,15,207,122,LIGHT)
    x=264
    for t in (0,1):
        label(x+23+48*t,113,"Col "+str(t),8,True,BLUE,True)
        label(224,79-38*t,"Row "+str(t),8,True,TEAL)
        for k in (0,1):
            col=[[ "#D8EFEB", PINK],["#EFF3F6","#DBE8F5"]][t][k]
            box(x+48*k,64-38*t,46,36,col)
            label(x+23+48*k,79-38*t,f"({t},{k})",9,True,
                  WARM if (t,k)==(0,1) else INK,True)
    segment(x-2,103,x+96,103,TEAL,1.7)
    segment(x+97,101,x+97,25,BLUE,1.7)
    segment(x+95,82,373,82,WARM)
    label(377,86,"Forced",8,True,WARM)
    label(377,73,"product",8,False,GRAY)
    label(377,60,"zero",8,False,GRAY)
    label(264,10,"Row 0 meets column 1.",8,False,GRAY)
    c.showPage()
    c.save()


if __name__ == "__main__":
    question()
    geometry()

