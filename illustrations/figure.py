"""Draw the risk and margin frontiers using the paired run files."""
from pathlib import Path
import sys
import numpy as np
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from curves import FlippedThreshold
from normal import curve


def draw(folder):
    known = np.genfromtxt(folder/"samples.csv",names=True,dtype=None,delimiter=",",encoding="utf8")
    adapted = np.genfromtxt(folder/"observed.csv",names=True,dtype=None,delimiter=",",encoding="utf8")
    assert (known["margin"][known["rule"]!="predict"]>0).all()
    assert (adapted["margin"]>0).all()
    assert max(known["max_violation"].max(),adapted["max_violation"].max())<5e-5
    print("max violation",known["max_violation"].max(),adapted["max_violation"].max())
    g,b0=curve(1.,.5,180)
    h=FlippedThreshold(.1,.5,512)
    hh=FlippedThreshold(.1,.5,3200,"grid")
    f=h.compute(140)
    check=np.max(np.abs(hh.compute(140)-f))
    print("flip consistency on full curve",check)
    assert check<1e-7
    b1=h.risk(np.sqrt(h.p))
    cv=canvas.Canvas(str(folder/"margin.pdf"),pagesize=(492,216),invariant=1)
    cv.setTitle("Test error at each required training margin")
    ink="#163049"; muted="#425B70"; aqua="#007468"; blue="#245495"; orange="#BD4E17"; pale="#D9E3EA"
    def label(x,y,s,sz=9,c=ink,font="Helvetica",align="center"):
        cv.setFillColor(HexColor(c));cv.setFont(font,sz)
        {"center":cv.drawCentredString,"left":cv.drawString,"right":cv.drawRightString}[align](x,y,s)
    def line(x,y,xx,yy,c,w=1):
        cv.setStrokeColor(HexColor(c));cv.setLineWidth(w)
        cv.line(x,y,xx,yy)
    def dot(x,y,c):
        cv.setFillColor(HexColor(c));cv.setStrokeColor(HexColor("#FFFFFF"))
        cv.setLineWidth(.65);cv.circle(x,y,2.8,stroke=1,fill=1)
    def diamond(x,y):
        cv.setStrokeColor(HexColor(orange));cv.setFillColor(HexColor("#FFFFFF"))
        cv.setLineWidth(1.18)
        p=cv.beginPath(); p.moveTo(x,y+3.25)
        for dx,dy in [(3.25,0),(0,-3.25),(-3.25,0)]:p.lineTo(x+dx,y+dy)
        p.close();cv.drawPath(p,stroke=1,fill=1)
    def bars(x,y,err,c):
        line(x,y-err,x,y+err,c,.93)
        for a in [y-err,y+err]:line(x-2.2,a,x+2.2,a,c,.93)
    for ix,(family,data,base,lo,high,end,xticks,yticks,title) in enumerate([
            ("location",g,b0,20.,29.5,.365,[0,.1,.2,.3],[20,22,24,26,28],"Two Gaussian classes"),
            ("flips",f,b1,29.,35.5,.236,[0,.05,.10,.15,.20],[29,31,33,35],"Gaussian features, 10% flipped labels")]):
        x0=34+246*ix; y0=54; w=201; height=129
        xp=lambda x:x0+w*x/end
        yp=lambda y:y0+height*(y-lo)/(high-lo)
        label(x0,200,title,10.6,ink,"Helvetica-Bold","left")
        for y in yticks:
            line(x0,yp(y),x0+w,yp(y),pale,.55)
            label(x0-6,yp(y)-3,str(y)+"%",8.5,muted,align="right")
        for x in xticks:
            label(xp(x),y0-12,f"{x:.2f}" if x else "0",8.5,muted)
            line(xp(x),y0-3,xp(x),y0,muted,.6)
        line(x0,y0,x0+w,y0,muted,.72);line(x0,y0,x0,y0+height,muted,.72)
        label(x0+w*.5,y0-26,"Normalized training margin",9,muted)
        cv.setDash(3,2)
        line(x0,yp(base*100),x0+w,yp(base*100),muted,.96);cv.setDash()
        cv.setStrokeColor(HexColor(aqua));cv.setLineWidth(2.2)
        path=cv.beginPath()
        for i,(mar,risk,*_) in enumerate(data):
            (path.moveTo if i==0 else path.lineTo)(xp(mar),yp(100*risk))
        cv.drawPath(path)
        sel=known[known["family"]==family]
        new=adapted[adapted["family"]==family]
        fs=sel[sel["rule"]=="svm"]
        assert len(fs)==32 and len(new)==32 and np.all(fs["rep"]==new["rep"])
        print(family,"predicted",base,data[0,1],data[-1,1],"peak",data[-1,0])
        for rule in ["0.0001","0.05","0.12","0.25","0.5","1.0","svm","adaptive"]:
            fit=rule=="adaptive"
            sub=new if fit else sel[sel["rule"]==rule]
            ys=sub["fit"] if fit else sub["risk"]
            x,y=xp(sub["margin"].mean()),yp(100*ys.mean())
            se=ys.std(ddof=1)/np.sqrt(len(sub))
            bars(x,y,200*height*se/(high-lo),orange if fit else blue)
            if fit: diamond(x,y)
            else: dot(x,y,blue)
            if fit or rule=="0.0001":
                dr=fs["risk"]-ys
                print(family,rule,"mean",ys.mean(),"SE",se,"gain",dr.mean(),
                      "gain SE",dr.std(ddof=1)/np.sqrt(len(dr)))
            if rule=="svm":
                label(x-8,y-2,"Maximum margin",8.25,blue,"Helvetica-Bold","right")
    line(18,10,34,10,aqua,2.2)
    label(39,7,"Optimal error",8.5,align="left")
    cv.setDash(3,2);line(117,10,133,10,muted,.96);cv.setDash()
    label(138,7,"No constraint",8.5,align="left")
    dot(234,10,blue);label(241,7,"Known model",8.5,align="left")
    diamond(341,10);label(349,7,"Estimated model, near zero",8.5,align="left")
    cv.showPage();cv.save()


if __name__=="__main__":
    draw(Path(sys.argv[1]))
