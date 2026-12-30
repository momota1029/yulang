"""Ordered equal-mass disk simulation for the everyday 40-body example."""
import math
import time

def response(speed, gain):
    if speed<=0:
        return 0.,0.
    if speed>2*gain:
        return speed*1.8,speed
    return speed,0.

def wall(high,x,v,r,g):
    if x<=r:
        kick,speed=response(-v,-g)
        return r,v+kick,speed,0.
    if x>=high-r:
        kick,speed=response(v,g)
        return high-r,v-kick,speed,high
    return x,v,0.,0.

def simulate():
    # The input list for the Yuami case is also made before timing.
    start=time.perf_counter_ns()
    step=0.0166
    gy=step*400.
    disks=initial
    impacts=[]
    for _ in range(20):
        updated=[]
        for x,y,r,vx,vy in disks:
            vy+=gy
            x+=step*vx
            y+=step*vy
            assert math.isfinite(x) and math.isfinite(y)
            updated.append((x,y,r,vx,vy))
        for i in range(len(updated)):
            x,y,r,vx,vy=updated[i]
            for j in range(i+1,len(updated)):
                h,k,r2,wx,wy=updated[j]
                dx=x-h
                dy=y-k
                q=dx*dx+dy*dy
                size=r+r2
                if q>size*size:
                    continue
                distance=math.sqrt(q)
                if distance:
                    nx,ny=dx/distance,dy/distance
                else:
                    speed=math.sqrt((vx-wx)**2+(vy-wy)**2)
                    nx,ny=((wx-vx)/speed,(wy-vy)/speed) if speed else (1.,0.)
                kick,speed=response(-(vx-wx)*nx-(vy-wy)*ny,0.)
                half=kick*0.5
                travel=(size-distance)*0.5
                x+=travel*nx
                y+=travel*ny
                vx+=half*nx
                vy+=half*ny
                updated[j]=(h-travel*nx,k-travel*ny,r2,wx-half*nx,wy-half*ny)
                if speed>0.:
                    impacts.append((i,j,x-r*nx,y-r*ny,speed))
            x,vx,sx,ex=wall(800.,x,vx,r,0.)
            y,vy,sy,ey=wall(600.,y,vy,r,gy)
            updated[i]=(x,y,r,vx,vy)
            if sx>0.:
                impacts.append((i,-1,ex,y,sx))
            if sy>0.:
                impacts.append((i,-1,x,ey,sy))
        disks=updated
    total=0.
    for x,y,*_ in disks:
        total=total+x+y
    return total,time.perf_counter_ns()-start,len(impacts)

initial=[(float(40+80*(i%9)),float(60+70*(i//9)),12.,float(30-7*(i%9)),float(5*i))
         for i in range(40)]
if __name__=="__main__":
    for _ in range(6):
        total,ns,_=simulate()
        print(total)
        print(ns)
