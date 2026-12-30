"""Persistent binary AVL and built-in dict over exactly the same words."""
from pathlib import Path
from time import perf_counter_ns
import sys

def height(t):
    return t[0] if t else 0

def make(k,c,left,right):
    h = 1 + max(height(left),height(right))
    n = 1 + (left[1] if left else 0) + (right[1] if right else 0)
    return h,n,k,c,left,right

def balance(k,c,l,r):
    if height(l) > height(r)+1:
        _,_,a,b,ll,lr = l
        if height(ll) < height(lr):
            _,_,d,e,x,y = lr
            return make(d,e,make(a,b,ll,x),make(k,c,y,r))
        return make(a,b,ll,make(k,c,lr,r))
    if height(r) > height(l)+1:
        _,_,a,b,rl,rr = r
        if height(rr) < height(rl):
            _,_,d,e,x,y = rl
            return make(d,e,make(k,c,l,x),make(a,b,y,rr))
        return make(a,b,make(k,c,l,rl),rr)
    return make(k,c,l,r)

def increment(tree,key):
    if tree is None:
        return (1,1,key,1,None,None)
    h,n,k,v,l,r = tree
    if key < k:
        return balance(k,v,increment(l,key),r)
    if k < key:
        return balance(k,v,l,increment(r,key))
    return h,n,key,v+1,l,r

def digest(t):
    if not t:
        return 0
    _,_,k,c,l,r=t
    return digest(l)+len(k)*c*c+digest(r)

def avl(text):
    t=None
    for key in text.split(" "):
        t=increment(t,key)
    return digest(t)

def plain(text):
    t={}
    for key in text.split(" "):
        t[key]=t.get(key,0)+1
    return sum(len(k)*v*v for k,v in t.items())

if __name__=="__main__":
    s=Path(sys.argv[2]).read_text()
    f={"Python":plain, "py-avl":avl}[sys.argv[1]]
    for _ in range(6):
        a=perf_counter_ns()
        answer=f(s)
        b=perf_counter_ns()
        print(answer,b-a)
