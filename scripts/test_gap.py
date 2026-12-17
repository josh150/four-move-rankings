"""Exact finite checks plus optional independent LPs for the four-move family."""
from itertools import product
import argparse

def machine(k):
    assert k>=1
    # (bit index, destination on 0, destination on 1). None means no transition.
    M={'S':(0,'S','A0')}
    for i in range(k):
        M[f'A{i}']=(i,f'D{i}',f'B{i}')
        M[f'B{i}']=(i,None,f'C{i}')
        M[f'C{i}']=(i+1,f'A{i}',None)
        M[f'D{i}']=(i,f'A{i+1}' if i+1<k else 'S',None)
    return M

def price(k):
    if k == 1: return 24
    if k == 2: return 33
    return 12*(1<<k)-3*k-11

def witness(k):
    if k == 1:
        return ([3,9], {'S':0,'A0':4,'B0':8,'C0':12,'D0':2},
                {'S':(3,2),'A0':(1,1),'B0':(0,3),'C0':(2,0),'D0':(3,0)})
    w=[4*(1<<i)-3 for i in range(k+1)]
    J={'S':0}
    R={'S':(3,2)}
    for i in range(k):
        a=2 if i<=1 else 0
        J.update({f'A{i}':a,f'B{i}':a+w[i]+1,f'C{i}':a+2*w[i]+2,
                  f'D{i}':2 if i==0 else 0})
        R.update({f'A{i}':(1,1), f'B{i}':(0,3), f'C{i}':(2,0),
                  f'D{i}':(4 if i==k-1 else 2,0)})
    return w,J,R

def edges(M):
    for q,(i,z,o) in M.items():
        for b,t in enumerate((z,o)):
            if t is not None: yield q,i,b,t

def length(k): return 3 if k == 1 else 4

def check(k):
    M=machine(k)
    w,J,R=witness(k)
    assert sum(map(abs,w))+max(J.values())-min(J.values())==price(k)
    assert {q for q,i,b,t in edges(M)}==set(M)
    for backward in (True,False):
        adj={q:[] for q in M}
        for q,i,b,t in edges(M): adj[t if backward else q].append(q if backward else t)
        seen=set()
        todo=['S']
        while todo:
            q=todo.pop()
            if q not in seen:
                seen.add(q)
                todo.extend(adj[q])
        assert seen==set(M)
    for q,i,b,t in edges(M):
        assert J[t]-J[q]+(1-2*b)*w[i]>=1
        for after in ([1-b] if M[t][0]==i else [0,1]):
            assert R[q][b]>=1+R[t][after]
    assert min(map(min,R.values()))==0 and max(map(max,R.values()))==length(k)

def longest(k):
    M=machine(k)
    worst=0
    for q,x in product(M,range(1<<(k+1))):
        steps=0
        while True:
            i,z,o=M[q]
            t=o if x>>i&1 else z
            if t is None:break
            q,x=t,x^(1<<i)
            steps+=1
            assert steps<=4
        worst=max(worst,steps)
    assert worst==length(k)
    return len(M)*(1<<(k+1))

def solve(k,whole):
    # Minimize H+B. Nonnegative scores are wlog by separate normalization.
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    M=machine(k)
    j={q:i for i,q in enumerate(M)}
    n=k+1
    size=1<<n if whole else 2*n
    m=len(j)
    H=m+size
    T=H+1
    length=T+(1 if whole else n)
    rows=[];cols=[];data=[];rhs=[]
    def add(terms,b=0):
        for i,v in terms:
            rows.append(len(rhs));cols.append(i);data.append(v)
        rhs.append(b)
    for a in j.values():add([(a,1),(H,-1)])
    for a in range(size):add([(m+a,1),(T+(0 if whole else a//2),-1)])
    for q,i,b,t in edges(M):
        def move(a,c):add([(j[q],1),(j[t],-1),(m+a,1),(m+c,-1)],-1)
        if whole:
            for x in range(1<<n):
                if (x>>i)&1==b:move(x,x^(1<<i))
        else:move(2*i+b,2*i+1-b)
    A=coo_matrix((data,(rows,cols)),shape=(len(rhs),length)).tocsr()
    res=linprog([0]*H+[1]*(length-H),A_ub=A,b_ub=rhs,method='highs')
    assert res.success and abs(res.fun-price(k))<1e-5, res.message
    return round(res.fun)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser=argparse.ArgumentParser()
    parser.add_argument('--lp',action='store_true')
    args=parser.parse_args()
    for k in [*range(1,101),500,1000]:check(k)
    print('Exact local checks passed for k=1..100, 500, 1000.')
    print('k   states  longest  formula  additive-LP  whole-field-LP')
    for k in range(1,14):
        print(k,longest(k),length(k),price(k),solve(k,False) if args.lp else '-',
              solve(k,True) if args.lp and k<=8 else '-',flush=True)
