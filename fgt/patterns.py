"""Complete anchored four-entry Nielsen pattern census in S5 and S6.

Scope: a distinguished long n-cycle at position 1; the other three entries
are nonidentity, with repetition (including long cycles) allowed. All ordered types
(including parity-obstructed and empty patterns) are recorded. The pure and
ordered-coloured components are classified separately.
"""
from array import array
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import permutations, product, combinations
from math import factorial
from pathlib import Path
import json,gzip
from fgt.separation import cycle_type
from fgt.nielsen import PURE_MOVES,invword,ident
from fgt.characters import produce,verify
from fgt.census import canonical_json,digest,group_id,serialized_profile

VERSION="fgt-anchored-patterns-v1"

def indices(bits):
    while bits:
        b=bits & -bits
        yield b.bit_length()-1
        bits-=b

def tail_mass(degrees):
    """Tail mass at degree k=1,...,D; weighted by Plancherel numerator."""
    out=[0]*(max(degrees)+1 if degrees else 1)
    for d in degrees:out[d]+=d*d
    for k in range(len(out)-2,0,-1):out[k]+=out[k+1]
    return tuple(out[1:])

def tail_dominates(a,b):
    """a >= b in every weighted upper tail, and strictly somewhere."""
    x,y=tail_mass(a),tail_mass(b);n=max(len(x),len(y))
    x=x+(0,)*(n-len(x));y=y+(0,)*(n-len(y))
    return all(u>=v for u,v in zip(x,y)) and any(u>v for u,v in zip(x,y))

def collision_kind(budget,p,q):
    """0 identical, 1 profile only, 2 local unique minimum, 3 uniform guard.
    2 is an exact local-criterion input, not a claim about an arbitrary beta
    rule or existence of spectral perimeter above two.
    """
    if p==q:return 0
    sizes=[r[2] for r in budget];m=min(sizes)
    if sizes.count(m)!=1:return 1
    k=sizes.index(m);a,b=p[k],q[k]
    if a==b:return 1
    guard=all(sum(d**3 for d in x[k])<sizes[j] or tail_dominates(ds,x[k])
              for x in (p,q) for j,ds in enumerate(x) if j!=k)
    if (tail_dominates(a,b) or tail_dominates(b,a)) and guard:return 3
    return 2

def coloured_words(pat):
    words=list(PURE_MOVES)
    for i,j in combinations(range(4),2):
        if pat[i]!=pat[j]:continue
        # Lift the transposition (i j), fixing all other labelled positions.
        w=tuple(2*k for k in range(i,j-1))
        word=w+(2*(j-1),)+tuple(reversed(w))
        for q in (word,invword(word)):
            if q not in words:words.append(q)
    return tuple(words)

class Engine:
    def __init__(self,n,certificates=None):
        if n not in (5,6):raise ValueError("unsupported n")
        self.n=n;self.P=list(permutations(range(n)));self.N=len(self.P);self.full=(1<<self.N)-1
        self.loc={p:i for i,p in enumerate(self.P)}
        self.M=[array('H',(self.loc[tuple(p[q[i]] for i in range(n))] for q in self.P)) for p in self.P]
        self.inv=[self.loc[tuple(p.index(i) for i in range(n))] for p in self.P]
        self.C=[array('H',(self.M[self.M[q][p]][self.inv[q]] for p in range(self.N))) for q in range(self.N)]
        self.types=[cycle_type(p) for p in self.P];self.classes=defaultdict(list)
        for i,k in enumerate(self.types):self.classes[k].append(i)
        self.cycle=self.loc[tuple(range(1,n))+(0,)]
        self.rot=[self.loc[tuple((i+k)%n for i in range(n))] for k in range(n)]
        self.normalizer={}
        for g in self.classes[(n,)]:
            q=[0]*n;x=0
            for k in range(n):q[x]=k;x=self.P[g][x]
            self.normalizer[g]=self.loc[tuple(q)]
        self.groups={};self.alias={};self.degrees={};self.certs={} if certificates is None else certificates
        self.producing=certificates is None;self.used_certs=set()
    def group(self,gs,left=False):
        gs=tuple(sorted(set(gs)));key=(gs,left)
        if key in self.groups:return self.groups[key]
        seen=1;todo=[0];M=self.M
        while todo:
            x=todo.pop()
            for g in gs:
                y=M[g][x] if left else M[x][g]
                b=1<<y
                if not seen&b:seen|=b;todo.append(y)
        self.groups[key]=seen
        return seen
    def pair(self,a,b):
        h=self.group((a,b))
        if h!=self.group((a,b),left=True):raise ValueError("independent pair closure mismatch")
        return h
    def canon_fixed(self,t):
        return min(tuple(self.C[q][p] for p in t) for q in self.rot)
    def canon(self,t):
        q=self.normalizer[t[1]]
        return self.canon_fixed(tuple(self.C[q][p] for p in t))
    def enumerate(self,pat,independent=False):
        other=sorted((0,2,3),key=lambda i:(len(self.classes[pat[i]]),i))
        d=other[-2 if independent else -1];i,j=[k for k in other if k!=d]
        st=set();M=self.M
        for a,b in product(self.classes[pat[i]],self.classes[pat[j]]):
            t=[0,self.cycle,0,0];t[i]=a;t[j]=b
            if independent:
                pre=post=0
                for v in t[:d]:pre=M[pre][v]
                for v in t[d+1:]:post=M[post][v]
                t[d]=M[self.inv[pre]][self.inv[post]]
            else:
                z=0
                for v in t[d+1:]+t[:d]:z=M[z][v]
                t[d]=self.inv[z]
            if self.types[t[d]]!=pat[d]:continue
            st.add(self.canon_fixed(t))
        # Check generation in opposite multiplication directions on the two enumerations.
        return tuple(t for t in sorted(st) if self.group(t,left=independent)==self.full)
    def conjugator(self,x,y):
        q=self.normalizer[x[1]]
        for r in self.rot:
            z=self.M[r][q]
            if tuple(self.C[z][p] for p in x)==y:return z
        raise ValueError("no normalization conjugator")
    def move(self,t,m):
        i=m//2;a,b=t[i:i+2]
        mid=(b,self.M[self.M[self.inv[b]][a]][b]) if m%2==0 else (self.M[self.M[a][b]][self.inv[a]],a)
        return t[:i]+mid+t[i+2:]
    def act(self,t,w):
        for m in w:t=self.move(t,m)
        return t
    def graph(self,states,words):
        pos={t:i for i,t in enumerate(states)}
        if len(pos)!=len(states):raise ValueError("duplicate state")
        edges=tuple(tuple(pos[self.canon(self.act(t,w))] for w in words) for t in states)
        inv_indices=[words.index(invword(w)) for w in words]
        for i,row in enumerate(edges):
            for m,j in enumerate(row):
                if edges[j][inv_indices[m]]!=i:raise ValueError("edge inverse mismatch")
        return edges
    def representative(self,h):
        if h in self.alias:return self.alias[h]
        els=list(indices(h));aliases={}
        for q,row in enumerate(self.C):
            u=sum(1<<row[i] for i in els)
            aliases.setdefault(u,q)
        rep=min(aliases);root_q=aliases[rep]
        # Every alias carries an explicit conjugator from rep.
        for u,q in aliases.items():
            r=self.M[q][self.inv[root_q]]
            self.alias[u]=(rep,r)
        return self.alias[h]
    def profile(self,h):
        rep,q=self.representative(h)
        # Recheck literal conjugation when this literal group is first accepted.
        if h in self.degrees:return self.degrees[h]
        if sum(1<<self.C[q][i] for i in indices(rep))!=h:raise ValueError("group conjugation mismatch")
        H=frozenset(self.P[i] for i in indices(rep));gid=group_id(H)
        if gid not in self.used_certs:
            if self.producing:
                c=produce(H);p=verify(H,c)
                if p is None:raise ValueError("character producer rejected")
                self.certs[gid]={"certificate":c,"profile":serialized_profile(p)}
            else:
                rec=self.certs[gid];p=verify(H,rec["certificate"])
                if p is None or serialized_profile(p)!=rec["profile"]:raise ValueError("class profile mismatch")
            self.used_certs.add(gid)
        ds=tuple(sorted(d for d,e in self.certs[gid]["certificate"]["blocks"]))
        if sum(d*d for d in ds)!=h.bit_count():raise ValueError("degree order")
        self.degrees[h]=ds
        return ds
    def row(self,t):
        a,b,c,d=t; pairs=[(self.pair(a,b),self.pair(c,d)),(self.pair(a,c),self.pair(b,d)),(self.pair(a,d),self.pair(b,c))]
        budget=[];p=[]
        for x,y in pairs:
            h=x&y;m=h.bit_count();A=x.bit_count();B=y.bit_count()
            if m<1 or (A*B)%m:raise ValueError("invalid group product cardinality")
            budget.append((A,B,m,A*B//m));p.append(self.profile(h))
        return tuple(budget),tuple(p)

def components(edges):
    left=set(range(len(edges)));out=[]
    while left:
        start=min(left);parent={start:None};todo=deque([start])
        while todo:
            i=todo.popleft()
            for m,j in enumerate(edges[i]):
                if j not in parent:parent[j]=(i,m);todo.append(j)
        if not set(parent)<=left:raise ValueError("not a component partition")
        # Source-bound paths: parent precedes each child in traversal order,
        # and the edge is literal. Closure follows from exhausting adjacency.
        for i,edge in parent.items():
            if edge is None:
                if i!=start:raise ValueError("bad root")
            elif edges[edge[0]][edge[1]]!=i:raise ValueError("bad path")
            if any(j not in parent for j in edges[i]):raise ValueError("open component")
        left-=set(parent);out.append(parent)
    return tuple(out)

def classify_component(parent,rows):
    same=defaultdict(dict); best=0;witness=None
    for i in sorted(parent):
        b,p=rows[i]
        for q,j in same[b].items():
            kind=collision_kind(b,p,q)
            if kind>best:best=kind;witness=(j,i,kind)
        same[b].setdefault(p,i)
    return best,witness

def root_path(parent,i):
    rev=[]
    while parent[i] is not None:
        i,m=parent[i];rev.append(m)
    return tuple(reversed(rev))

def graph_summary(comp,rows,words):
    cats=[0]*4;best=0;witness=None; witness_word=None;detail=[]
    for parent in comp:
        k,w=classify_component(parent,rows);cats[k]+=1
        detail.append([min(parent),len(parent),k,w])
        if k>best:
            best=k;witness=w
            i,j,_=w
            pi=tuple(m for s in root_path(parent,i) for m in words[s])
            pj=tuple(m for s in root_path(parent,j) for m in words[s])
            witness_word=invword(pi)+pj
    return {"component_sizes":sorted(map(len,comp)),"component_categories":cats,"category":best,
            "witness":witness,"witness_word":witness_word,"component_digest":digest(detail),
            "paths_digest":digest([[[i,parent[i]] for i in sorted(parent)] for parent in comp])}

def census(n,certificates=None,progress=False):
    e=Engine(n,certificates); types=sorted(k for k in e.classes if k!=(1,)*n); records=[]
    for pattern_i,(a,b,c) in enumerate(product(types,repeat=3)):
        pat=(a,(n,),b,c);odd=sum(n-len(x) for x in pat)%2
        if odd:
            records.append({"pattern":pat,"parity_obstructed":1,"states":0})
            continue
        states=e.enumerate(pat)
        if states!=e.enumerate(pat,independent=True):raise ValueError("independent census disagreement")
        if not states:
            records.append({"pattern":pat,"parity_obstructed":0,"states":0})
            continue
        rows=tuple(e.row(t) for t in states)
        words=coloured_words(pat)
        col=e.graph(states,words);pure=tuple(r[:len(PURE_MOVES)] for r in col)
        pc=components(pure);cc=components(col)
        ps,cs=graph_summary(pc,rows,PURE_MOVES),graph_summary(cc,rows,words)
        out={"pattern":pat,"parity_obstructed":0,"states":len(states),
             "state_digest":digest([tuple(e.P[g] for g in t) for t in states]),
             "row_digest":digest(rows),"pure_edge_digest":digest(pure),"coloured_edge_digest":digest(col),
             "pure":ps,"coloured":cs}
        for name,v in (("pure",ps),("coloured",cs)):
            if v["witness"] is not None:
                i,j,k=v["witness"]
                x,y=states[i],states[j]
                raw=e.act(x,v["witness_word"])
                q=e.conjugator(raw,y)
                if e.canon(raw)!=y:raise ValueError("bad literal witness path")
                out[name+"_example"]=[tuple(e.P[g] for g in x),tuple(e.P[g] for g in y),rows[i],rows[j],v["witness_word"],e.P[q]]
        records.append(out)
        if progress and pattern_i%50==0:print("progress",n,pattern_i,len(e.used_certs),flush=True)
    if e.used_certs!=set(e.certs):raise ValueError("unused or missing degree certificates")
    return {"version":VERSION,"n":n,"patterns":records,"characters":e.certs}

def summary(data):
    rows=data["patterns"];s={"n":data["n"],"patterns":len(rows),"parity_obstructed":sum(r["parity_obstructed"] for r in rows),
        "nonempty":sum(r["states"]>0 for r in rows),"states":sum(r["states"] for r in rows),
        "character_groups":len(data["characters"])}
    for mode in ("pure","coloured"):
        s[mode+"_pattern_categories"]=[sum(r["states"]>0 and r[mode]["category"]==k for r in rows) for k in range(4)]
        s[mode+"_component_categories"]=[sum(r[mode]["component_categories"][k] for r in rows if r["states"]) for k in range(4)]
    return s

def exact_pattern_tree(x,allow_absent=False):
    """Permit null only for explicit absent witness/path fields; no floats/bools."""
    if x is None:return allow_absent
    if type(x) in (str,int):return True
    if type(x) is list:return all(exact_pattern_tree(v) for v in x)
    if type(x) is dict:return all(type(k) is str and exact_pattern_tree(v,k in ("witness","witness_word")) for k,v in x.items())
    return False

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument("--produce",action="store_true");p.add_argument("--directory",default="data");p.add_argument("--n",type=int,choices=(5,6));p.add_argument("--progress",action="store_true");args=p.parse_args()
    for n in (args.n,) if args.n else (5,6):
        path=Path(args.directory)/f"anchored-patterns-s{n}-v1.json.gz"
        if args.produce:
            d=census(n,progress=args.progress);path.write_bytes(gzip.compress((canonical_json(d)+"\n").encode(),mtime=0))
        else:
            d=json.loads(gzip.decompress(path.read_bytes()))
            if not exact_pattern_tree(d) or d["version"]!=VERSION or d["n"]!=n:raise ValueError("wrong data scope")
            actual=census(n,d["characters"],args.progress)
            if canonical_json(actual)!=canonical_json(d):raise ValueError("census or certificate mismatch")
        s=summary(d);s["sha256"]=digest(d);print(json.dumps(s,sort_keys=True),flush=True)

if __name__=="__main__":main()
