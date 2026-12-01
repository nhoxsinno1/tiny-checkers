import json,os,urllib.request as u
E=os.environ.get("MAKEFUN_ENV_URL")or exit()
Y=100000;F="abcdefgh";D=[1,1,-1,-1];G=[-1,1,-1,1];T=[-1]*128
V=[0,0,2,4,7,11,16,0];P=[0]*32;C=[0]*32;A=[]
for s in range(32):
 r=s>>2;f=(s&3)*2+(r&1);A.append(F[f]+str(r+1))
 for d in range(4):
  a=r+D[d];b=f+G[d]
  if 0<=a<8 and 0<=b<8:T[s*4+d]=a*4+(b>>1)
 P[s]=V[r]+(3 if 2<=r<=5 and 2<=f<=5 else 0)-(f in(0,7))+(8 if r==0 and f in(2,6)else 4 if r==0 and f==4 else 0);C[s]=3*(min(f,7-f)+min(r,7-r))-6
J=[T[T[i]*4+(i&3)]if T[i]>=0 else-1 for i in range(128)]
B=W=K=I=X=GP=PC=0;U=[];TT={};PN=[];n=AB=0
def pa(p):
 global B,W,K,I,X
 f=p.split();B=W=K=0
 for i,c in enumerate(f[0]):
  if c==".":continue
  v=1<<i
  if c in"bB":B|=v
  else:W|=v
  if c<"a":K|=v
 I=0 if f[1]=="b" else 1;X=int(f[2])
def jm(st,sq,kg,a,b,oc,th,tk,cr,ms,cs,ps,n):
 an=0
 for d in range(a,b+1):
  ld=J[sq*4+d]
  if ld<0 or(oc>>ld)&1:continue
  md=T[sq*4+d]
  if not(th>>md)&1:continue
  an=1;t=tk|(1<<md)
  if not kg and(cr>>ld)&1:
   ms.append(st|(ld<<5)|1024);cs.append(t)
   if ps is not None:ps.append("".join(A[x] for x in PN)+A[ld])
   n+=1
  else:
   PN.append(ld)
   n=jm(st,ld,kg,a,b,oc^(1<<md),th^(1<<md),t,cr,ms,cs,ps,n)
   PN.pop()
 if not an and tk:
  ms.append(st|(sq<<5));cs.append(tk)
  if ps is not None:ps.append("".join(A[x] for x in PN))
  n+=1
 return n
def gn(ms,cs,ps=None):
 oc=B|W;us=(B,W)[I];th=(W,B)[I];cr=(0xF0000000,15)[I];n=0;u=us
 while u:
  l=u&-u;sq=l.bit_length()-1;u^=l;kg=(K>>sq)&1
  a,b=(0,3)if kg else((0,1)if I==0 else(2,3));PN[:]=[sq]
  n=jm(sq,sq,kg,a,b,oc^l,th,0,cr,ms,cs,ps,n)
 if n:return n
 u=us
 while u:
  l=u&-u;sq=l.bit_length()-1;u^=l;kg=(K>>sq)&1
  a,b=(0,3)if kg else((0,1)if I==0 else(2,3))
  for d in range(a,b+1):
   t=T[sq*4+d]
   if t<0 or(oc>>t)&1:continue
   ms.append(sq|(t<<5)|1024*(not kg and(cr>>t)&1));cs.append(0)
   if ps is not None:ps.append(A[sq]+A[t])
   n+=1
 return n
def mk(m,c):
 global B,W,K,I,X,GP
 f=m&31;t=(m>>5)&31;U.append((B,W,K,I,X,GP));k=K&~c
 if I:B&=~c;W^=(1<<f)|(1<<t)
 else:W&=~c;B^=(1<<f)|(1<<t)
 k^=(1<<f)|(1<<t)if(k>>f)&1 else((1<<t)if m>>10 else 0)
 K=k;X=0 if c else X+1;I^=1;GP+=1
def ev():
 mt=ps=0;oc=B|W;u=oc
 while u:
  l=u&-u;s=l.bit_length()-1;u^=l;k=(K>>s)&1
  if(B>>s)&1:mt+=100+30*k;ps+=(P,C)[k][s]
  else:mt-=100+30*k;ps-=(P,C)[k][31-s]
 pc=oc.bit_count();sc=mt+ps+mt*(24-pc)//96
 return sc if I==0 else-sc
def sr(d,al,be,pl):
 global n,AB,B,W,K,I,X,GP
 n+=1
 if n>=16000:AB=1;return 0
 if X>=40 or GP>=PC:return 0
 ky=(B,W,K,I,X,GP);e=TT.get(ky);tm=-1;tc=0
 if e and e[1]>=d and(e[2]==1 or(e[0]>=be if e[2]==2 else e[0]<=al)):return e[0]
 ms=[];cs=[];nn=gn(ms,cs)
 if nn==0:return-Y+pl
 if d<=0 and not cs[0]:return ev()
 if e:tm=e[3];tc=e[4]
 ks=sorted(range(nn),key=lambda i:(ms[i]==tm and cs[i]==tc,cs[i].bit_count(),(ms[i]>>10)&1),reverse=True)
 bt=-Y-1;a0=al
 for px,i in enumerate(ks):
  m=ms[i];c=cs[i];mk(m,c)
  if not(c or(m>>10))and d>3 and px>2:
   sc=-sr(d-3,-be,-al,pl+1)
   if not AB and sc>al:sc=-sr(d-1,-be,-al,pl+1)
  else:sc=-sr(d-1,-be,-al,pl+1)
  B,W,K,I,X,GP=U.pop()
  if AB:return 0
  if sc>bt:bt=sc;bm=m;bc=c
  if sc>al:al=sc
  if al>=be:break
 TT[ky]=(bt,d,1+(bt>=be)+2*(bt<=a0),bm,bc)
 return bt
def rt(ms,cs):
 global n,AB,TT,B,W,K,I,X,GP
 TT={};nn=len(ms);od=[*range(nn)];bt=0;n=0
 for d in range(1,65):
  AB=0;al=-Y-1;sc=[0]*nn
  for ix in od:
   m=ms[ix];c=cs[ix];mk(m,c);s=-sr(d-1,-Y-1,-al,1);B,W,K,I,X,GP=U.pop()
   if AB:break
   sc[ix]=s
   if s>al:al=s
  if AB:break
  od.sort(key=lambda i:-sc[i]);bt=od[0]
 return bt
def ch(lg):
 ms=[];cs=[];ps=[];nn=gn(ms,cs,ps)
 if nn==0:return lg[0]
 if nn==1:return ps[0]
 try:
  bi=rt(ms,cs);mv=ps[bi]
 except Exception:mv=ps[0]
 return mv if mv in lg else lg[0]
def po(p,b):return json.load(u.urlopen(u.Request(E+p,data=json.dumps(b).encode())))
def mn():
 global GP,PC
 while 1:
  g=po("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   pa(g["position"]);GP=g["plies"];PC=g["max_plies"];lg=g["legal_moves"];mv=ch(lg)
   g=po("/move",{"game":g["game"],"move":mv})
mn()
