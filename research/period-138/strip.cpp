/* Exhaustive search for periodic turn words of Langton's ant with drift v=(a,b) and period exactly P.
 *
 * usage: strip a b P [CF] [options]
 *   CF              the + side is listed up to CF visits, the - side up to P-CF-1 (default P/2)
 *   --rows L        only words on at least L rows (row = coordinate across v) need be found
 *   --maxrows L     only words on at most L rows need be found
 *   --stage C       first list all halves with <= C visits and use them to sharpen the lower bounds
 *                   (repeat with growing C)
 *   --bound N       lower bounds are only computed up to N (saves memory, weaker pruning)
 *   --all           do not merge equal states (then every word is found, not just one per state)
 *   --list          --all, and print all words as "CYC word"
 *   --free          first read of a cell may be black (any periodic background); for controls
 *   --max-states N  abort above N stored states
 * Output: words, then COMPLETE.  Every cap prints ABORT and exits with code 3; nothing is cut silently.
 *
 * Method.  Work on the cylinder Z^2/<v>.  Its cells are added one at a time, row by row, from both
 * sides.  What matters is the cut: for each cut edge the crossings in time order, which entering
 * crossing leads to which leaving crossing (with its shift in periods), and time bounds
 * M[e][f] = best known upper bound of time(e)-time(f).  Times are steps for the fixed period P: a
 * visit takes 1 step, two visits of a cell are >= 4 steps apart, a shift by one period is P steps.
 * M is closed under (min,+); a negative cycle is a contradiction.  A - half is joined to a + half
 * with the same cut and visits adding up to P; a word is one loop of total shift 1.
 * Lower bounds for the missing half come from crossing counts only (makeBound).
 */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <algorithm>
using namespace std;
#ifndef RSZ
#define RSZ 48   /* rows that the bound table can tell apart */
#endif
typedef unsigned char u8; typedef signed char i8;
typedef int16_t i16;
static const int INF=30000, MAXN=125;     /* INF: no relation known; MAXN: crossings on a cut */
static int A,B_,G,PMAX,CF; static bool FREE_=false,ALL=false,LIST=false; static size_t MAXST=60000000;static int BLIM=0;
static int ux,uy,wx,wy;                   /* cell (T,i) = T*u + i*w,  w=v/G */
static int step_t[4],step_c[4];           /* E N W S: change of T and i */
static const int DX[4]={1,0,-1,0},DY[4]={0,1,0,-1};
static int fdiv(int a,int b){int q=a/b;return (a%b&&((a<0)!=(b<0)))?q-1:q;}
static int md(int a,int b){return a-b*fdiv(a,b);}
struct Nb{int n,q;};
static Nb nb(int n,int d){int T=fdiv(n,G),i=md(n,G)+step_c[d];
  return {(T+step_t[d])*G+md(i,G),fdiv(i,G)};}
static int parity(int n){int T=fdiv(n,G),i=md(n,G);return md(T*(ux+uy)+i*(wx+wy),2);}
/* parity 0 = cell entered horizontally ("H"), left vertically */
struct Edge{int c,ax;};                   /* undirected edge from class c to its E/N neighbour */
static void die(const char*s){fprintf(stderr,"ABORT %s\n",s);printf("ABORT %s\n",s);exit(3);}

struct St{ int ne,n; u8 cnt[10]; u8 to[MAXN]; i8 sh[MAXN]; i16 M[MAXN][MAXN]; };
/* events are numbered edge by edge; to[e]=255 if e leaves the processed side */
struct Tab{ vector<u8> arena; vector<size_t> off; vector<uint32_t> ht; size_t mask;
  vector<int> par; vector<uint32_t> bits; vector<u8> cost,pos,nv; vector<int> absn;};
static int PER,LMIN=0,LMAX=0,JC=0; /* only words visiting LMIN..LMAX rows need be found (0: no limit) */
/* first byte of a state: pos + PER*depth; depth = rows started since the wall, including the row of
 * the next cell; capped at JC, where JC then stands for "JC or more" */
static int rowsAfter(int dir,int n,int dep){ /* cell n has just been processed; next is n+dir */
  int l=md(n+dir,G);return (dir>0?l==0:l==G-1)?min(dep+1,JC):dep;} /* next cell opens a new row */
struct Side{ int dir; Tab t; vector<vector<Edge>> cut; vector<vector<int>> bucket;
  bool done(int c,int n)const{return dir>0? c<n : c>n;} };
static uint64_t hs(const u8*p,size_t l){uint64_t h=1469598103934665603ull;for(size_t i=0;i<l;i++){h^=p[i];h*=1099511628211ull;}h^=h>>29;h*=0x9E3779B97F4A7C15ull;return h^(h>>32);}
/* cut before position n (n = next cell to process) for a side */
static vector<Edge> cutEdges(int dir,int n){vector<Edge> r;int K=(abs(A)+abs(B_)+2)*G+2*G;
  for(int c=n-K;c<=n+K;c++)for(int ax=0;ax<2;ax++){int o=nb(c,ax).n;
    bool p=dir>0?c<n:c>n,q=dir>0?o<n:o>n;if(p!=q)r.push_back({c-n,ax});}
  return r;}
static size_t enc(const St&s,int pos,int cost,u8*b){size_t l=0;b[l++]=pos;b[l++]=cost;b[l++]=s.ne;b[l++]=s.n;
  for(int i=0;i<s.ne;i++)b[l++]=s.cnt[i];
  /* only entering events are written: leaving ones are a fixed time later */
  int en[MAXN],m=0;for(int i=0;i<s.n;i++)if(s.to[i]!=255)en[m++]=i;
  auto put=[&](int v){i16 x=v;memcpy(b+l,&x,2);l+=2;};
  for(int i=0;i<m;i++){int e=en[i],f=s.to[e];b[l++]=e;b[l++]=f;b[l++]=(u8)s.sh[e];put(s.M[e][f]);if(s.M[e][f]!=-s.M[f][e])die("arc");}
  size_t bm=l;l+=(m*m+7)/8;memset(b+bm,0,l-bm); /* bitmap of known entries, then their values */
  for(int i=0,t=0;i<m;i++)for(int j=0;j<m;j++,t++)if(i!=j&&s.M[en[i]][en[j]]<INF){b[bm+t/8]|=1<<(t&7);put(s.M[en[i]][en[j]]);}
  return l;}
static void dec(const u8*b,St&s,int&pos,int&cost){size_t l=0;pos=b[l++];cost=b[l++];s.ne=b[l++];s.n=b[l++];
  for(int i=0;i<s.ne;i++)s.cnt[i]=b[l++];
  int m=s.n/2,en[MAXN],ex[MAXN],len[MAXN];for(int i=0;i<s.n;i++)s.to[i]=255;
  auto get=[&]{i16 x;memcpy(&x,b+l,2);l+=2;return (int)x;};
  for(int i=0;i<m;i++){en[i]=b[l++];ex[i]=b[l++];s.to[en[i]]=ex[i];s.sh[en[i]]=(i8)b[l++];len[i]=get();}
  const u8*bm=b+l;l+=(m*m+7)/8;
  for(int i=0,t=0;i<m;i++)for(int j=0;j<m;j++,t++){int d=i==j?0:(bm[t/8]>>(t&7)&1)?get():INF;
    s.M[en[i]][en[j]]=d;                       /* t(en i)-t(en j)<=d ; t(ex)=t(en)-len */
    bool z=d>=INF;s.M[ex[i]][en[j]]=z?INF:d-len[i];s.M[en[i]][ex[j]]=z?INF:d+len[j];s.M[ex[i]][ex[j]]=z?INF:d-len[i]+len[j];}}
static int insert(Tab&t,const u8*b,size_t l,int par,uint32_t bits,int nv,int absn){
  if(ALL){if(t.off.empty())t.off.push_back(0);}else{
  if(t.ht.empty()){t.ht.assign(1<<20,0xffffffffu);t.mask=(1<<20)-1;t.off.push_back(0);}
  if(t.par.size()*2>t.mask){size_t m=(t.mask+1)*2;vector<uint32_t> h(m,0xffffffffu);
    for(size_t i=0;i<t.par.size();i++){size_t k=hs(&t.arena[t.off[i]],t.off[i+1]-t.off[i])&(m-1);while(h[k]!=0xffffffffu)k=(k+1)&(m-1);h[k]=i;}
    t.ht.swap(h);t.mask=m-1;}
  size_t k=hs(b,l)&t.mask;
  while(t.ht[k]!=0xffffffffu){size_t i=t.ht[k];if(t.off[i+1]-t.off[i]==l&&!memcmp(&t.arena[t.off[i]],b,l))return -1;k=(k+1)&t.mask;}
  t.ht[k]=t.par.size();}
  int id=t.par.size();if((size_t)id>=MAXST)die("state cap");
  t.arena.insert(t.arena.end(),b,b+l);t.off.push_back(t.arena.size());
  t.par.push_back(par);t.bits.push_back(bits);t.cost.push_back(b[1]);t.pos.push_back(b[0]);t.nv.push_back(nv);t.absn.push_back(absn);return id;}

static map<int,long> found; static map<int,string> example;static map<int,set<string>> cyc;
static uint64_t nPlan=0,nNode=0,nExp=0,nJoinTry=0,nJoinOK=0;

static inline void relax(i16*__restrict x,const i16*__restrict y,int a_,int N){ /* x=min(x,a+y). Known entries are checked to stay within +-14000, so sums fit in 16 bits */
  const i16 a=a_;i16 lo=0,hi=0;
  for(int j=0;j<N;j++){i16 b=y[j],t=(i16)(uint16_t)((uint16_t)a+(uint16_t)b);t=b>=INF?(i16)INF:t;i16 o=x[j],m=t<o?t:o;x[j]=m;lo=m<lo?m:lo;i16 g=m>=INF?(i16)0:m;hi=g>hi?g:hi;}
  if(lo<-14000||hi>14000)die("range");}
/* process cell n on top of state s (cut before n); call out(new state, visits, bits, complete) */
template<class Q,class F> static void expand(const Side&S,const St&s,int n,int maxv,Q pre,F out){
  int pn=md(n,PER);const vector<Edge>&oc=S.cut[pn];const vector<Edge>&nc=S.cut[md(n+S.dir,PER)];
  /* local ports: port d = edge towards neighbour d; event shift = translate of the edge rep */
  struct Port{int old,nw,q,isold,base,cnt;}P[4];
  int obase[12],k=0;for(size_t i=0;i<oc.size();i++){obase[i]=k;k+=s.cnt[i];}
  for(int d=0;d<4;d++){int c,ax=d&1,q;if(d<2){c=n;q=0;}else{Nb x=nb(n,d);c=x.n;q=x.q;}
    P[d].old=P[d].nw=-1;P[d].q=q;
    for(size_t i=0;i<oc.size();i++)if(oc[i].c+n==c&&oc[i].ax==ax)P[d].old=i;
    for(size_t i=0;i<nc.size();i++)if(nc[i].c+n+S.dir==c&&nc[i].ax==ax)P[d].nw=i;
    if((P[d].old<0)==(P[d].nw<0))die("port");
    P[d].isold=P[d].old>=0;P[d].cnt=P[d].isold?s.cnt[P[d].old]:0;P[d].base=P[d].isold?obase[P[d].old]:0;}
  bool H=parity(n)==0;
  /* in ports: H: 0: moving E, from W neighbour (port 2); 1: moving W, from E neighbour (port 0)
               V: 0: moving N, from S neighbour (port 3); 1: moving S, from N neighbour (port 1) */
  int inp[2]={H?2:3,H?0:1};
  /* out port by [in][black]: right turn on white, left on black */
  int outp[2][2]; if(H){outp[0][0]=3;outp[0][1]=1;outp[1][0]=1;outp[1][1]=3;}
                  else {outp[0][0]=0;outp[0][1]=2;outp[1][0]=2;outp[1][1]=0;}
  for(int first=0;first<(FREE_?2:1);first++){
  int use[4]={0,0,0,0};int seqi[256];
  
  int rem[2][2];int tgt[4],V=0; /* target use of each port, visits */
  int ce[80],cs[80]; /* chain of old events at this cell and the least time (from the first arrival) at which each happens */
  auto rec=[&](auto&&self,int v,uint32_t bits,int nce,int tm,int lq)->void{ /* tm: least time of last event, lq: its shift */
    if(v==V){
      /* build the new state */
      nExp++;
      static St r;int N0=s.n;
      /* temp numbering: old events 0..N0-1, new-port events follow */
      int tb[4];int N=N0;for(int d=0;d<4;d++)if(!P[d].isold){tb[d]=N;N+=use[d];}else tb[d]=P[d].base;
      if(N>2*MAXN)die("too many crossings");
      int to[2*MAXN],sh[2*MAXN];for(int i=0;i<N;i++){to[i]=-1;if(i<N0&&s.to[i]!=255){to[i]=s.to[i];sh[i]=s.sh[i];}}
      /* An old arc has a known length, and a visit takes one step.  So events come in rigid groups:
       * time(event) = time(group) + off.  D[a][b] is the best upper bound for time(a)-time(b), groups only. */
      static i16 D[2*MAXN][2*MAXN];int va[2*MAXN],off[2*MAXN],en[2*MAXN],nv_=0;for(int i=0;i<N;i++)va[i]=-1;
      for(int i=0;i<N0;i++)if(s.to[i]!=255){int f=s.to[i];en[nv_]=i;va[i]=nv_;off[i]=0;va[f]=nv_++;off[f]=s.M[f][i];}
      int no=nv_;
      { int cu[4]={0,0,0,0};for(int j=0;j<v;j++){int in=seqi[j],col=(first+j)&1;int p=inp[in],o=outp[in][col];int e=tb[p]+cu[p]++,f=tb[o]+cu[o]++;
          if(va[e]<0){va[e]=nv_++;off[e]=0;}
          if(va[f]<0){va[f]=va[e];off[f]=off[e]+1+PMAX*(P[p].q-P[o].q);if(abs(off[f])>14000)die("range");}}}
      for(int i=0;i<nv_;i++)for(int j=0;j<nv_;j++)D[i][j]=(i<no&&j<no)?s.M[en[i]][en[j]]:(i==j?0:INF);
      int cu[4]={0,0,0,0};int last=-1,lq=0;bool ok=true;
      vector<int> chain;
      auto le=[&](int x,int y,int w){int a=va[x],b=va[y];w+=off[y]-off[x]; /* time(x)-time(y)<=w */
        if(a==b){if(w<0)ok=false;}else if(w<D[a][b]){if(w<-14000||w>14000)die("range");D[a][b]=w;}};
      for(int j=0;j<v;j++){int in=seqi[j],col=(first+j)&1;int p=inp[in],o=outp[in][col];
        int e=tb[p]+cu[p]++,f=tb[o]+cu[o]++;
        if(last>=0)le(last,e,(P[p].q-lq)*PMAX-3);
        int w=P[o].q-P[p].q,z=w*PMAX-1;le(e,f,z);le(f,e,-z);
        if(to[e]!=-1)die("succ");to[e]=f;sh[e]=w;last=f;lq=P[o].q;
        chain.push_back(va[e]);chain.push_back(va[f]);}
      /* closure: old D is closed, so only groups met at this cell need to be pivots */
      static bool pv[2*MAXN];memset(pv,0,sizeof pv);
      for(int c:chain){if(!ok)break;if(pv[c])continue;pv[c]=true;if(D[c][c]<0){ok=false;break;}
        for(int i=0;i<nv_;i++){int a=D[i][c];if(a>=INF||i==c)continue;
          relax(D[i],D[c],a,nv_);if(D[i][i]<0){ok=false;break;}}
      }
      if(ok){
        /* new cut numbering */
        int mp[2*MAXN],M2=0;vector<int> inv;for(int i=0;i<N;i++)mp[i]=-1;
        r.ne=nc.size();
        for(size_t i=0;i<nc.size();i++){int b=-1,c=0;
          for(int d=0;d<4;d++)if(P[d].nw==(int)i){b=tb[d];c=use[d];}
          if(b<0){for(size_t j=0;j<oc.size();j++)if(oc[j].c+n==nc[i].c+n+S.dir&&oc[j].ax==nc[i].ax){b=obase[j];c=s.cnt[j];}
            if(b<0)die("edge");}
          r.cnt[i]=c;for(int j=0;j<c;j++){mp[b+j]=M2++;inv.push_back(b+j);}}
        if(M2>MAXN)die("too many crossings on a cut");
        r.n=M2;
        /* entering events: those with a successor that are no one's successor */
        static bool istarget[2*MAXN],seen[2*MAXN];memset(istarget,0,sizeof istarget);memset(seen,0,sizeof seen);
        for(int i=0;i<N;i++)if(to[i]>=0)istarget[to[i]]=true;
        for(int i=0;i<M2;i++)r.to[i]=255;
        for(int i=0;i<N;i++)if(to[i]>=0&&!istarget[i]){int e=i,q=0;seen[e]=true;while(to[e]>=0){q+=sh[e];e=to[e];seen[e]=true;}
          if(mp[i]<0||mp[e]<0)die("dangling");r.to[mp[i]]=mp[e];r.sh[mp[i]]=q;}
        int loops=0,lq2=0;for(int i=0;i<N;i++)if(!seen[i]&&to[i]>=0){loops++;int e=i;do{seen[e]=true;lq2+=sh[e];e=to[e];}while(e!=i);}
        if(loops){ if(M2==0&&loops==1&&lq2==1)out(r,v,bits,first,true); }
        else{
          for(int i=0;i<M2;i++){int x=inv[i];const i16*d=D[va[x]];for(int j=0;j<M2;j++){int y=inv[j],t=d[va[y]];r.M[i][j]=t>=INF?INF:t+off[x]-off[y];}}
          out(r,v,bits,first,false);}
      }
    }
    if(v==V)return;
    int col=(first+v)&1;
    for(int in=0;in<2;in++){int p=inp[in],o=outp[in][col];
      if(!rem[col][in])continue;
      /* quick order test: the i-th and j-th events of this cell are at least cs[j]-cs[i] apart */
      nNode++;int k=nce;bool ok=true;int t1=v?tm+3-(P[p].q-lq)*PMAX:0,t2=t1+1-(P[o].q-P[p].q)*PMAX;
      if(P[p].isold){int e=P[p].base+use[p];for(int i=0;i<k&&ok;i++)if((int)s.M[e][ce[i]]<t1-cs[i])ok=false;if(!ok)continue;ce[k]=e;cs[k++]=t1;}
      if(P[o].isold){int e=P[o].base+use[o];for(int i=0;i<k&&ok;i++)if((int)s.M[e][ce[i]]<t2-cs[i])ok=false;if(!ok)continue;ce[k]=e;cs[k++]=t2;}
      rem[col][in]--;use[p]++;use[o]++;seqi[v]=in;
      self(self,v+1,bits|(uint32_t)in<<v,k,t2,P[o].q);
      rem[col][in]++;use[p]--;use[o]--;}
  };
  /* choose counts first: v visits, a white and b black ones through in port 0 */
  u8 nv[10];
  for(size_t i=0;i<nc.size();i++){nv[i]=0;for(size_t j=0;j<oc.size();j++)if(oc[j].c==nc[i].c+S.dir&&oc[j].ax==nc[i].ax)nv[i]=s.cnt[j];}
  bool known=P[0].isold||P[1].isold||P[2].isold||P[3].isold; /* then b is determined by a */
  auto lo=[&](int a,int V,int W,int K){const Port&x=P[inp[0]],&y=P[inp[1]],&z=P[outp[0][0]],&w=P[outp[1][0]];
    return x.isold?x.cnt-a:y.isold?V-y.cnt-a:z.isold?a+K-z.cnt:w.isold?w.cnt-W+a:0;};
  int minv=0;for(int d=0;d<4;d++)if(P[d].isold)minv=max(minv,P[d].cnt);
  for(V=minv;V<=maxv;V++){if(V==0&&first)continue;int W=first?V/2:(V+1)/2,K=V-W;
    for(int a=0;a<=W;a++)for(int b=lo(a,V,W,K),be=known?min(b,K):K;b<=be;b++){if(b<0)break;
      tgt[inp[0]]=a+b;tgt[inp[1]]=V-a-b;tgt[outp[0][0]]=a+K-b;tgt[outp[1][0]]=W-a+b;
      bool ok=true;for(int d=0;d<4&&ok;d++)if(P[d].isold){if(P[d].cnt!=tgt[d])ok=false;}else nv[P[d].nw]=tgt[d];
      if(!ok||!pre(nv,V))continue;
      if(V>31)die("more than 31 visits to a cell");
      rem[0][0]=a;rem[0][1]=W-a;rem[1][0]=b;rem[1][1]=K-b;
      rec(rec,0,0,0,0,0);nPlan++;}}
  }
}
/* rebuild the word from per-cell visit sequences and re-simulate */
struct Rec{int n;int v;uint32_t bits;int first;};
static void history(const Side&S,int id,vector<Rec>&h){ /* cells of a stored state, relative */
  while(id>=0){int n=S.t.absn[id];h.push_back({n-S.dir,(int)S.t.nv[id]&63,S.t.bits[id],S.t.nv[id]>>6});id=S.t.par[id];}}
static bool simulate(const vector<Rec>&h,int P,string&w){
  /* each class has a visit list; follow the path: at a class the visits to a translate happen in order.
     Local successor: leaving visit j of class c through port o as its k-th use -> k-th use of that port at the neighbour */
  map<int,const Rec*> m;for(auto&r:h)if(r.v)m[r.n]=&r;
  if(m.empty())return false;int c=m.begin()->first,j=0;long x=0,y=0;int steps=0;int c0=c;w="";
  auto info=[&](const Rec*r,int j,int&hd,int&col,int&kin,int&kout,int&hout){bool H=parity(r->n)==0;int ci[4]={0},co[4]={0};
    for(int i=0;i<=j;i++){int in=r->bits>>i&1;col=(r->first+i)&1;hd=H?(in?2:0):(in?3:1);hout=col?(hd+1)&3:(hd+3)&3;kin=ci[hd]++;kout=co[hout]++;}};
  do{const Rec*r=m[c];int hd,col,ki,ko,ho;info(r,j,hd,col,ki,ko,ho);w+=col?'1':'0';steps++;
    int c2=nb(c,ho).n;x+=DX[ho];y+=DY[ho];if(!m.count(c2))return false;const Rec*r2=m[c2];int f=-1;
    for(int i=0;i<r2->v;i++){int a,b,ki2,ko2,h2;info(r2,i,a,b,ki2,ko2,h2);if(a==ho&&ki2==ko){f=i;break;}}
    if(f<0)return false;c=c2;j=f;}while((c!=c0||j!=0)&&steps<=P);
  if(steps!=P||x!=A||y!=B_)return false;
  /* direct check of the word: alternation per cell over all translates */
  vector<long> px(P),py(P);x=y=0;{bool H=parity(c0)==0;int in=m[c0]->bits&1;int hd=H?(in?2:0):(in?3:1);int h2=hd;
    for(int i=0;i<P;i++){px[i]=x;py[i]=y;h2=w[i]=='1'?(h2+1)&3:(h2+3)&3;x+=DX[h2];y+=DY[h2];}if(h2!=hd)return false;}
  if(x!=A||y!=B_)return false;
  for(int i=0;i<P;i++){vector<pair<long,int>> v;for(int k=0;k<P;k++){long ex=px[i]-px[k],ey=py[i]-py[k];if(ex*B_!=ey*A)continue;
      long q=A?ex/A:ey/B_;if(q*A!=ex||q*B_!=ey)continue;v.push_back({q*P+k,w[k]-'0'});}
    sort(v.begin(),v.end());for(size_t k=0;k<v.size();k++){if(k&&v[k].second==v[k-1].second)return false;if(!FREE_&&k==0&&v[0].second)return false;}}
  return true;}
static void report(int P,const vector<Rec>&h){string w;bool ok=simulate(h,P,w);
  if(!ok)die("a joined word failed the direct check");
  string c=w;for(int i=1;i<P;i++)c=min(c,w.substr(i)+w.substr(0,i));cyc[P].insert(c);
  found[P]++;if(!example.count(P)){example[P]=w;printf("WORD P=%d v=(%d,%d) %s\n",P,A,B_,w.c_str());fflush(stdout);}}

/* Lower bound for what is still missing: least cost of a processed side with given crossing
 * counts on the cut, forgetting all order information (Dijkstra over count vectors).
 * Counts absent from the table cost more than lim. */
#include <unordered_map>
#include <array>
#include <functional>
struct Bound{int lim=0;
  typedef unsigned __int128 K; struct Hh{size_t operator()(K k)const{uint64_t h=(uint64_t)k*0x9E3779B97F4A7C15ull^(uint64_t)(k>>64)*0xC2B2AE3D27D4EB4Full;return h^h>>29;}};
  typedef array<u8,RSZ> R; /* entry j: least cost with depth j */
  static K key(int pos,const u8*c,int ne){K k=pos;for(int i=0;i<ne;i++)k=k<<8|c[i];return k;}
  unordered_map<K,R,Hh> d;
  int get(int pos,const u8*c,int ne,int lo,int hi)const{auto it=d.find(key(pos,c,ne));if(it==d.end())return lim+1;int m=255;for(int j=max(lo,0);j<=min(hi,RSZ-1);j++)m=min(m,(int)it->second[j]);return min(m,lim+1);}}; /* 255 = above lim, so only lim+1 is known */
/* With T: all halves of cost <= C0 have been listed, so a half with given depth and counts costs at
 * least the listed minimum, or C0+1; this is fed into the recursion at every cut. */
static void makeBound(const Side&S,Bound&B,int lim,const Tab*T=nullptr,int C0=0){
  B.d.clear();unordered_map<Bound::K,u8,Bound::Hh> tr;
  auto k2=[&](int pos,int dep,const u8*c,int ne){return Bound::key(pos,c,ne)<<8|(unsigned)dep;};
  if(T){St s;int p,c;for(size_t i=0;i<T->par.size();i++){dec(&T->arena[T->off[i]],s,p,c);auto r=tr.emplace(k2(p%PER,p/PER,s.cnt,s.ne),(u8)c);if(!r.second&&r.first->second>c)r.first->second=c;}}
  for(auto&c:S.cut)if(c.size()>8||PER>250)die("bound key");
  struct V{u8 pos,dep,c[8];};vector<vector<V>> q(lim+1);B.lim=lim;Bound::R none;none.fill(255);
  auto push=[&](int cost,V&v,int ne){if(cost>lim)return;
    if(T){auto it=tr.find(k2(v.pos,v.dep,v.c,ne));cost=max(cost,it==tr.end()?C0+1:(int)it->second);if(cost>lim)return;}auto r=B.d.emplace(Bound::key(v.pos,v.c,ne),none);
    u8&x=r.first->second[v.dep];if(x<=cost)return;x=cost;q[cost].push_back(v);};
  auto step=[&](const V&s,int cost,bool wall){int n=s.pos;const auto&oc=S.cut[n];int np=md(n+S.dir,PER);const auto&nc=S.cut[np];
    int old[4],nw[4],cnt[4];V t0;memset(&t0,0,sizeof t0);t0.pos=np;t0.dep=rowsAfter(S.dir,n,s.dep);
    for(size_t i=0;i<nc.size();i++)for(size_t j=0;j<oc.size();j++)if(oc[j].c==nc[i].c+S.dir&&oc[j].ax==nc[i].ax)t0.c[i]=s.c[j];
    for(int d=0;d<4;d++){int c=n,ax=d&1;if(d>=2)c=nb(n,d).n;old[d]=nw[d]=-1;
      for(size_t i=0;i<oc.size();i++)if(oc[i].c+n==c&&oc[i].ax==ax)old[d]=i;
      for(size_t i=0;i<nc.size();i++)if(nc[i].c+n+S.dir==c&&nc[i].ax==ax)nw[d]=i;
      cnt[d]=old[d]>=0?s.c[old[d]]:-1;}
    bool H=parity(n)==0;int i0=H?2:3,i1=H?0:1,o0=H?3:0,o1=H?1:2; /* white: i0->o0,i1->o1; black: i0->o1,i1->o0 */
    int mv=wall?1:0;bool known=false;for(int d=0;d<4;d++)if(cnt[d]>=0){known=true;mv=max(mv,cnt[d]);}
    for(int v=mv;v<=lim-cost;v++)
      for(int first=0;first<(FREE_&&v%2?2:1);first++){int W=first?v/2:(v+1)/2,K=v-W;
      for(int a=0;a<=W;a++){int b=cnt[i0]>=0?cnt[i0]-a:cnt[i1]>=0?v-cnt[i1]-a:cnt[o0]>=0?a+K-cnt[o0]:cnt[o1]>=0?cnt[o1]-W+a:0;
        for(int be=known?min(b,K):K;b<=be;b++){if(b<0)break;int u[4];u[i0]=a+b;u[i1]=v-a-b;u[o0]=a+(K-b);u[o1]=(W-a)+b;
        bool ok=true;for(int d=0;d<4;d++)if(cnt[d]>=0&&cnt[d]!=u[d]){ok=false;break;}
        if(!ok)continue;V t=t0;for(int d=0;d<4;d++)if(nw[d]>=0)t.c[nw[d]]=u[d];
        bool z=true;for(size_t i=0;i<nc.size();i++)if(t.c[i])z=false;if(z&&v)continue;push(cost+v,t,nc.size());}}}};
  for(int p=0;p<PER;p++){V z;memset(&z,0,sizeof z);z.pos=p;z.dep=min(1,JC);step(z,0,true);}
  for(int c=0;c<=lim;c++){for(size_t k=0;k<q[c].size();k++){V v=q[c][k];if(B.d[Bound::key(v.pos,v.c,S.cut[v.pos].size())][v.dep]!=c)continue;step(v,c,false);}vector<V>().swap(q[c]);}
}
static Bound BF,BB;

struct Ent{uint64_t key,mask[2];uint32_t id;bool operator<(const Ent&o)const{return key!=o.key?key<o.key:id<o.id;}};
typedef vector<Ent> Index; /* hash of (position, counts, cost) -> state; the counts are compared again */
/* 128 sample pairs (i,j): bit set if i is known to come before j (swapped for the other side).
 * A common bit is a direct contradiction, so the partner can be skipped without unpacking it. */
static void orderMask(const St&s,bool swap,uint64_t*m){static u8 pr[MAXN+1][128][2];static bool init=false;
  if(!init){init=true;unsigned x=12345;for(int n=2;n<=MAXN;n++)for(int t=0;t<128;t++){int i,j;do{x=x*1103515245u+12345u;i=(x>>16)%n;x=x*1103515245u+12345u;j=(x>>16)%n;}while(i==j);pr[n][t][0]=i;pr[n][t][1]=j;}}
  m[0]=m[1]=0;if(s.n<2)return;for(int t=0;t<128;t++){int i=pr[s.n][t][0],j=pr[s.n][t][1];if((swap?s.M[j][i]:s.M[i][j])<0)m[t>>6]|=1ull<<(t&63);}}
static uint64_t jkey(int pos,const u8*cnt,int ne,int cost){u8 k[16];k[0]=pos;k[1]=cost;for(int i=0;i<ne;i++)k[2+i]=cnt[i];return hs(k,2+ne);}
static size_t nDeep=0,nPair=0;
/* Joins and lists the + side depth first (nothing stored), or lists a side by cost (stored in S.t). */
static void run(Side&S,int cmax,bool joinPhase,const Side*O,const Index*idx){
  S.bucket.assign(cmax+1,{});u8*buf=new u8[8+20+2*MAXN+2*MAXN*MAXN];
  auto pre=[&](int n,int c,int dep){int d2=rowsAfter(S.dir,n,dep);
      /* total rows = own depth + other depth - (1 if the cut runs inside a row, else 2) */
      int l=md(n+S.dir,G);bool inside=S.dir>0?l!=0:l!=G-1;int k=inside?1:2;
      int lo=min(JC,LMIN+k-d2),hi=JC; if(!LMAX&&d2==JC)lo=0; if(LMAX){hi=LMAX+k-d2;if(d2>=JC)hi=-1;}
      return [&,n,c,lo,hi](const u8*u,int v){if(c+v>PMAX||(!joinPhase&&c+v>cmax))return false;
      int ne=S.cut[md(n+S.dir,PER)].size();
      bool z=true;for(int i=0;i<ne;i++)if(u[i])z=false;if(z)return c+v==PMAX; /* nothing is missing: the bound table has no empty cut */
      if(c+v+(S.dir>0?BB:BF).get(md(n,PER),u,ne,lo,hi)>PMAX)return false;
      if(!joinPhase||c+v<=cmax)return true;
      /* this step will be joined at once: is there any partner with these counts and the missing cost? */
      uint64_t key=jkey(md(n+S.dir,PER),u,ne,PMAX-c-v);auto it=lower_bound(idx->begin(),idx->end(),Ent{key,{0,0},0});return it!=idx->end()&&it->key==key;};};
  vector<Rec> path;function<void(const St&,int,int,int)> deeper;
  auto handle=[&](int parent,int n,int c,int dep){return [&,parent,n,c,dep](St&r,int v,uint32_t bits,int first,bool comp){
    int c2=c+v;if(c2>PMAX)return;
    if(comp){if(c2!=PMAX||S.dir<0)return;vector<Rec> h=path;if(!joinPhase)history(S,parent,h);h.push_back({n,v,bits,first});report(c2,h);return;}
    int np=n+S.dir;
    if(!joinPhase){if(c2<=cmax){size_t l=enc(r,md(np,PER)+PER*rowsAfter(S.dir,n,dep),c2,buf);int id=insert(S.t,buf,l,parent,bits,v|first<<6,np);if(id>=0)S.bucket[c2].push_back(id);}}
    else if(c2<=cmax){St*q=(St*)malloc(sizeof(St));q->ne=r.ne;q->n=r.n;memcpy(q->cnt,r.cnt,sizeof r.cnt);memcpy(q->to,r.to,r.n);memcpy(q->sh,r.sh,r.n);
      for(int i=0;i<r.n;i++)memcpy(q->M[i],r.M[i],2*r.n);
      path.push_back({n,v,bits,first});if(!(++nDeep&0xfffff))fprintf(stderr,"front %zuM first cells %d %d %d %d %d %d\n",nDeep>>20,path[0].v,path.size()>1?path[1].v:0,path.size()>2?path[2].v:0,path.size()>3?path[3].v:0,path.size()>4?path[4].v:0,path.size()>5?path[5].v:0);deeper(*q,np,c2,rowsAfter(S.dir,n,dep));path.pop_back();free(q);}
    else if(joinPhase){ /* join with the other side: same cut */
      uint64_t key=jkey(md(np,PER),r.cnt,r.ne,PMAX-c2);static St q;int pp,cc;uint64_t ms[2];orderMask(r,false,ms);
      for(auto it=lower_bound(idx->begin(),idx->end(),Ent{key,{0,0},0});it!=idx->end()&&it->key==key;++it){int id=it->id;nPair++;if((ms[0]&it->mask[0])|(ms[1]&it->mask[1]))continue;
        if(c2+O->t.cost[id]!=PMAX||md(O->t.absn[id]+1,PER)!=md(np,PER))continue;
        dec(&O->t.arena[O->t.off[id]],q,pp,cc);bool ok=true;int N=r.n,cb=cc;if(q.ne!=r.ne||memcmp(q.cnt,r.cnt,r.ne))continue;
        nJoinTry++;
        for(int i=0;i<N&&ok;i++)for(int j=0;j<N;j++)if((int)r.M[i][j]+q.M[j][i]<0){ok=false;break;}
        if(!ok)continue;
        static i16 D[MAXN][MAXN];for(int i=0;i<N;i++)for(int j=0;j<N;j++)D[i][j]=min(r.M[i][j],q.M[i][j]);
        for(int k=0;k<N&&ok;k++)for(int i=0;i<N&&ok;i++){int a=D[i][k];if(a>=INF)continue;for(int j=0;j<N;j++){int b=D[k][j];if(b<INF&&a+b<D[i][j]){if(a+b<-14000)die("range");D[i][j]=a+b;}}if(D[i][i]<0)ok=false;}
        if(!ok)continue;
        nJoinOK++;
        int e=0,cntv=0,sh=0;do{if(r.to[e]!=255){sh+=r.sh[e];e=r.to[e];}else if(q.to[e]!=255){sh+=q.sh[e];e=q.to[e];}else die("join arc");cntv++;}while(e!=0&&cntv<=N);
        if(cntv!=N||sh!=1)continue;
        vector<Rec> h=path,h2;h.push_back({n,v,bits,first});history(*O,id,h2);
        int delta=np-(O->t.absn[id]+1);        /* O's processed set is > absn */
        for(auto&x:h2){x.n+=delta;h.push_back(x);}
        report(c2+cb,h);}
    }};};
  deeper=[&](const St&q,int n,int c,int dep){expand(S,q,n,PMAX-c,pre(n,c,dep),handle(-1,n,c,dep));};
  /* walls: first visited cell at each position class; earlier cells are unvisited.  In the joining
   * run, shifts of the lattice that keep the checkerboard and the drift make some starts equivalent. */
  bool uE=((ux+uy)&1)==0,wE=((wx+wy)&1)==0;auto rep=[&](int p){vector<int> o{p};vector<bool> in(PER);in[p]=true;
    for(size_t k=0;k<o.size();k++){int T=o[k]/G,i=o[k]%G;auto add=[&](int t,int j){int x=md(t,2)*G+md(j,G);if(!in[x]){in[x]=true;o.push_back(x);}};
      if(uE)add(T+1,i);if(wE)add(T,i+1);if(uE==wE)add(T+1,i+1);add(T,i+2);}
    return *min_element(o.begin(),o.end())==p;};
  for(int p=0;p<PER;p++){if(joinPhase&&!rep(p))continue;St z;memset(&z,0,sizeof z);z.ne=S.cut[p].size();z.n=0;
    int d0=min(1,JC);auto h=handle(-1,p,0,d0);
    expand(S,z,p,PMAX,pre(p,0,d0),[&](St&r,int v,uint32_t b,int f,bool c){if(v>0)h(r,v,b,f,c);});}
  if(joinPhase){delete[]buf;return;}
  St cur;
  for(int c=0;c<=cmax;c++){size_t before=nExp;
    for(size_t k=0;k<S.bucket[c].size();k++){int id=S.bucket[c][k];int pos,cost;dec(&S.t.arena[S.t.off[id]],cur,pos,cost);
      expand(S,cur,S.t.absn[id],joinPhase?PMAX-c:cmax-c,pre(S.t.absn[id],c,pos/PER),handle(id,S.t.absn[id],c,pos/PER));}
    if(S.bucket[c].size()){fprintf(stderr,"side%+d cost %d states %zu total %zu arena %zuMB exp %zu\n",S.dir,c,S.bucket[c].size(),S.t.par.size(),S.t.arena.size()>>20,(size_t)(nExp-before));}
    vector<int>().swap(S.bucket[c]);}
  delete[]buf;}

int main(int ac,char**av){vector<string> a;vector<int> stages;for(int i=1;i<ac;i++){string s=av[i];if(s=="--free")FREE_=true;else if(s=="--all")ALL=true;else if(s=="--list")ALL=LIST=true;else if(s=="--max-states")MAXST=atol(av[++i]);else if(s=="--rows")LMIN=atoi(av[++i]);else if(s=="--maxrows")LMAX=atoi(av[++i]);else if(s=="--stage")stages.push_back(atoi(av[++i]));else if(s=="--bound")BLIM=atoi(av[++i]);else a.push_back(s);}
  if(a.size()<3){fprintf(stderr,"usage: strip a b P [CF] [--rows L] [--maxrows L] [--stage C]... [--bound N] [--all] [--list] [--free] [--max-states N]\n");return 2;}
  A=atoi(a[0].c_str());B_=atoi(a[1].c_str());PMAX=atoi(a[2].c_str());CF=a.size()>3?atoi(a[3].c_str()):PMAX/2;
  if((A+B_)&1){puts("odd drift: impossible");return 0;}
  if(PMAX>250)die("PMAX");
  G=std::abs(__gcd(A,B_));wx=A/G;wy=B_/G;
  /* T(x,y)=wx*y-wy*x ; u with T(u)=1 */
  bool okk=false;for(int r=0;r<20&&!okk;r++)for(int x=-r;x<=r&&!okk;x++)for(int y=-r;y<=r;y++)if(wx*y-wy*x==1){ux=x;uy=y;okk=true;break;}
  for(int d=0;d<4;d++){step_t[d]=wx*DY[d]-wy*DX[d];int rx=DX[d]-step_t[d]*ux,ry=DY[d]-step_t[d]*uy;step_c[d]=wx?rx/wx:ry/wy;
    if(step_c[d]*wx!=rx||step_c[d]*wy!=ry)die("basis");}
  PER=2*G;JC=LMAX?LMAX+2:LMIN;if(JC>=RSZ||PER*(JC+1)>250)die("--rows too large");
  static Side F,Bk;F.dir=1;Bk.dir=-1;for(Side*S:{&F,&Bk}){S->cut.resize(PER);for(int p=0;p<PER;p++)S->cut[p]=cutEdges(S->dir,p);}
  /* cut before n for the + side = cut {<n | >=n}; for the - side with next cell n-1 = {>n-1 | <=n-1}: same edges */
  for(int p=0;p<PER;p++){auto&x=F.cut[md(p+1,PER)],&y=Bk.cut[p];if(x.size()!=y.size())die("cut size");
    for(size_t k=0;k<x.size();k++)if(x[k].c+1!=y[k].c||x[k].ax!=y[k].ax)die("cut order");}
  int blim=BLIM?BLIM:PMAX;makeBound(F,BF,blim);makeBound(Bk,BB,blim);
  fprintf(stderr,"bound tables %zu %zu (limit %d)\n",BF.d.size(),BB.d.size(),blim);
  for(int C0:stages){if(C0>=CF)break;
    F.t=Tab();Bk.t=Tab();run(Bk,C0,false,nullptr,nullptr);makeBound(Bk,BB,blim,&Bk.t,C0);
    run(F,C0,false,nullptr,nullptr);makeBound(F,BF,blim,&F.t,C0);
    fprintf(stderr,"stage %d: listed %zu %zu, bound tables %zu %zu\n",C0,Bk.t.par.size(),F.t.par.size(),BF.d.size(),BB.d.size());}
  F.t=Tab();Bk.t=Tab();
  run(Bk,PMAX-CF-1,false,nullptr,nullptr);
  size_t bs=Bk.t.par.size();
  Index idx;idx.reserve(bs);
  { St s;int p,c;for(size_t i=0;i<bs;i++){dec(&Bk.t.arena[Bk.t.off[i]],s,p,c);Ent e;e.key=jkey(md(Bk.t.absn[i]+1,PER),s.cnt,s.ne,c);e.id=i;orderMask(s,true,e.mask);idx.push_back(e);}sort(idx.begin(),idx.end());}
  run(F,CF,true,&Bk,&idx);
  printf("drift (%d,%d) PMAX %d CF %d free %d rows %d..%d: back states %zu, front states %zu, expansions %llu, pairs %zu, joins tried %llu, order-ok %llu\n",A,B_,PMAX,CF,(int)FREE_,LMIN,LMAX,bs,nDeep,(unsigned long long)nExp,nPair,(unsigned long long)nJoinTry,(unsigned long long)nJoinOK);
  for(auto&x:found)printf("  P=%d joins giving a word: %ld, distinct cyclic words: %zu\n",x.first,x.second,cyc[x.first].size());
  if(LIST)for(auto&x:cyc)for(auto&w:x.second)printf("CYC %s\n",w.c_str());
  if(found.empty())puts("  no word");
  fprintf(stderr,"plans %llu nodes %llu\n",(unsigned long long)nPlan,(unsigned long long)nNode);puts("COMPLETE");}
