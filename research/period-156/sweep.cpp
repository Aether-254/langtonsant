// Independent check: is there a consistent closed trail of length P on the cylinder Z^2/<(a,-b)>?
// Written without looking at ../period-138/strip.cpp. See README.md for the method.
// Cells are added ONE AT A TIME in helical order. State = strands inside the region: exact length,
// port order, and the closed matrix of lower bounds on time differences.
// usage: sweep a b P CF [--free] [--words] [--nomerge] [--lb0] [--stage c]... [--bound n] [--maxgb x] [--plant word]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <array>
#include <string>
#include <set>
#include <map>
#include <algorithm>
#include <unordered_map>
#include <sys/resource.h>
using namespace std;
typedef int16_t i16; typedef uint64_t u64; typedef uint32_t u32;
#define DIE(...) do{printf("ABORT " __VA_ARGS__);puts("");exit(3);}while(0)
const int MS=48, NEG=-1000000000, MSL=16;
int a,b,P,g,ap,bp,ux,uy; bool FREE=0,WORDS=0,NOMERGE=0,LB0=0; double MAXGB=2;
struct V2{int x,y;};
int fdiv(int p,int q){int r=p/q; if(p%q&&((p<0)!=(q<0)))r--; return r;}
int md(int p,int q){return p-q*fdiv(p,q);}
V2 cell(int n){int L=fdiv(n,g),r=md(n,g); return {L*ux+r*ap, L*uy-r*bp};}
// index and shift s with p = cell(n)+s*(a,-b)
void loc(V2 p,int&n,int&s){int L=ap*p.y+bp*p.x; int dx=p.x-L*ux,dy=p.y-L*uy; int t=dx/ap; 
  if(t*ap!=dx||-t*bp!=dy) DIE("loc"); s=fdiv(t,g); n=L*g+md(t,g);}
int par(int n){V2 c=cell(n);return md(c.x+c.y,2);} // 0 = H cell (entered horizontally), 1 = V cell
struct Slot{int d,dir;};              // outside cell n+d, dir 0 = its W edge, 1 = its S edge
int C,ns; vector<Slot> sl[MSL]; int slotOf[MSL][40][2];
bool isIn[MSL][MSL];                  // crossing goes into the region
int newIn[MSL],newOut[MSL],sIn[MSL],sOut[MSL],upS[MSL],dnS[MSL],shiftTo[MSL][MSL];
int mapC[MSL],mapS[MSL][MSL],mapOff[MSL][MSL]; V2 mapTau[MSL]; int mapM[MSL];
void geometry(){
  g=__gcd(a,b);ap=a/g;bp=b/g; bool ok=0;
  for(int x=-9;x<=9&&!ok;x++)for(int y=-9;y<=9&&!ok;y++)if(ap*y+bp*x==1){ux=x;uy=y;ok=1;}
  C=2*g; ns=a+b;
  auto inR=[&](V2 p,int n){int k,s;loc(p,k,s);return k<n;};
  for(int n=0;n<C;n++){memset(slotOf[n],-1,sizeof slotOf[n]);
    for(int d=0;d<40;d++)for(int dir=0;dir<2;dir++){V2 c=cell(n+d);V2 q=dir?V2{c.x,c.y-1}:V2{c.x-1,c.y};
      if(inR(q,n)){slotOf[n][d][dir]=sl[n].size();int H=!par(n+d);isIn[n][sl[n].size()]=(H?dir==1:dir==0);sl[n].push_back({d,dir});}}
    if((int)sl[n].size()!=ns)DIE("slots");}
  for(int n=0;n<C;n++){int n1=(n+1)%C;V2 c=cell(n);int H=!par(n);
    for(int i=0;i<ns;i++)shiftTo[n][i]=sl[n][i].d?slotOf[n1][sl[n][i].d-1][sl[n][i].dir]:-1;
    upS[n]=slotOf[n][0][H?0:1];dnS[n]=slotOf[n][0][H?1:0];
    int k,s; loc({c.x+1,c.y},k,s);int eS=slotOf[n1][k-n-1][0],es=s; loc({c.x,c.y+1},k,s);int nS=slotOf[n1][k-n-1][1],nn=s;
    if(H){newIn[n]=eS;sIn[n]=es;newOut[n]=nS;sOut[n]=nn;}else{newIn[n]=nS;sIn[n]=nn;newOut[n]=eS;sOut[n]=es;}
    if(newIn[n]<0||newOut[n]<0)DIE("newslot");}
  // 180-degree rotation: complement of R_n  <->  region R'_m, x' = tau - x
  // x' = (g-1)*(ap,-bp) - x sends cell(i) to cell(g-1-i), so region R_n meets the region of the g-n first cells
  // of the other side. The SAME rotation must be used at every cut (a bound for the top side is a statement
  // about one fixed bottom half); classes are taken mod 2g, i.e. mod the translation 2u.
  for(int n=0;n<C;n++){int m=md(g-n,C),q0=(g-n-m)/C;int tx=(g-1)*ap-2*ux*q0,ty=-(g-1)*bp-2*uy*q0;if(md(tx+ty,2))DIE("tau");bool f=1;
      for(int i=0;i<ns&&f;i++){V2 c=cell(n+sl[n][i].d);int dir=sl[n][i].dir;
        V2 q={tx-c.x+(dir==0),ty-c.y+(dir==1)};int k,s;loc(q,k,s);
        if(k<m||k-m>=40||slotOf[m][k-m][dir]<0){f=0;break;}
        mapS[n][i]=slotOf[m][k-m][dir];mapOff[n][i]=s;if(isIn[m][mapS[n][i]]==isIn[n][i])f=0;}
      mapC[n]=m;mapTau[n]={tx,ty};mapM[n]=m;
    if(!f)DIE("map");}
}
struct St{int cls,S,cost; int cnt[MSL]; int in[MS],out[MS]; int w[MS]; int D[MS][MS];}; // out[k] = strand of k-th out crossing
struct Flat{ vector<u64> k; vector<uint8_t> v; size_t n=0; // exact keys, open addressing; key+1 so that 0 = free
  static u64 mix(u64 x){x*=0x9E3779B97F4A7C15ull;return x^x>>31;}
  int get(u64 q)const{if(k.empty())return -1;size_t M=k.size()-1,h=mix(++q)&M;while(k[h]){if(k[h]==q)return v[h];h=(h+1)&M;}return -1;}
  uint8_t&at(u64 q,uint8_t dflt){if(n*10>=k.size()*7){vector<u64> a(k.size()?k.size()*2:1024,0);vector<uint8_t> b(a.size(),0);size_t M=a.size()-1;for(size_t i=0;i<k.size();i++)if(k[i]){size_t h=mix(k[i])&M;while(a[h])h=(h+1)&M;a[h]=k[i];b[h]=v[i];}a.swap(k);b.swap(v);}
    size_t M=k.size()-1,h=mix(++q)&M;while(k[h]){if(k[h]==q)return v[h];h=(h+1)&M;}k[h]=q;v[h]=dflt;n++;return v[h];}
  void clear(){vector<u64>().swap(k);vector<uint8_t>().swap(v);n=0;}};
struct Side{ int sg; vector<char> A; vector<u64> off; vector<u32> par; vector<u64> seq; vector<uint8_t> cost,flg; vector<int> absn;
  vector<u32> H; vector<vector<u32>> bucket; Flat lb; int lim=-1; };
Side side[2]; Flat cb[2]; int cbLim=0; // cb[sd]: least cost of a half of side sd by crossing counts
int curStage; bool PLANT=0; map<int,int> phase; int topStart=0; // --plant: a fixed background (cells whose first read is black)
int phaseOf(int sd,int i){auto it=phase.find(sd?g-1-i:i);return it==phase.end()?0:it->second;}
 u64 joinTry=0,joinLoop=0,joinOK=0; set<string> words;
u64 key(int cls,const int*cnt){u64 k=cls;for(int i=0;i<ns;i++){if(cnt[i]>255)DIE("count");k=k<<8|cnt[i];}return k;} // ns<=7
u64 okey(int cls,const int*cnt){int t[MSL];for(int i=0;i<ns;i++)t[mapS[cls][i]]=cnt[i];return key(mapC[cls],t);}
// Bottom class n meets top class mapC[n]; the top side uses the exact inverse of this map.
int invC[MSL],invS[MSL][MSL];
void inverse(){for(int i=0;i<C;i++)invC[i]=-1;for(int n=0;n<C;n++){int m=mapC[n];if(invC[m]>=0)DIE("map not one to one");invC[m]=n;for(int i=0;i<ns;i++)invS[m][mapS[n][i]]=i;}}
int lower(int sd,int cls,const int*cnt){ // bound for the other side
  u64 k; if(!sd)k=okey(cls,cnt);else{int t[MSL];for(int i=0;i<ns;i++)t[invS[cls][i]]=cnt[i];k=key(invC[cls],t);}
  int r=cb[!sd].get(k);return r<0?cbLim+1:r;}
// Dijkstra over crossing counts only. If all real halves of side sd up to cost L are listed (minimum per
// count vector in lb), every vector costs at least that minimum, or L+1 if it is not listed.
void countDijkstra(int sd,int lim){ cb[sd].clear();
  vector<vector<u64>> q(lim+1);cbLim=lim;const Side&T=side[sd];
  auto relax=[&](int cls,int*c,int cost,int v){int m=c[upS[cls]],k=c[dnS[cls]];int H=!::par(cls);
    for(int N=v?1:0;N<=2*(m+k)+2&&cost+N<=lim;N++)for(int f=0;f<=FREE;f++){
      int odd=(N+1)/2,ev=N/2; int refl=(H^f)?odd:ev,tr=N-refl; // reflecting / transmitting visits
      int e=N-m; if(e<0)continue; // below entries m = rb+tb, below exits k = rb+ta, above entries e = ra+ta
      // rb+ra=refl, tb+ta=tr  => rb+tb=m, rb+tr-tb=k => 2rb=m+k-tr
      int x=m+k-tr;if(x<0||x&1)continue;int rb=x/2,tb=m-rb,ta=tr-tb,ra=refl-rb;if(tb<0||ta<0||ra<0)continue;
      int d[MSL];for(int i=0;i<ns;i++)d[i]=0;for(int i=0;i<ns;i++)if(shiftTo[cls][i]>=0)d[shiftTo[cls][i]]=c[i];
      d[newIn[cls]]=e;d[newOut[cls]]=ra+tb;bool z=1;for(int i=0;i<ns;i++)z&=!d[i];if(z)continue;
      int c1=(cls+1)%C;u64 kk=key(c1,d);int co=cost+N;if(T.lim>=0&&!LB0){int r=T.lb.get(kk);co=max(co,r<0?T.lim+1:r);if(co>lim)continue;}uint8_t&lo=cb[sd].at(kk,255);if(lo>co){lo=co;q[co].push_back(kk);}}};
  int z[MSL]={0};for(int n=0;n<C;n++)relax(n,z,0,1);
  for(int c=0;c<=lim;c++){for(size_t i=0;i<q[c].size();i++){u64 k=q[c][i];if(cb[sd].get(k)!=c)continue;int d[MSL];for(int j=ns-1;j>=0;j--){d[j]=k&255;k>>=8;}relax((int)k,d,c,0);}vector<u64>().swap(q[c]);}
}
void pack(const St&s,string&o){o.clear();o.push_back(s.cls);o.push_back(s.S);for(int i=0;i<ns;i++)o.push_back((char)s.cnt[i]);
  for(int i=0;i<s.S;i++)o.push_back((char)s.out[i]);auto p=[&](int v){if(v==NEG)v=-32768;else if(v>32000||v<-32000)DIE("range");i16 x=v;o.append((char*)&x,2);};
  for(int i=0;i<s.S;i++)p(s.w[i]);size_t z=o.size();o.append((s.S*s.S+7)/8,0);for(int i=0,t=0;i<s.S;i++)for(int j=0;j<s.S;j++,t++)if(i!=j&&s.D[i][j]!=NEG){o[z+t/8]|=1<<(t&7);p(s.D[i][j]);}}
size_t plen(const char*p){int S=(uint8_t)p[1];size_t l=2+ns+3*S,b=(S*S+7)/8,c=0;for(size_t i=0;i<b;i++)c+=__builtin_popcount((uint8_t)p[l+i]);return l+b+2*c;}
void unpack(const char*p,int cost,St&s){s.cls=p[0];s.S=(uint8_t)p[1];p+=2;for(int i=0;i<ns;i++)s.cnt[i]=(uint8_t)*p++;for(int i=0;i<s.S;i++)s.out[i]=(uint8_t)*p++;
  auto r=[&](){i16 x;memcpy(&x,p,2);p+=2;return x==-32768?NEG:(int)x;};for(int i=0;i<s.S;i++)s.w[i]=r();
  const char*bm=p;p+=(s.S*s.S+7)/8;for(int i=0,t=0;i<s.S;i++)for(int j=0;j<s.S;j++,t++)s.D[i][j]=i==j?0:(bm[t/8]>>(t&7)&1)?r():NEG;s.cost=cost;}
u64 hsh(const char*p,size_t n){u64 h=0x9E3779B97F4A7C15ull^n;while(n>=8){u64 x;memcpy(&x,p,8);h=(h^x)*0xff51afd7ed558ccdull;h^=h>>32;p+=8;n-=8;}u64 x=0;memcpy(&x,p,n);h=(h^x)*0xff51afd7ed558ccdull;h^=h>>29;return h*0xc4ceb9fe1a85ec53ull>>7;}
long rss(){struct rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_maxrss;}
void insertState(int sd,const St&s,u32 pr,u64 sq,int f){Side&d=side[sd];static string o;pack(s,o);
  if(d.off.size()*10>=d.H.size()*6){vector<u32>().swap(d.H);size_t n=1024;while(n<d.off.size()*2+2)n*=2;d.H.assign(n*1,0);if(!NOMERGE)for(size_t i=0;i<d.off.size();i++){size_t h=hsh(&d.A[d.off[i]],plen(&d.A[d.off[i]]))&(n-1);while(d.H[h])h=(h+1)&(n-1);d.H[h]=i+1;}}
  if(!NOMERGE){size_t M=d.H.size()-1,h=hsh(o.data(),o.size())&M;while(d.H[h]){u64 q=d.off[d.H[h]-1];if(plen(&d.A[q])==o.size()&&!memcmp(&d.A[q],o.data(),o.size()))return;h=(h+1)&M;}d.H[h]=d.off.size()+1;}
  if((d.off.size()&65535)==0&&rss()>MAXGB*1048576)DIE("memory cap, side %d cost %d states %zu",sd,s.cost,d.off.size());
  if(d.off.size()>4000000000ull)DIE("too many");
  d.off.push_back(d.A.size());d.A.insert(d.A.end(),o.begin(),o.end());d.par.push_back(pr);d.seq.push_back(sq);d.cost.push_back(s.cost);d.flg.push_back(f);d.absn.push_back(pr==~0u?s.cls:d.absn[pr]+1);d.bucket[s.cost].push_back(d.off.size()-1);}
int CF; unordered_map<u64,vector<u32>> topIdx[256]; void emBottom(int,St&,u32,u64,int);
// ---- extension by one cell ----
struct W_{int N;int D[MS][MS];};
struct Ext{ St leafSt; vector<W_> pool; W_ w0; const St*s;int sd,cls,H,f;u32 pr;int maxc; void(*emit)(int,St&,u32,u64,int);
  int upq[MS],dnq[MS],m,k; int S0;
  typedef W_ W;
  struct Pt{int n,c;}; Pt nin[MS],nout[MS];int e,o;int nxt[MS];int outKind[MS];u64 seq;
  static bool ins(W&w,int x,int y,int v){ if(x==y)return v<=0; if(w.D[x][y]>=v)return 1; if(w.D[y][x]!=NEG&&w.D[y][x]+v>0)return 0;
    int p[MS],q[MS];for(int i=0;i<w.N;i++){p[i]=w.D[i][x];q[i]=w.D[y][i];}
    const int N=w.N;for(int i=0;i<N;i++)if(p[i]!=NEG){const int c=p[i]+v;if(c<=w.D[i][y])continue; /* closed: row i cannot change */ int*__restrict d=w.D[i];const int*__restrict qq=q;for(int j=0;j<N;j++){int z=qq[j]==NEG?NEG:c+qq[j];d[j]=z>d[j]?z:d[j];}}
    return 1;}
  void rec(const W&w,int j,int im,int ik,Pt last){ // j visits done
    if(im==m&&ik==k&&!(S0==0&&j==0)&&allow[j])leaf(w,j);
    { // can some allowed N still be reached? The visits left are of fixed kinds: R reflecting, T transmitting
      bool any=0;for(int N=j+1;N<=maxN&&!any;N++)if(allow[N]){int L=N-j,first=(L+1)/2,second=L/2;bool rf=((j&1)==0)==(bool)(H^f);int Rr=rf?first:second,Tr=L-Rr;
        int x=(m-im)+(k-ik)-Tr;if(x<0||x&1||x/2>Rr)continue;int tb=m-im-x/2;any=tb>=0&&tb<=Tr;} if(!any)return; } if(j>=62){DIE("visits per cell");}
    bool refl=((j&1)==0)==(bool)(H^f); // visit j+1; H cell reflects at odd visits
    for(int side_=0;side_<2;side_++){ bool inB=side_==0,outB=inB==refl;
      if(inB&&im==m)continue; if(outB&&ik==k)continue;
      if(!inB&&!outB&&0)continue;
      if(e>=MS-1||o>=MS-1||w.N>=MS-1)DIE("strands");
      { // w is closed, so one more constraint fails exactly if it closes a positive cycle: test before copying
        int A=inB?upq[im]:-1,B=outB?dnq[ik]:-1; Pt t=inB?Pt{A,s->w[A]}:outB?Pt{B,-1}:Pt{-1,0}; auto no=[&](int x,int y,int v){return x==y?v>0:w.D[y][x]!=NEG&&w.D[y][x]+v>0;};
        if(j>0&&t.n>=0&&no(last.n,t.n,4+last.c-t.c))continue; if(inB&&outB&&(no(A,B,t.c+1)||no(B,A,-t.c-1)))continue; }
      if(pool.empty())pool.resize(64); W&u=pool[j+1];u.N=w.N;for(int x=0;x<w.N;x++)memcpy(u.D[x],w.D[x],4*w.N);
      Pt t; int e0=e,o0=o;int sv=-2,A=-1;bool ok=1; int sP=side[sd].sg*P;
      if(inB){A=upq[im];t={A,s->w[A]}; if(outB){int B=dnq[ik];sv=nxt[A];nxt[A]=B;int v=t.c+1;ok=ins(u,A,B,v)&&ins(u,B,A,-v);}
        else {nout[o]={A,t.c+1-sOut[cls]*sP};outKind[A]=1000+o;o++;}}
      else if(outB){int B=dnq[ik];t={B,-1};nin[e++]={B,-1-sIn[cls]*sP};}
      else {int x=u.N++;for(int i=0;i<x;i++)u.D[i][x]=u.D[x][i]=NEG;u.D[x][x]=0;t={x,0};nxt[x]=-1;outKind[x]=1000+o;nin[e++]={x,-sIn[cls]*sP};nout[o++]={x,1-sOut[cls]*sP};}
      if(ok&&j>0)ok=ins(u,last.n,t.n,4+last.c-t.c);
      if(ok){u64 sq=seq;if(!inB)seq|=1ull<<j;rec(u,j+1,im+inB,ik+outB,t);seq=sq;}
      if(inB&&outB)nxt[A]=sv; if(inB&&!outB)outKind[A]=-1; e=e0;o=o0;}
  }
  void leaf(const W&w,int j){ St&r=leafSt; r.cls=(cls+1)%C;r.cost=s->cost+j;
    for(int i=0;i<ns;i++)r.cnt[i]=0; for(int i=0;i<ns;i++)if(shiftTo[cls][i]>=0)r.cnt[shiftTo[cls][i]]=s->cnt[i];
    r.cnt[newIn[cls]]=e;r.cnt[newOut[cls]]=o; int tot=0;for(int i=0;i<ns;i++)tot+=r.cnt[i]; if(!tot)return; 
    if(r.cost+lower(sd,r.cls,r.cnt)>P)return;
    // new strand order: in crossings by slot
    int inBase[MSL],outBase[MSL],x=0,y=0;for(int i=0;i<ns;i++){inBase[i]=x;outBase[i]=y;if(isIn[r.cls][i])x+=r.cnt[i];else y+=r.cnt[i];}
    if(x!=y||x>=MS)DIE("balance"); r.S=x; Pt I[MS],O[MS];
    int oi=0,oo=0; int outPos[MS]; for(int i=0;i<w.N;i++)outPos[i]=-1;
    for(int i=0;i<ns;i++){int t=shiftTo[cls][i]; if(isIn[cls][i]){for(int q=0;q<s->cnt[i];q++,oi++)if(t>=0)I[inBase[t]+q]={oi,0};}
      else for(int q=0;q<s->cnt[i];q++,oo++)if(t>=0){int A=s->out[oo];outPos[A]=outBase[t]+q;O[outPos[A]]={A,s->w[A]};}}
    for(int q=0;q<e;q++)I[inBase[newIn[cls]]+q]=nin[q];
    for(int q=0;q<o;q++){O[outBase[newOut[cls]]+q]=nout[q];outPos[nout[q].n]=outBase[newOut[cls]]+q;}
    for(int i=0;i<x;i++){int n=I[i].n,c=0;while(nxt[n]>=0){n=nxt[n];if(++c>MS)DIE("loop");}int p=outPos[n];if(p<0)DIE("noout");r.out[p]=i;
      if(w.D[I[i].n][n]==NEG||w.D[n][I[i].n]!=-w.D[I[i].n][n])DIE("notexact");r.w[i]=w.D[I[i].n][n]+O[p].c-I[i].c;}
    for(int i=0;i<x;i++)for(int q=0;q<x;q++)r.D[i][q]=i==q?0:w.D[I[i].n][I[q].n]==NEG?NEG:w.D[I[i].n][I[q].n]+I[q].c-I[i].c;
    emit(sd,r,pr,seq|1ull<<j,f);
  }
  void run(const St&st,int sd_,u32 p,int mc,void(*em)(int,St&,u32,u64,int)){s=&st;sd=sd_;cls=st.cls;H=!::par(cls);pr=p;maxc=mc;emit=em;
    S0=st.S;int x=0,y=0;for(int i=0;i<ns;i++){if(isIn[cls][i]){if(i==dnS[cls])for(int q=0;q<st.cnt[i];q++)dnq[q]=x+q;x+=st.cnt[i];}else{if(i==upS[cls])for(int q=0;q<st.cnt[i];q++)upq[q]=st.out[y+q];y+=st.cnt[i];}}
    m=st.cnt[upS[cls]];k=st.cnt[dnS[cls]];
    w0.N=st.S;for(int i=0;i<st.S;i++)memcpy(w0.D[i],st.D[i],4*st.S);
    for(f=0;f<=FREE;f++){ bool one=PLANT; if(PLANT&&f!=phaseOf(sd,side[sd].absn[p]))continue;
      for(int i=0;i<MS;i++){nxt[i]=-1;outKind[i]=-1;}e=o=0;seq=0;emptyDone=f&&!one;plan();if(maxN>=0)rec2(w0);}}
  // the number N of visits fixes the new crossing counts (see countDijkstra), so useless N are known in advance
  bool allow[64];int maxN; void plan(){ maxN=-1; memset(allow,0,sizeof allow); for(int N=0;N<=63&&s->cost+N<=maxc;N++){
      int odd=(N+1)/2,ev=N/2,refl=(H^f)?odd:ev,tr=N-refl,e_=N-m,x=m+k-tr;if(e_<0||x<0||x&1)continue;int rb=x/2,tb=m-rb,ta=tr-tb,ra=refl-rb;if(tb<0||ta<0||ra<0)continue;
      int d[MSL];for(int i=0;i<ns;i++)d[i]=0;for(int i=0;i<ns;i++)if(shiftTo[cls][i]>=0)d[shiftTo[cls][i]]=s->cnt[i];
      d[newIn[cls]]=e_;d[newOut[cls]]=ra+tb;int c1=(cls+1)%C,co=s->cost+N;
      if(sd==0&&emit==emBottom&&co>CF){ if(co>=P||!topIdx[P-co].count(okey(c1,d)))continue; }
      else if(co+lower(sd,c1,d)>P)continue;
      if(N>62)DIE("visits per cell"); allow[N]=1;maxN=N;}}
  bool emptyDone; void rec2(const W&w){ if(m==0&&k==0&&emptyDone){ // skip the zero-visit leaf for the second phase
      int save=S0; S0=0; rec(w,0,0,0,{0,0}); S0=save; } else rec(w,0,0,0,{0,0}); }
};
Ext X;
void emStore(int sd,St&r,u32 pr,u64 sq,int f){ insertState(sd,r,pr,sq,f);}
void rebuild(int cls,u32 bpr,u64 bsq,int bf,u32 t); u64 nBottom=0;
void emBottom(int sd,St&r,u32 pr,u64 sq,int f){ if(r.cost<=CF){ // depth first, nothing is stored or merged: par/seq/flg are used as a stack for the history
    Side&d=side[0];u32 id=d.par.size();d.par.push_back(pr);d.seq.push_back(sq);d.flg.push_back(f);d.absn.push_back(d.absn[pr]+1);nBottom++;
    static vector<Ext*> st;static int dep=0;if((int)st.size()<=dep)st.push_back(new Ext);dep++;st[dep-1]->run(r,0,id,P-1,emBottom);dep--;
    d.par.pop_back();d.seq.pop_back();d.flg.pop_back();d.absn.pop_back();return;}
  int need=P-r.cost; if(need<=0)return; auto&M=topIdx[need];auto it=M.find(okey(r.cls,r.cnt));if(it==M.end())return;
  int c=r.cls,tc=mapC[c]; // position maps
  int inB[MSL],outB[MSL],tin[MSL],tout[MSL],x=0,y=0;for(int i=0;i<ns;i++){if(isIn[c][i])inB[i]=x,x+=r.cnt[i];else outB[i]=y,y+=r.cnt[i];}
  int tc_[MSL];for(int i=0;i<ns;i++)tc_[mapS[c][i]]=r.cnt[i];x=y=0;for(int i=0;i<ns;i++){if(isIn[tc][i])tin[i]=x,x+=tc_[i];else tout[i]=y,y+=tc_[i];}
  int o2t[MS],o2off[MS],t2i[MS],t2off[MS],o_of[MS];
  for(int i=0;i<ns;i++){int j=mapS[c][i],of=-mapOff[c][i]*side[0].sg*P;for(int q=0;q<r.cnt[i];q++)if(isIn[c][i]){t2i[tout[j]+q]=inB[i]+q;t2off[tout[j]+q]=of;}else{o2t[outB[i]+q]=tin[j]+q;o2off[outB[i]+q]=of;}}
  int S=r.S;for(int i=0;i<S;i++)o_of[r.out[i]]=i;
  Side&T=side[1];
  for(u32 t:it->second){if(PLANT&&side[0].absn[pr]+1+T.absn[t]!=g)continue;joinTry++;const char*p=&T.A[T.off[t]]+2+ns;const uint8_t*tou=(const uint8_t*)p;const char*tw=p+S;const char*td=tw+2*S;
    uint8_t outOf[MS];for(int i=0;i<S;i++)outOf[tou[i]]=i;
    int tb[MS],tt[MS];int cur=0,time=0,n=0;auto rd=[&](const char*q,int i){i16 v;memcpy(&v,q+2*i,2);return (int)v;};
    do{tb[cur]=time;n++;int ou=o_of[cur];time+=r.w[cur];int ti=o2t[ou];int t1=time-o2off[ou];tt[ti]=t1;t1+=rd(tw,ti);int to=outOf[ti];time=t1+t2off[to];cur=t2i[to];}while(cur!=0&&n<=S);
    if(n!=S||cur!=0||time!=0)continue; joinLoop++;bool ok=1;
    for(int i=0;i<S&&ok;i++)for(int j=0;j<S;j++)if(i!=j&&r.D[i][j]!=NEG&&tb[j]-tb[i]<r.D[i][j]){ok=0;break;}
    const char*bm=td;const char*vals=td+(S*S+7)/8;int q=0;for(int i=0,t=0;i<S&&ok;i++)for(int j=0;j<S;j++,t++)if(bm[t/8]>>(t&7)&1){int v=rd(vals,q++);if(tt[j]-tt[i]<v){ok=0;break;}}
    if(!ok)continue; joinOK++; rebuild(r.cls,pr,sq,f,t);}
}
// ---- rebuild the word and check it from the definition ----
bool consistent(const string&w,int&dx,int&dy,bool white){ int n=w.size(),x=0,y=0,d=0;vector<array<int,3>>v; // d:0 E,1 S,2 W,3 N ; R=+1
  int d0=0;for(int i=0;i<n;i++){v.push_back({x,y,i});d=(d+(w[i]=='R'?1:3))&3; x+=d==0?1:d==2?-1:0;y+=d==3?1:d==1?-1:0;}
  if(d!=d0)return 0;dx=x;dy=y;if(!dx&&!dy)return 0;
  // same cylinder cell: position difference = s*(dx,dy)
  vector<char> used(n,0);for(int i=0;i<n;i++)if(!used[i]){vector<pair<int,char>>z;for(int j=i;j<n;j++){int ex=v[j][0]-v[i][0],ey=v[j][1]-v[i][1];int s=dx?ex/dx:ey/dy;if(ex==s*dx&&ey==s*dy){used[j]=1;z.push_back({j-s*n,w[j]});}}
    sort(z.begin(),z.end());if(white&&z[0].second!='R')return 0;for(size_t k=1;k<z.size();k++)if(z[k].second==z[k-1].second)return 0;}
  return 1;}
string canon(const string&w){string b=w,d=w+w;for(size_t i=1;i<w.size();i++)b=min(b,d.substr(i,w.size()));return b;}
void chain(int sd,u32 i,vector<array<long long,3>>&v){ // cells from the frontier back to the start: idx relative to frontier, seq, phase
  int n=-1;while(side[sd].par[i]!=~0u){v.push_back({n--,(long long)side[sd].seq[i],side[sd].flg[i]});i=side[sd].par[i];}}
void rebuild(int cls,u32 bpr,u64 bsq,int bf,u32 t){
  map<array<int,2>,pair<u64,int>> cells; // cylinder cell (index,-) -> seq, phase ; frame: frontier at n=cls
  vector<array<long long,3>> v;chain(0,bpr,v);for(auto&q:v)q[0]--;v.push_back({-1,(long long)bsq,bf});
  for(auto&q:v)cells[{(int)(cls+q[0]),0}]={(u64)q[1],(int)q[2]};
  v.clear();chain(1,t,v);for(auto&q:v){V2 c=cell(mapM[cls]+q[0]);V2 r={mapTau[cls].x-c.x,mapTau[cls].y-c.y};int k,s;loc(r,k,s);
    u64 sq=q[1];int L=63-__builtin_clzll(sq);sq^=(1ull<<L)-1; /* above<->below */ if(cells.count({k,0}))DIE("overlap");cells[{k,0}]={sq,(int)q[2]};}
  // trace: visit j of cell n
  int n=-1;for(auto&c:cells)if(c.second.first>1){n=c.first[0];break;} int j=0,n0=n;string w;
  do{auto it=cells.find({n,0});if(it==cells.end())DIE("trace");u64 sq=it->second.first;int L=63-__builtin_clzll(sq);if(j>=L)DIE("trace2");int H=!md(par(n),2);int f=it->second.second;
    auto turn=[&](int q){return ((q&1)==0)!=(bool)f;};auto refl=[&](int q){return ((q&1)==0)==(bool)(H^f);};
    auto outAbove=[&](int q){bool ia=sq>>q&1;return refl(q)?ia:!ia;};
    w.push_back(turn(j)?'R':'L');bool oa=outAbove(j);int idx=0;for(int q=0;q<j;q++)idx+=outAbove(q)==oa;
    V2 c=cell(n);V2 q=H?V2{c.x,c.y+(oa?1:-1)}:V2{c.x+(oa?1:-1),c.y};int k,s;loc(q,k,s);
    auto it2=cells.find({k,0});if(it2==cells.end())DIE("trace3");u64 s2=it2->second.first;int L2=63-__builtin_clzll(s2);bool ia=!oa;int z=-1;for(int r=0;r<L2;r++)if((bool)(s2>>r&1)==ia&&idx--==0){z=r;break;}if(z<0)DIE("trace4");
    n=k;j=z;}while(!(n==n0&&j==0)&&(int)w.size()<=P);
  int dx,dy;if((int)w.size()!=P||!consistent(w,dx,dy,!FREE))DIE("bad word %s",w.c_str());
  if(!((abs(dx)==a&&abs(dy)==b)||(abs(dx)==b&&abs(dy)==a)))DIE("bad drift");
  string cc=canon(w);if(words.insert(cc).second&&(WORDS||words.size()<=3)){printf("WORD %s\n",cc.c_str());fflush(stdout);}
}
void grow(int sd,int lim,void(*em)(int,St&,u32,u64,int),int maxc){ Side&d=side[sd];d=Side();d.sg=sd?-1:1;d.bucket.assign(P+1,{}); if(em==emStore)d.A.reserve(lim>50?(size_t)3500<<20:(size_t)64<<20); /* no copying while it grows; untouched pages cost nothing */
  St s;memset(&s,0,sizeof s);
  for(int n=0;n<C;n++){if(!sd&&n%g)continue;if(PLANT&&n!=(sd?md(topStart,C):phase.begin()->first))continue;s.cls=n;s.S=0;s.cost=0;bool nm=NOMERGE;NOMERGE=1;insertState(sd,s,~0u,0,0);NOMERGE=nm;if(PLANT)d.absn.back()=sd?topStart:n;}
  static St t;u64 bytes=0;
  for(int c=0;c<=lim;c++){for(size_t i=0;i<d.bucket[c].size();i++){u32 q=d.bucket[c][i];unpack(&d.A[d.off[q]],c,t);X.run(t,sd,q,maxc,em);}vector<u32>().swap(d.bucket[c]);}
  d.lim=lim; vector<u32>().swap(d.H); (void)bytes;
  for(size_t i=0;i<d.off.size();i++){const char*p=&d.A[d.off[i]];int cn[MSL];for(int z=0;z<ns;z++)cn[z]=(uint8_t)p[2+z];if(!p[1])continue;u64 k=key(p[0],cn);uint8_t&x=d.lb.at(k,255);if(x>d.cost[i])x=d.cost[i];}
}
void plant(const string&w){ // background on which the ant follows w: phases of all cells, in the frame where the first lowest cell is cell 0 or g
  int n=w.size();if(n!=P)DIE("plant length");for(int h0=0;h0<4;h0++){int x=0,y=0,h=h0;vector<V2> p;vector<int> hd;for(char z:w){p.push_back({x,y});hd.push_back(h);h=(h+(z=='R'?1:3))&3;x+=h==0?1:h==2?-1:0;y+=h==3?1:h==1?-1:0;}
    if(x!=a||y!=-b)continue; int lo=0;for(int i=0;i<n;i++)if(b*p[i].x+a*p[i].y<b*p[lo].x+a*p[lo].y)lo=i;
    V2 t=cell(hd[lo]&1?g:0);int tx=t.x-p[lo].x,ty=t.y-p[lo].y;map<int,pair<int,int>> first;
    for(int i=0;i<n;i++){int k,s;loc({p[i].x+tx,p[i].y+ty},k,s);if(par(k)!=(hd[i]&1))DIE("plant type");int T=i-s*P;auto it=first.find(k);if(it==first.end()||it->second.first>T)first[k]={T,w[i]=='L'};}
    for(auto&q:first)phase[q.first]=q.second.second; topStart=g-1-phase.rbegin()->first; int nb=0;for(auto&q:phase)nb+=q.second;
    if(phase.begin()->first%g)DIE("plant start");printf("# planted word on %zu cells, %d of them black at first\n",phase.size(),nb);return;}
  DIE("plant drift");}
int main(int c,char**v){string pw; if(c<5){puts("sweep a b P CF [opts]");return 2;} a=atoi(v[1]);b=atoi(v[2]);P=atoi(v[3]);CF=atoi(v[4]);vector<int> st;int cbL=0;
  for(int i=5;i<c;i++){string s=v[i];if(s=="--free")FREE=1;else if(s=="--plant"){pw=v[++i];PLANT=FREE=NOMERGE=1;}else if(s=="--words")WORDS=1;else if(s=="--nomerge")NOMERGE=1;else if(s=="--lb0")LB0=1;else if(s=="--bound")cbL=atoi(v[++i]);else if(s=="--stage")st.push_back(atoi(v[++i]));else if(s=="--maxgb")MAXGB=atof(v[++i]);else return 2;}
  if(a<1||b<1||(a+b)%2||a+b>7||P>250||CF<1||P-CF<2)DIE("args");
  geometry();inverse();if(PLANT)plant(pw);if(!cbL||cbL>P-1)cbL=P-1;countDijkstra(0,cbL);countDijkstra(1,cbL);printf("# count vectors %zu (up to %d), rss %ld MB\n",cb[0].n,cbL,rss()/1024);fflush(stdout);
  if(!LB0)for(int x:st){grow(1,x,emStore,x);countDijkstra(1,cbL);grow(0,x,emStore,x);countDijkstra(0,cbL);printf("# stage %d: %zu %zu, rss %ld MB\n",x,side[0].off.size(),side[1].off.size(),rss()/1024);fflush(stdout);}
  int tl=P-CF-1;grow(1,tl,emStore,tl);printf("# top <=%d: %zu states, %zu MB data, rss %ld MB\n",tl,side[1].off.size(),side[1].A.size()>>20,rss()/1024);fflush(stdout);
  Side&T=side[1];for(size_t i=0;i<T.off.size();i++){const char*p=&T.A[T.off[i]];if(!p[1])continue;int cn[MSL];for(int z=0;z<ns;z++)cn[z]=(uint8_t)p[2+z];topIdx[T.cost[i]][key(p[0],cn)].push_back(i);}
  { vector<u32> o; for(int c=0;c<256;c++)for(auto&z:topIdx[c])for(u32 i:z.second)o.push_back(i); // partners next to each other in memory
    vector<char> n;n.reserve(T.A.size());for(u32 i:o){size_t l=plen(&T.A[T.off[i]]);size_t q=n.size();n.insert(n.end(),T.A.begin()+T.off[i],T.A.begin()+T.off[i]+l);T.off[i]=q;}T.A.swap(n);}
  countDijkstra(1,cbL);cb[0].clear();T.lb.clear();
  grow(0,CF,emBottom,P-1);
  printf("# bottom <=%d: %zu states, rss %ld MB; pairs %llu, one loop %llu, consistent %llu\n",CF,(size_t)nBottom,rss()/1024,(unsigned long long)joinTry,(unsigned long long)joinLoop,(unsigned long long)joinOK);
  if(PLANT)printf("%s\n",words.count(canon(pw))?"PLANTED WORD FOUND":"PLANTED WORD LOST");
  printf("COMPLETE a=%d b=%d P=%d CF=%d free=%d merge=%d words=%zu\n",a,b,P,CF,FREE,!NOMERGE,words.size());
}
