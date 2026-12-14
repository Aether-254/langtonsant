#include <bits/stdc++.h>
using namespace std;
using U=unsigned __int128;
constexpr int P=40,W=14, BAD=126, ACTIVE=127;
using Mask=array<uint16_t,P>;
uint64_t mix64(uint64_t a){a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;a=(a^(a>>27))*0x94d049bb133111ebULL;return a^(a>>31);}
constexpr int C[]={1626,1360,1776,1440,1920,1536};
struct SeedPattern{
   int required[12]{},want[12]{};
   SeedPattern(){
      for(int d=-4;d<=7;d++)for(int h=0;h<=10;h++){
         int i=d-1+(h+1)/2;
         constexpr int start[]={0,0,0,0,0,1,1,2,4,5,6};if(i<start[h])continue;
         required[d+4]|=1<<h;
         if(i<6&&((C[i]>>h)&1))want[d+4]|=1<<h;
      }
   }
   bool ok(const Mask&m,int p,int h,int n){
     if(p<1||n<p+2||h<2||h>6)return false;
     int delta=h-2;
     for(int d=1;d>=-1;d--)if(((m[p+d]>>delta)&required[d+4])!=want[d+4])return false;
     for(int d=p+2;d<n;d++)if((m[d]>>delta)&2047)return false;
     return true;
   }
} seedP;
inline bool seed(const Mask&m,int p,int h,int n){return seedP.ok(m,p,h,n);}
// seed d'=d+2+2*i-y, p'=p+1+i-ceil(y/2); i=p'-p-1+ceil(y/2).

struct Cap {
 bool top;int r,ns,side,count;
 int pmax()const{return 2*r;}
 int ix(int j,int h)const{return j*(j-1)+(top?14-h:h);}
 int locate(int l,int h)const{return top?7-(h+l)/2:(h-l)/2;}
 int jport(int h)const{return locate(-1,h);}
 int target(int j,int e)const{return top?(e>2*(7-j)?2:0):(e<2*j?2:e==2*j?1:0);}
 unsigned sig(const Mask&m,int x,int n)const{
   unsigned v=0;
   for(int j=1;j<=r;j++){
      int y=0;
      if(top){
        int i=7-j;
        for(int h=0;h<=2*i;h++)if(x+i-(h+1)/2<n)if((m[x+i-(h+1)/2]>>h)&1)y+=1-2*(h&1);
      }else{
        for(int h=2*j;h<=14;h++)if(x+h/2-j<n)if((m[x+h/2-j]>>h)&1)y+=1-2*(h&1);
      }
      v|=(y&3)<<(2*j-2);
   }
   return v;
 }
 unsigned calc(int b,int e)const{
   unsigned v=0;
   for(int j=1;j<=r;j++){
      int y=target(j,e);
      for(int u=0;u<2*j;u++)if((b>>ix(j,top?14-u:u))&1)y-=1-2*(u&1);
      v|=(y&3)<<(2*j-2);
   }
   return v;
 }
 template<class F>void walk(int l,int h,int d,int b,F fun)const{
    for(int t=0;t<1024;t++){
       if(h<0||h>14)return;
       if(l==0){if(d<0||(h&1)||h==0)throw runtime_error("exit");fun(b,h);return;}
       int j=locate(l,h);
       if(j>r){fun(b,0);return;}
       int i=ix(j,h);
       if(h<0||j<1||i<0||i>=r*(r+1))throw runtime_error("index");
       int v=b>>i&1;
       b^=1<<i;
       if(h&1){d*=2*v-1;h+=d;}else {d*=1-2*v;h-=d;}
       l+=d;
    }
    throw runtime_error("tri timeout");
 }
 template<class F>void surface(int b,F fun)const{
   if(top){
     for(int h=16-2*r;h<=14;h+=2)walk(2*(7-r)-h,h,1,b,fun);
   }else {
     for(int h=1;h<2*r;h+=2)walk(h-2*r,h,1,b,fun);
   }
 }
 vector<vector<int>>ok;
 void build(int k,bool high){
   r=k;top=high;
   if(r<0||r>4)abort();
   ns=1<<(2*r);side=1<<(r*(r+1));
   ok.assign(2+r,vector<int>(ns));
   if(!r){for(auto&row:ok)row[0]=0x5554;return;}
   vector<bool> seen(side);vector<int> all;
   auto add=[&](int b,int e){if(!seen[b]){seen[b]=true;all.push_back(b);}};
   add(0,0);
   for(unsigned p=0;p<all.size();p++){
      int b=all[p];surface(b,add);
      for(int j=1;j<=r;j++)walk(-1,top?15-2*j:2*j-1,-1,b,add);
   }
   count=all.size();
   cerr<<(top?"upper":"lower")<<" r="<<r<<" count="<<all.size()<<"\n";
   for(int j=0;j<=r;j++){
      fill(seen.begin(),seen.end(),false);vector<int> q;
      int eo=top?2:14;
      auto permit=[&](int b,int e){
         if(e)ok[j][calc(b,e)]|=1<<e;
         else if(!seen[b]){
            seen[b]=true;q.push_back(b);
            int v=calc(b,eo);
            for(int t=2;t<=14;t+=2)if(jport(t-1)>r)ok[j][v]|=1<<t;
         }
      };
      for(auto b:all){if(!j)permit(b,0);else walk(-1,top?15-2*j:2*j-1,-1,b,permit);}
      for(unsigned p=0;p<q.size();p++)surface(q[p],permit);
      cerr<<"j="<<j<<" q="<<q.size()<<" allowed=";
      for(int e=2;e<=14;e+=2)cerr<<count_if(ok[j].begin(),ok[j].end(),[=](int a){return a>>e&1;})<<",";
      cerr<<"\n";
      for(int i=0;i<ns;i++)ok[r+1][i]|=ok[j][i];
   }
 }
 int test(int h,unsigned s)const{return ok[h<0?0:jport(h)<=r?jport(h):0][s];}
};
Cap lower,upper;


struct Context:Cap{
 using V=uint32_t;
 struct Set{vector<V> v;int next[7]{};};
 struct Node{array<int,15> action{};int sig=-1,gate=0,code=0;};
 vector<Set>sets;
 vector<Node>nodes;
 map<array<int,15>,int> table;
 unordered_multimap<uint64_t,int> dict;
 vector<int> marked;
 int per[256]{},wide=0;int stamp=0,masks=0,burst=0,peak=0,expanded=0,projected=0;
 int add(vector<V>v){
    if(v.empty())return 0;
    sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
    uint64_t key=0;for(auto b:v)key=mix64(key^b);
    auto [lo,hi]=dict.equal_range(key);
    while(lo!=hi){int i=(lo++)->second;if(sets[i].v==v)return i;}
    int n=sets.size();dict.emplace(key,n);
    masks+=v.size();peak=max<int>(peak,v.size());
    if(masks>2200000){summary();throw runtime_error("set cap");}
    sets.push_back(Set{move(v)});return n;
 }
 int node(array<vector<V>,15> vals){
    Node t{};
    for(int h=1;h<=14;h++)if(!vals[h].empty()){
       int e=(h+1)&~1;
       if(t.sig==-1)t.sig=calc(vals[h][0],e);
       t.action[h]=add(move(vals[h]));t.gate|=1<<h;
    }
    if(t.sig==-1)return 0;
    auto [it,f]=table.emplace(t.action,nodes.size());
    if(f){
      for(int h=1;h<=14;h++)if(int i=t.action[h]){
        int e=(h+1)&~1;
        for(V b:sets[i].v)if(calc(b,e)!=unsigned(t.sig))throw runtime_error("bad signs");
      }
      t.code=per[t.sig]++;wide=max(wide,t.code+1);nodes.push_back(t);
    }
    return it->second;
 }
 int advance(int sid,const Mask&m,int n,int cut,int h){
   int hc=(h-1)/2;
   if(!cut&&h>0){
      int v=sets[sid].next[hc];if(v)return v-1;
   }
   expanded++;if(cut)projected++;
   vector<V>q;vector<V>direct;
   array<vector<V>,15>land;
   ++stamp;
   auto output=[&](int b,int e){
      if(!e){
        if(marked[b]!=stamp){q.push_back(b);marked[b]=stamp;}
      }else {
        int c=b>>ix(jport(e-1),e-1)&1;
        land[e-c].push_back(b);
      }
   };
   V fixed=0;
   for(int j=1;j<=r;j++)for(int a=0;a<2*j;a++){
       int y=top?14-a:a,p=cut+a/2-j;
       if(p>=0)fixed|=V(m[p]>>y&1)<<ix(j,y);
   }
   for(V b:sets[sid].v){
      V x=fixed;
      if(!cut)x=b;
      else for(int j=cut+1;j<=r;j++)for(int a=0;a<2*(j-cut);a++){
         int y=top?14-a:a;
         x|=V((b>>ix(j-cut,y))&1)<<ix(j,y);
      }
      if(h>0&&!cut&&jport(h)>r)direct.push_back(x);
      if(h<0||jport(h)+cut>r)output(x,0);
      else walk(-1-2*cut,h,-1,x,output);
      if(cut>=r)break;
   }
   for(unsigned p=0;p<q.size();p++)surface(q[p],output);
   burst=max<int>(burst,q.size());
   for(int e=2;e<=14;e+=2)if(jport(e-1)>r){
      land[e]=q;
      if(!cut&&h==e-1)land[e-1]=direct;
   }
   int c=node(move(land));
   if(!cut&&h>0)sets[sid].next[hc]=c+1;
   if(c&&sig(m,cut,n)!=unsigned(nodes[c].sig))throw runtime_error("transfer sigma");
   return c;
 }
 int initial(int k,bool high){
    r=k;top=high;side=1<<(r*(r+1));ns=1<<(2*r);
    marked.resize(side);
    sets.push_back(Set{});nodes.push_back(Node{});
    Mask m{};return advance(add({0}),m,0,0,-1);
 }
 void summary(){cerr<<(top?"high":"low")<<" wide="<<wide<<" r="<<r<<" nodes="<<nodes.size()<<" sets="<<sets.size()<<" masks="<<masks<<" peak="<<peak<<" burst="<<burst<<" expanded="<<expanded<<" projected="<<projected<<"\n";}
};
using Ctx=uint64_t;
struct Corners {
 Context L,H;
 static constexpr Ctx mask=(1ULL<<28)-1;
 static Ctx left(Ctx c){return (c>>4)&mask;}
 static Ctx right(Ctx c){return c>>32;}
 static int flags(int mode){return !mode?0x5554:mode<8?(1<<(2*mode-1)):(0x5554|(1<<(2*(mode-7)-1)));}
 int launch(Ctx c)const{return L.nodes[left(c)].gate&H.nodes[right(c)].gate&flags(c&15);}
 Ctx intern(int l,int u,int mode){
    if(!l||!u)return 0;
    Ctx code=(Ctx(u)<<32)|(Ctx(l)<<4)|mode;
    return launch(code)?code:0;
 }
 Ctx init;
 void setup(int l,int h){init=intern(L.initial(l,false),H.initial(h,true),0);assert(init);}
 void check(Ctx c,const Mask&m,int n){
    if(unsigned(L.nodes[left(c)].sig)!=L.sig(m,0,n)||unsigned(H.nodes[right(c)].sig)!=H.sig(m,0,n))throw runtime_error("sigma");
 }
 Ctx local(Ctx c){
    unsigned a=L.nodes[left(c)].code,b=H.nodes[right(c)].code;
    if(a>=8192||b>=8192){summary();throw runtime_error("local");}
    return (a<<17)|(b<<4)|(c&15);
 }
 Ctx move(Ctx c,int shot,const Mask&m,int n,int cut,int h){
   int a=L.advance(L.nodes[left(c)].action[shot],m,n,cut,h);
   if(!a)return 0;
   int b=H.advance(H.nodes[right(c)].action[shot],m,n,cut,h);
   int mode=cut?0:(shot==h+1?(h+1)/2:shot==h?0:7+(h+1)/2);
   return intern(a,b,mode);
 }
 void summary(){L.summary();H.summary();}
} ctx;
struct Batch{uint64_t key[8];};
constexpr int NP=64;
struct __attribute__((packed)) Entry{uint64_t k;uint16_t z;};
static_assert(sizeof(Entry)==10);
struct Capture {
 FILE*out[NP];
 uint64_t logn=0;
 static FILE* file(const string&p){
   FILE*f=fopen(p.c_str(),"wbx");if(!f)throw runtime_error("open "+p);return f;
 }
 template<class T>static void put(FILE*f,T t){if(fwrite(&t,sizeof t,1,f)!=1)throw runtime_error("disk");}
 static void finish(FILE*f){if(fclose(f))throw runtime_error("close");}
 void startup(){for(int k=0;k<NP;k++)out[k]=file("p"+to_string(k)+".raw");}
 void note(uint64_t key,Ctx c,int shot,int d,int q){
   uint64_t l=ctx.L.nodes[ctx.left(c)].action[shot],r=ctx.H.nodes[ctx.right(c)].action[shot];
   if(l>=65536||r>=65536||d>=16||q>=64||!l||!r||!q||key>=1ULL<<34)throw runtime_error("bounds");
   uint64_t a=(key<<4)|shot;
   Entry v{(a<<26)|(l<<10)|(r>>6),uint16_t(((r&63)<<10)|(d<<6)|q)};
   put(out[(key>>15)%NP],v);logn++;
 }
 void metadata(uint64_t*ids){
   for(auto f:out)finish(f);
   auto f=file("index.raw");
   put(f,uint64_t(0x14a014a0));
   put(f,logn);
   for(int j=0;j<(1<<19);j++)put(f,ids[j]);
   for(auto C:{&ctx.L,&ctx.H}){
      put(f,uint32_t(C->sets.size()));
      for(auto &v:C->sets){put(f,uint32_t(v.v.size()));for(auto b:v.v)put(f,uint16_t(b));}
      auto&t=C->nodes[C==&ctx.L?ctx.left(ctx.init):ctx.right(ctx.init)];
      for(int a:t.action)put(f,uint16_t(a));
   }
   finish(f);cerr<<"logged "<<logn<<" nonterminal actions\n";
 }
} capture;
struct Search {
 int bits,k,scheme;
  using T=uint64_t;
  static constexpr int DB=19,CM=16,WG=6,WK=7+WG;
  static constexpr T cMask=(1<<CM)-1;
  T* ids;int idn=0;uint64_t dominated=0,queries=0,checks=0;
  int pref=4,cutoff=43; uint64_t fallback=0,reuse=0,levels[10]{},rejected[10]{}; uint64_t cap;
 Batch*tab;
 uint64_t tests=0,good=0,failed=0,cycles=0,evictions=0,opens=0,neg=0,relaunch=0,bounce=0,macro=0,seeds=0,walls=0,matches=0,arb=0,shifted=0,bounded=0,never=0,points=0;
 int depth=0,high=0,peak=0,farthest=0,peakN=0;
 struct Edge {Mask a;int n,h;Ctx c;int d,e,f;};
 map<pair<Mask,Ctx>,Edge> bad;
 Search(int b,int w,int s,int m):bits(b),k(w),scheme(s),cap(1000000ULL*m){
   tab=(Batch*)calloc(1ULL<<b,sizeof(Batch));ids=(T*)calloc(1<<DB,sizeof(T));if(!tab||!ids||k>5||k<1||bits<19)abort();
 }
 void report(const char*t,int cost=0){
  ctx.summary();cerr<<"idn="<<idn<<" checks="<<checks<<" dominated="<<dominated<<" queries="<<queries<<" fallback="<<fallback<<" reuse="<<reuse<<" width=";for(int i=0;i<=k;i++)cerr<<levels[i]<<":"<<rejected[i]<<",";cerr<<" ";cerr<<t<<" cost="<<cost<<" K="<<k<<" tests="<<tests<<" good="<<good<<" fail="<<failed<<" cyc="<<cycles<<" neg="<<neg<<" evict="<<evictions<<" depth="<<high<<" peak="<<peak<<" len="<<peakN<<" p="<<farthest<<" shots="<<macro<<" bounce="<<bounce<<" forced="<<relaunch<<" seed="<<seeds<<" wall="<<walls<<" shift="<<shifted<<" never="<<never<<" points="<<points<<" sec="<<double(clock())/CLOCKS_PER_SEC<<"\n";
 }
 T suffix(const Mask&m,int n){
    T v=1;for(int i=n-1;i>=1;i--)v=v<<15|m[i];
    unsigned j=mix64(v)&((1<<DB)-1);
    while(ids[j]&&ids[j]!=v)j=(j+1)&((1<<DB)-1);
    if(!ids[j]){
       if(++idn>(1<<DB)*4/5){report("id cap");exit(4);}
       ids[j]=v;
    }
    return (T(j)<<15)|m[0];
 }
 static bool incl(const Context&c,int sub,int super){
   if(sub==super)return true;
   auto &a=c.sets[sub].v,&b=c.sets[super].v;
   if(a.size()>=b.size()||a.front()<b.front()||a.back()>b.back())return false;
   return includes(b.begin(),b.end(),a.begin(),a.end());
 }
 T*slot(T key,Ctx c,int launch,int budget){
   T l=ctx.L.nodes[ctx.left(c)].action[launch],r=ctx.H.nodes[ctx.right(c)].action[launch];
   if(!l||!r||l>cMask||r>cMask)throw runtime_error("set id");
   key=(key<<4)|launch;
   T tag=key>>bits;
   T value=(((tag<<CM)|l)<<CM|r)<<WK;
   T h=mix64(tag)+key*0x9e3779b1ULL;
   auto*M=tab[h&((1ULL<<bits)-1)].key;int best=-1,score=-1;queries++;
   for(int j=0;j<8;j++){
      T e=M[j];int status=e&127;
      if(status&&e>>(WK+2*CM)==tag){
         if((e>>WK)==(value>>WK)||((e>>WK)&((1ULL<<(CM*2))-1))==0)return M+j;
         if(status<=budget&&!(scheme&2)){
            checks++;
            if(incl(ctx.L,l,e>>(WK+CM)&cMask)&&incl(ctx.H,r,e>>WK&cMask)){dominated++;return M+j;}
         }
      }
      int q=status==0?99999:status==ACTIVE?-1:status>=64?8:(63-int(e>>7&63))*16+int((h>>(24+j*4))&15);
      if(q>score)best=j,score=q;
   }
   if(best<0)return nullptr;
   if(M[best])evictions++;
   M[best]=value;return M+best;
 }
  static int len(const Mask&m){int n=P;while(n&&!m[n-1])n--;return n;}
 int ride(Mask&m,int n,int h,bool ext,int&price,int&c){
    int p=0,d=1,prev=ext?h-1:-1;
    for(int t=0;t<8000;t++){
      points++;
      if(p<0){
        assert(h&1);assert(h>=0&&h<=14);
        if(false&&prev==h){
           relaunch++;
           if(scheme&1){c=h/2+1;return -1-h;}
           p=0;d=1;++h;prev=-1;continue;
        }
        c=8+h/2;
        return -1-h;
      }
      if(p>=P)throw runtime_error("far");
      price=max(price,p+1);farthest=max(farthest,p+1);
      if(d>0&&!(h&1)&&seed(m,p,h,n)){seeds++;return price;}
      unsigned a=m[p],v=a>>h&1;
      m[p]=a^(1<<h);
      if(m[p]&&p>=n)n=p+1;
      if(!m[p]&&p==n-1)while(n&&!m[n-1])n--;
      if(h&1){
         d*=2*int(v)-1;h+=d;p+=d>0;
      }else {
         d*=1-2*int(v);h-=d;p-=d<0;
      }
      if(h<0||h>14){walls++;return price;}
    }
    throw runtime_error("ride timeout");
 }
 int solve(const Mask&src,int x,int n,Ctx c,int budget){
    if(budget<=0)return BAD;
    if(!c)return 1;
    if(depth>=950){bounded++;return BAD;}
    Mask m{};copy(src.begin()+x,src.begin()+n,m.begin());n-=x;
    int g=ctx.launch(c),cost=1;T key=suffix(m,n);
    for(int i=0;i<14;i++){
      int launch=(scheme&4)?i+1:14-i;
      if(!(g>>launch&1)){never++;continue;}
      T*pos=slot(key,c,launch,budget);T saved=pos?*pos:0;int s=saved&127;
      if(s==ACTIVE){cycles++;return BAD;}
      if(s>=64&&s-64>=budget){neg++;return BAD;}
      if(s>0&&s<=budget){cost=max(cost,s);continue;}
      if(s>0&&s<64&&((saved>>WK)&((1ULL<<(2*CM))-1))==0)return BAD;
      if(pos)*pos|=ACTIVE;
      depth++;high=max(high,depth);
      uint64_t start=tests;if(++tests>cap){report("limit");exit(3);}
      if(tests%5000000==0)report("part");levels[n]++;
      int e=(launch+1)&~1;bool ext=launch==e;
      macro++;if(!ext)bounce++;
      Mask a=m;int price=1,cc=0,r=ride(a,n,e,ext,price,cc);
      int v=price;
      if(price>budget)v=BAD;
      else if(r<0){
        int h=-1-r,t=len(a);peakN=max(peakN,t);
        if(!t)throw runtime_error("zero return");
        int lo=max(0,t-k),where=lo,win=BAD;
        Ctx dest=0;
        int hi=max(0,t-pref);
        for(int q=hi;q>=lo;q--){
          Ctx target=ctx.move(c,launch,a,t,q,h);
          int w=solve(a,q,t,target,budget-q);
          dest=target;
          if(w+q<BAD){win=w+q;where=q;break;}
          if(q>lo)fallback++;
        }
        v=max(win,price);
        if(v==BAD){if(bad.size()<20000)bad[{m,c}]={a,t,h,dest,lo,e,int(ext)};}
        if(v<BAD)capture.note(key,c,launch,where,v);
        if(where)shifted++;
      }
      if(pos){int weight=63-__builtin_clzll(tests-start);if(v==BAD)*pos=s>0&&s<64?saved:(((saved>>WK)<<WK)|(weight<<7)|(64+budget));else{if(r>=0)*pos=(*pos>>(WK+2*CM))<<(WK+2*CM);*pos=((*pos>>WK)<<WK)|(weight<<7)|v;}} depth--;
      if(v==BAD){rejected[n]++;failed++;return BAD;}
      good++;peak=max(peak,v);cost=max(cost,v);
    }
    return cost;
 }
  void run(){
   Mask m{};
   for(int t=0;t<5;t++){
      if(t)for(int i=0;i<(1<<bits);i++)for(auto&v:tab[i].key)if((v&127)>=64)v=0;
      uint64_t begin=good;
      bad.clear();int q=solve(m,0,0,ctx.init,cutoff);
      if(q<BAD){report("CLOSED",q);capture.metadata(ids);return;}
      report("incomplete");if(good==begin)break;
   }
   Ctx c=ctx.init;int n=0;map<pair<Mask,Ctx>,int> visited;
   while(bad.count({m,c})&&n<300){
      if(visited.count({m,c})){cerr<<"cycle at "<<visited[{m,c}]<<" after "<<n<<"\n";return;}
      auto z=bad[{m,c}];visited[{m,c}]=n++;
      cerr<<n<<" c="<<c<<" e="<<z.e<<" ext="<<z.f<<" h="<<z.h<<" d="<<z.d<<" : ";
      for(int i=0;i<len(m);i++)cerr<<hex<<m[i]<<",";cerr<<dec<<"\n";
      m.fill(0);copy(z.a.begin()+z.d,z.a.begin()+z.n,m.begin());c=z.c;
   }
 }
};
int main(int argc,char**argv){
 capture.startup();ctx.setup(3,3);
 Search s(20,5,0,65);s.pref=argc>1?atoi(argv[1]):3;s.cutoff=argc>2?atoi(argv[2]):43;s.run();
}

