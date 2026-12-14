// Untrusted witness producer for the single-column roof extension.
// g++ -std=c++20 -O3 make_raised_rows.cpp -o make_raised_rows
// ./make_raised_rows ../energy17/energy.bin raised.bin
//
// Row budget 17 is reserved for the original cut. Every projection by at
// least one column retires that permission. Reuse a base-table west lane
// when its exact mask and budget fit. The checker recomputes all claims;
// neither success nor failure of the search is a proof. Output is encoded
// as in the original witness, except that mask parity is not assumed.
#include <bits/stdc++.h>
using namespace std;
constexpr int MAXCOLS=32;
constexpr int WIDTH=12;
using Mask=array<uint16_t,MAXCOLS>;
static const int C[]={1626,1360,1776,1440,1920,1536};
uint64_t mix64(uint64_t a){a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;a=(a^(a>>27))*0x94d049bb133111ebULL;return a^(a>>31);}
struct H{size_t operator()(const Mask&m)const{
 uint64_t x=0x254512ab3a8f9ULL;
 for(int i=0;i<MAXCOLS;i+=4){uint64_t z;memcpy(&z,m.data()+i,8);x=mix64(x^z);}return x;
}};
bool seed(const Mask&m,int x,int h){
  if(h<2||h>WIDTH-8||x+6>MAXCOLS)return false;
  int shift=h-2;for(int i=x;i<x+6;++i)if(((m[i]>>shift)&2047)!=C[i-x])return false;
  for(int i=x+6;i<MAXCOLS;++i)if((m[i]>>shift)&2047)return false;
  return true;
}
struct Out{int tag;int n;int mx;int h;};
Out replay(Mask &m,int h){
 int x=0,mx=0,d=1;
 for(int t=0;t<2048;++t){
   if(x<0)return {0,t,mx,h};
   if(x>=MAXCOLS)return {4,t,mx,h};
   if(d==1&&seed(m,x,h))return {h==2?2:3,t,mx,h};
   mx=max(mx,x);uint16_t &a=m[x];int v=d*(2*((a>>h)&1)-1);a^=1<<h;h+=v;
   if(h<0||h>WIDTH)return {1,t+1,mx,h};
   d=v*(1-2*((a>>h)&1));a^=1<<h;h+=d;x+=d;
   if(h<0||h>WIDTH)return {1,t+1,mx,h};
 }
 return {4,2048,mx,h};
}
int len(const Mask&m){int j=MAXCOLS;while(j>0&&!m[j-1])--j;return j;}
Mask drop(const Mask&m,int k){Mask z{};copy(m.begin()+k,m.end(),z.begin());return z;}

bool higher(const Mask&a,const Mask&b){
 for(int j=MAXCOLS-1;j>=0;j--)if(a[j]!=b[j])return ((a[j]^0x2aaa) > (b[j]^0x2aaa));
 return false;
}
int diag(const Mask &m,int j){
 int s=0;for(int h=j;h<=WIDTH;h++)if(m[h-j]>>h&1)s+=1-2*(h&1);return s&3;
}

int K;vector<int> gate;
int ix(int j,int h){return j*(j-1)/2+h;}
int signature(uint64_t m,int e){
 int s=0;
 for(int j=1;j<=K;j++){
   int v=(j>e?2:j==e?1:0);
   for(int h=0;h<j;h++)if(m>>ix(j,h)&1)v-=1-2*(h&1);
   s|=(v&3)<<(2*(j-1));
 }return s;
}

vector<vector<int>> western;
void initwest(const vector<uint64_t>&all){
 int classes=K/2+1;
 western.assign(classes+1,vector<int>(1<<(2*K)));
 western.back()=gate;
 for(int cl=0;cl<classes;cl++){
   unordered_set<uint64_t> top;
   vector<uint64_t> q;
   auto add=[&](uint64_t b){
     if(top.insert(b).second){
       q.push_back(b);western[cl][signature(b,WIDTH)]|=65535<<(K+1);
     }
   };
   auto ride=[&](int h,int j,int d,uint64_t b){
     for(int t=0;t<1024;t++){
       if(h<0)return;
       if(j==K+1){add(b);return;}
       if(h==j){if((h&1)||d!=0)abort();western[cl][signature(b,h)]|=1<<h;return;}
       int i=ix(j,h);int c=(b>>i)&1;b^=1ULL<<i;
       d=(d+2*c+3)%4;h+=d<2?1:-1;j+=(d==1)-(d==3);
     }
     abort();
   };
   for(auto b:all)if(cl==K/2)add(b);else ride(cl*2,cl*2+1,2,b);
   for(size_t i=0;i<q.size();++i)for(int h=1;h<K;h+=2)ride(h,K,3,q[i]);
   cout<<"cl="<<cl<<" top="<<top.size()<<" Nrel=";
   for(int e=2;e<=WIDTH;e+=2){
     int nn=0;for(int v:western[cl])nn+=(v>>e)&1;
     cout<<nn<<" ";
   }
   cout<<endl;
 }
}
void tri(int k){
 K=k;gate.resize(1<<2*K);
 if(!K){gate[0]=65535;return;}
 unordered_set<uint64_t> seen;vector<uint64_t>q;
 auto add=[&](uint64_t m,int h){
   if(seen.insert(m).second){
    q.push_back(m);
    if(K<WIDTH)gate[signature(m,WIDTH)] |= (65535<< (K+1))&65535;
   }
   if(h>0)gate[signature(m,h)]|=1<<h;
 };
 add(0,0);
 for(size_t p=0;p<q.size();p++){
   if(q.size()>3000000){cout<<"tri cap"<<endl;exit(0);}
   for(int a=0;a<K;a++){
     int h=a,j=(h&1)?K:a+1,d=(h&1)?3:2;uint64_t b=q[p];
     for(int t=0;t<1024;t++){
       if(h<0)break;
       if(j==K+1){add(b,0);break;}
       if(h==j){if((h&1)||d!=0)abort();add(b,h);break;}
       if(t==1023){cerr<<"timeout in triangle"<<endl;abort();}
       int i=ix(j,h);int c=b>>i&1;b^=1ULL<<i;
       d=(d+2*c+3)%4;h+=d<2?1:-1;j+=(d==1)-(d==3);
     }
   }
 }
 cout<<"K="<<K<<" states="<<q.size()<<" sigs="<<gate.size()<<" allowed=";
 for(int j=2;j<=WIDTH;j+=2){int cnt=0;for(int g:gate)cnt+=(g>>j)&1;cout<<cnt<<" ";}
 cout<<" empty="<<gate[0]<<endl;initwest(q);
}
int allowed(const Mask&m){
 int s=0;
 for(int j=1;j<=K;j++)s|=diag(m,j)<<(2*(j-1));
 return gate[s];
}



const int BAD=31;
struct Cell {
  uint64_t key:53=0,cost:5=BAD,fail:5=0,active:1=0;
};
struct PairOpt {int id=-1;uint16_t a=0;uint8_t lane=0,d=0;};
struct Action {
 int16_t tag=-1,peak=1,out=0,proj=BAD,fail=0,depth=0;
 int direct=-1;
 vector<PairOpt> opts;
};
struct Row {
 Mask z{};
 array<Action,WIDTH/2> act;
 uint16_t gateIdx=0;
};
struct Search{
 int policy,ep,stop,bits;
 vector<Cell> cells;
 unordered_map<Mask,int,H> ids;
 deque<Row> rows;
 long long calls=0,checked=0,visits=0,pairs=0,cycles=0,rejected=0,projs=0,ok=0,returns=0,firstBad=0;
 uint64_t extra=0;int longest=0,depth=0,maxdepth=0,mx=0,mxl=0,peak=0,first=0;
 Search(int n,int policy,int ep,int lim):policy(policy),ep(ep),stop(lim),bits(n),cells(1ULL<<n){
  ids.reserve(50000);
 }
 void report(const string&where,int tag=0){
   cout<<where<<" tag="<<tag<<" extra="<<extra<<" keys="<<visits<<" found="<<ok<<" calls="<<calls<<" checked="<<checked
       <<" rows="<<rows.size()<<" actions="<<pairs<<" returns="<<returns<<" proj="<<projs
       <<" cyc="<<cycles<<" fail="<<rejected<<" maxdep="<<maxdepth<<" len="<<mxl<<" replay="<<longest
       <<" X="<<mx<<" peak="<<peak<<endl;
 }
 Cell& lookup(int id,int lane,int a,int b) {
   uint64_t key=1+((uint64_t(id)<<20)|(uint64_t(lane)<<15)|a);
   if(b==17)key|=1ull<<45;
   auto i=mix64(key)&(cells.size()-1);
   while(cells[i].key && cells[i].key!=key)i=(i+1)&(cells.size()-1);
   if(!cells[i].key){
     if(++visits>(long long)(cells.size()*0.73)){report("cap");exit(2);}
     cells[i].key=key;
   }
   return cells[i];
 }
 int intern(const Mask&m){
   auto [it,added]=ids.emplace(m,int(rows.size()));
   if(added){
      if(rows.size()>800000){report("rowcap");exit(2);}
      rows.emplace_back();auto& r=rows.back();r.z=m;
      int s=0;
      for(int j=1;j<=K;j++){
        int v=0;
        for(int h=j+1;h<=WIDTH;h++)v+=((m[h-j-1]>>h)&1)*(1-2*(h&1));
        s|=(v&3)<<(2*(j-1));
      }
      r.gateIdx=s;mxl=max(mxl,len(m));
   }
   return it->second;
 }
 int sigAt(int id,int a){
   int s=rows[id].gateIdx;
   for(int j=1;j<=K;j++)if((a>>j)&1){
      int k=2*(j-1),old=(s>>k)&3;
      s^=(old^((old+1-2*(j&1))&3))<<k;
   }
   return s;
 }
 int west(int d,int h){
   if(!ep)return 8+K/2+1;
   if(d==1)return 8+min(K/2,h/2);
   return 8+(h+d>K?K/2:K/2+1);
 }
 int pairStep(int id,int a,int h,int d,int budget){
    int u=d*(2*((a>>h)&1)-1);a^=1<<h;h+=u;
    if(budget==17&&h==13&&d==1){extra++;return solve(id,west(1,12),a,budget);}
    if(h<0||h>WIDTH)return 1;
    d=u*(1-2*((a>>h)&1));a^=1<<h;h+=d;
    if(h<0||h>WIDTH)return 1;
    return solve(id,d>0?h/2:west(1,h),a,budget);
 }
 Action& prep(int id,int e) {
    auto &r=rows[id];auto& p=r.act[e/2-1];
    if(p.tag!=-1)return p;
    pairs++;
    if(!(allowed(r.z)>>e&1)){p.tag=5;return p;}
    auto b=r.z;auto [tag,t,x,h]=replay(b,e);
    longest=max(longest,t);mx=max(mx,x);p.peak=x+2;
    if(tag==4){report("oversize");exit(4);}
    p.tag=tag;
    if(tag)return p;
    ++returns;
    if(!higher(b,r.z))throw runtime_error("non-lex return");
    p.out=h;
    p.direct=intern(b);
    for(int j=len(b)-1;j>=0;j--){
      auto c=drop(b,j+1);
      bool inc=higher(c,r.z);
      if(policy==0&&!inc)continue;
      if(policy==2&&!inc)continue;
      if(policy==5&&j+1>3)continue;
      p.opts.push_back(PairOpt{intern(c),b[j],uint8_t(west(j+1,h)),uint8_t(j+1)});
      if(policy==0)break;
    }
    if(policy==3) reverse(p.opts.begin(),p.opts.end());
    if(policy==4)stable_partition(p.opts.begin(),p.opts.end(),[&](auto q){return higher(rows[q.id].z,r.z);});
    return p;
 }
 int branch(int id,int lane,int a,int b){
    if(lane>=8){
       int sig=sigAt(id,a),charge=1;
       int g=western[lane-8][sig];
       for(int j=1;j<=WIDTH/2;j++){
          int e=(ep==2||ep==3)?WIDTH+2-2*j:2*j;
          if(!(g>>e&1))continue;
          int v=pairStep(id,a,e,1,b);if(v>b)return BAD;charge=max(charge,v);
       }
       return charge;
    }
    Action& p=prep(id,lane*2);
    if(p.peak>b)return BAD;
    if(p.tag)return p.peak;
    if(p.proj<=b)return max<int>(p.peak,p.proj);
    if(p.fail<b&&p.depth==0){
       p.depth++;
       for(auto& q:p.opts){
          if(q.d>=b)continue;
          int v=solve(q.id,q.lane,q.a,b-q.d)+q.d;
          if(v<=b){
             p.proj=v;projs++;p.depth--;
             return max<int>(p.peak,v);
          }
       }
       p.depth--;p.fail=b;
    }
    if(policy==0&&p.opts.size())return BAD;
    return max<int>(p.peak,pairStep(p.direct,a,p.out,-1,b));
 }
 int solve(int id,int lane,int a,int b){
    if(b<=0)return BAD;
    calls++;Cell&c=lookup(id,lane,a,b);
    if(c.cost<=b)return c.cost;
    if(c.fail>=b)return BAD;
    if(c.active){cycles++;return BAD;}
    c.active=1;depth++;maxdepth=max(depth,maxdepth);
    if(++checked%5000000==0)report("part",b);
    if(checked>stop*1000000LL||depth>25000){report("limit");exit(3);}
    int v=branch(id,lane,a,b);
    c.active=0;depth--;
    if(v<=b){if(c.cost==BAD)ok++;peak=max(peak,v);c.cost=v;}
    else {c.fail=b;rejected++;}
    return v;
 }
 struct Node{
   int id,q,low=-1;
   array<vector<uint16_t>,12> l;
   array<int,7> next{0},tag{0};
 };
 vector<uint64_t> oracle;
 int oldcount=0;
 uint64_t pack(int id,int l,int a){
    return ((uint64_t(id)<<17)|(uint64_t(l)<<13)|a)<<22;
 }
 void readbase(const string &path){
    ifstream f(path,ios::binary);
    if(!f)throw runtime_error("base");
    auto get=[&](){
       int x=f.get(),y=f.get();if(x<0||y<0)throw runtime_error("eof");
       return x+256*y;
    };
    oracle.reserve(620000);
    while(f.peek()!=EOF){
      Mask m;for(auto&c:m)c=get();
      auto it=ids.find(m);int id=it==ids.end()?-1:it->second;
      if(oldcount>=65536)throw runtime_error("oversized base");
      int q=get();get();for(int j=0;j<12;j++)get();
      for(int l:{8,9,10,11,1,2,3,4,5,6}){
        int n=get();
        for(int j=0;j<n;j++){int a=get();
          if(id>=0&&l>=8&&q<17)oracle.push_back(pack(id,l,a)|(uint64_t(q)<<16)|oldcount);
        }
      }
      oldcount++;
    }
    sort(oracle.begin(),oracle.end());
    cout<<"old="<<oldcount<<" oracle="<<oracle.size()<<endl;
 }
 int base(int id,int l,int a,int budget){
    uint64_t k=pack(id,l,a);
    auto it=lower_bound(oracle.begin(),oracle.end(),k);
    if(it==oracle.end()||*it>=k+(1ULL<<22)||int((*it>>16)&63)>budget)return -1;
    return *it&65535;
 }
 void extract(int cap,int mode,ostream &out){
   int hits=0,wide=0,bonus=0;
   deque<Node> data;
   set<int> once;
   deque<uint64_t> todo;
   unordered_set<uint64_t> seen;
   unordered_map<uint64_t,int> nr;
   long long projN=0,eastN=0,westN=0,actionN=0;
   int maxq=0,maxv=0,invalid=0;
   auto row=[&](int id,int b){
      auto[u,ok]=nr.emplace((uint64_t(id)<<16)|b,int(nr.size()));
      if(ok){data.emplace_back();data.back().id=id;data.back().q=b;once.insert(id);}
      return u->second;
   };
   auto add=[&](int r,int l,int a) {
      uint64_t k=(uint64_t(r)<<20)|(l<<15)|a;
      if(!seen.insert(k).second)return;
      if(seen.size()>5000000){cout<<"extract exceeds 5M"<<endl;exit(2);}
      auto&w=data[r];
      if(w.low<0)w.low=a&1;
      if(w.low!=(a&1))invalid++;
      auto& c=lookup(w.id,l,a,w.q);
      if(c.cost>w.q){cout<<"bad id "<<w.id<<" lane "<<l<<" q="<<w.q<<" actual="<<c.cost<<endl;throw runtime_error("invalid proof");}
      if(l>=8)westN++;else eastN++;
      w.l[l].push_back(a);
      todo.push_back(k);
   };
   auto step=[&](int r,int a,int h,int d){
     int u=d*(2*((a>>h)&1)-1);a^=1<<h;h+=u;
     if(data[r].q==17&&h==13&&d==1){bonus++;add(r,10,a);return;}
     if(h<0||h>WIDTH)return;
     d=u*(1-2*((a>>h)&1));a^=1<<h;h+=d;
     if(h<0||h>WIDTH)return;
     add(r,d>0?h/2:west(1,h),a);
   };
   add(row(0,cap),ep?8+K/2:8+K/2+1,0);
   while(!todo.empty()){
      auto key=todo.front();todo.pop_front();
      int r=key>>20,l=(key>>15)&31,a=key&32767;
      auto&w=data[r];
      int id=w.id,b=w.q;
      maxq=max(maxq,b);
      if(l>=8){
        int sig=sigAt(id,a);int g=western[l-8][sig];
        for(int e=2;e<=WIDTH;e+=2)if(g>>e&1)step(r,a,e,1);
      }else{
        auto&p=prep(id,l*2);
        auto&tag=w.tag[l-1];auto&nx=w.next[l-1];
        if(!tag){
          actionN++;
          if(p.tag){tag=p.tag==5?98:99;continue;}
          int best=-1,bestScore=-10000000;
          for(auto &q:p.opts){
            int bx=base(q.id,q.lane,q.a,b-q.d);
            if(bx>=0){tag=q.d;nx=-bx-1;hits++;break;}
          }
          if(tag)continue;
          for(int i=0;i<(int)p.opts.size();i++){
             auto& q=p.opts[i];auto& c=lookup(q.id,q.lane,q.a,b-q.d);
             if(c.cost+q.d>b)continue;
             int score=mode==0?int(q.d):mode==1?-int(q.d):mode==2?-int(c.cost)*32-int(q.d):int(q.d)*128-int(c.cost);
             if(score>bestScore){bestScore=score;best=i;}
          }
          if(best>=0){
             auto&q=p.opts[best];auto&c=lookup(q.id,q.lane,q.a,b-q.d);
             tag=q.d;
             nx=row(q.id,mode==3?c.cost:b-q.d);
             add(nx,q.lane,q.a);projN++;
          }else{
             tag=-1;
             nx=row(p.direct,b);
          }
        }
        if(tag==-1)step(nx,a,p.out,-1);
      }
   }
   vector<int> order,remap(data.size());
    for(int w:{1,0})for(int i=0;i<(int)data.size();i++)if((data[i].q==17)==w){
      if(w)wide++;
      remap[i]=order.size();order.push_back(i);
    }
    cout<<"wide="<<wide<<" baseHits="<<hits<<" bonus="<<bonus<<endl;
    auto put16=[&](uint32_t v){
     if(v>65535)throw runtime_error("word overflow");
     out.put(char(v&255));out.put(char(v>>8));
   };
   for(int index:order){auto&v=data[index];
      for(auto c:rows[v.id].z)put16(c);
      put16(v.q);put16(0);
      for(int i=0;i<6;++i){
        int t=v.tag[i],d=t==98?15:t>=1&&t<=14?t:0;
        if(t>=15&&t<98)throw runtime_error("excessive projection");
        int next=v.next[i]<0?int(data.size())+(-1-v.next[i]):remap[v.next[i]];
        unsigned code=next*16u+d;
        put16(code&65535);put16(code>>16);
      }
      for(int i:{8,9,10,11,1,2,3,4,5,6}){
        auto&l=v.l[i];maxv=max<int>(maxv,l.size());
        sort(l.begin(),l.end());
        put16(l.size());for(auto a:l)put16(a);
      }
   }
   if(!out)throw runtime_error("short write");
   cout<<"extract mode="<<mode<<" rows="<<data.size()<<" distinct="<<once.size()<<" W="<<westN<<" E="<<eastN<<" high="<<maxq<<" proj="<<projN<<" actions="<<actionN<<" maxcard="<<maxv<<" invalid="<<invalid<<endl;
 }

};
int main(int argc,char**argv){
 if(argc!=3){cerr<<"usage: make_raised_rows BASE.bin OUTPUT.bin\n";return 2;}
 if(ifstream(argv[2]).good()){cerr<<"output exists\n";return 2;}
 tri(4);Search s(22,4,1,12);
 int v=s.solve(s.intern({}),10,0,17);
 s.report(v<=17?"WON":"FAIL",v);
 if(v!=17)return 1;
 s.readbase(argv[1]);
 ofstream out(argv[2],ios::binary);
 s.extract(17,3,out);
}

