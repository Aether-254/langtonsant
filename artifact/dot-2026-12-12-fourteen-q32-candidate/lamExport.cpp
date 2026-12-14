#include <bits/stdc++.h>
using namespace std;
using u8=uint8_t;
using u16=uint16_t;
using u32=uint32_t;
using u64=uint64_t;
constexpr int NP=64, DATA=1<<19;
[[noreturn]] static void fail(const string&s){throw runtime_error(s);}
template<class T> T readbin(FILE*f){T t{};if(fread(&t,sizeof t,1,f)!=1)fail("read");return t;}
template<class T> void putbin(FILE*f,T t){if(fwrite(&t,sizeof t,1,f)!=1)fail("write");}
static FILE* reader(const string&s){auto f=fopen(s.c_str(),"rb");if(!f)fail("read "+s);return f;}
static FILE* writer(const string&s){auto f=fopen(s.c_str(),"wbx");if(!f)fail("write "+s);return f;}
static void finish(FILE*f){if(fclose(f))fail("close");}
struct __attribute__((packed)) Entry{
 u64 k;u16 z;
 u64 slot()const{return k>>26;}
 u64 key()const{return slot()>>4;}
 u32 sid()const{return key()>>15;}
 u32 mask()const{return key()&32767;}
 int shot()const{return slot()&15;}
 int left()const{return (k>>10)&65535;}
 int right()const{return ((k&1023)<<6)|(z>>10);}
 int shift()const{return z>>6&15;}
 int rank()const{return z&63;}
 bool same(const Entry&t)const{return k==t.k&&z>>10==t.z>>10;}
 bool operator<(const Entry&t)const{
   if(k!=t.k)return k<t.k;
   if((z>>10)!=(t.z>>10))return z<t.z;
   if(rank()!=t.rank())return rank()<t.rank();
   return shift()>t.shift();
 }
};
static_assert(sizeof(Entry)==10);
struct Dictionary{
 vector<vector<u16>> masks;array<int,15> initial{};
 void load(FILE*f){
   unsigned n=readbin<u32>(f);if(n>65536)fail("count");masks.resize(n);
   for(auto &v:masks){
     unsigned length=readbin<u32>(f);if(length>4096)fail("size");
     int prev=-1;for(unsigned i=0;i<length;i++){int b=readbin<u16>(f);if(b>=4096||prev>=b)fail("bad mask");v.push_back(b);prev=b;}
   }
   for(auto&g:initial){g=readbin<u16>(f);if(g>=int(n))fail("start");}
 }
 bool sup(int a,int b)const{
   if(a==b)return true;
   const auto &x=masks[a],&y=masks[b];
   return x.size()>y.size()&&includes(x.begin(),x.end(),y.begin(),y.end());
 }
} L,R;
u64 suffixes[DATA],original;
void setup(){
 auto f=reader("index.raw");if(readbin<u64>(f)!=0x14a014a0)fail("bad magic");
 original=readbin<u64>(f);
 for(auto&v:suffixes)v=readbin<u64>(f);
 L.load(f);R.load(f);if(fgetc(f)!=EOF)fail("index trailing");finish(f);
}
string name(int p){return "p"+to_string(p);}
using wide=unsigned __int128;
struct Pattern{
   u16 shot=0, rank=0, steps=0, kind=0, finalp=0, finalh=0;
   array<u16,16> care{},flips{};
   array<u16,5> want{};
   auto operator<=>(const Pattern&)const=default;
};
static_assert(sizeof(Pattern)==86);
static map<Pattern,u32>patterns;
static FILE* trace=nullptr;
static u64 patSteps=0;
static int patLen=0,patPrice=0;
static u32 putPattern(const Pattern&p){
   auto [it,newID]=patterns.emplace(p,patterns.size());
   if(it->second>=(1U<<20))fail("pattern count");
   if(newID){
      putbin(trace,p);patSteps+=p.steps;
      patLen=max(patLen,int(p.steps));patPrice=max(patPrice,int(p.rank));
   }
   return it->second;
}
struct LUT{
   unordered_map<u64,u16> index;
   LUT(string side){
      auto f=reader(side+".lut");
      u32 size=readbin<u32>(f);index.reserve(size);
      while(size--){
         auto k=readbin<u64>(f);auto i=readbin<u16>(f);
         if(!index.emplace(k,i).second)fail("duplicate transfer");
      }
      if(fgetc(f)!=EOF)fail("long LUT");
      finish(f);
   }
   u16 operator()(int s,int h,int d,int cv)const{
      if(d>7)fail("shift");
      return index.at(u64(s)<<19 | h<<15 | d<<12 | cv);
   }
};

enum Dir{N,E,S,W};
constexpr int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
inline void advance(int&x,int&y,int&dir,int bit){
   dir=(dir+(bit?3:1))&3;x+=dx[dir];y+=dy[dir];
}
using Board=array<u16,48>;
struct Visible{
   Board b{};Pattern ptn{};int rank=0;int kind=0;
   int len()const{int n=48;while(n&&!b[n-1])--n;return n;}
   void reset(u64 key){
      b.fill(0);b[0]=key&32767;u64 z=suffixes[key>>15];int p=1;
      while(z>1){b[p++]=z&32767;z>>=15;}
      if(z!=1||p>5||((p>1)&&!b[p-1]))fail("malformed visible key");
   }
   bool standard(int x,int y)const{
      int h=x+y,p=(x-y)/2;
      if((h!=2&&h!=4&&h!=6)||p<1)return false;
      int shift=h-2;
      if(((b[p-1]>>shift)&0xf8)!=0xd8||((b[p]>>shift)&0xfe)!=0xf2||((b[p+1]>>shift)&0x3ff)!=0x3b0)return false;
      for(int q=p+2;q<48;q++)if((b[q]>>shift)&0x7ff)return false;
      return true;
   }
   void ride(int shot){
      int x=(shot+1)/2,y=x,dir=E;rank=0;
      ptn={};ptn.shot=2*x;
      Board orig=b;
      for(int steps=0;steps<12000;steps++){
         int h=x+y;
         if(h<0||h>14){kind=-1;ptn.kind=0;ptn.steps=steps+1;return;}
         if(x<y){if(x+1!=y||dir!=N)fail("bad west");kind=h;ptn.kind=h;ptn.steps=steps+1;return;}
         int p=(x-y)/2;if(p>=46)fail("out of budget");
         if(p>=16)fail("long read");
         rank=max(rank,p+1);ptn.rank=rank;
         if(dir==E&&standard(x,y)){kind=-2;ptn.kind=15;ptn.steps=steps;ptn.finalp=p;ptn.finalh=h;return;}
         ptn.care[p]|=1<<h;ptn.flips[p]^=1<<h;
         if(p<5)ptn.want[p]=orig[p]&ptn.care[p];else if(orig[p])fail("long want");
         int bit=(b[p]>>h)&1;b[p]^=1<<h;
         advance(x,y,dir,bit);
      }
      fail("undecided visible walk");
   }
};
u64 hash64(u64 z){
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}

struct Land{
    u16 lane[15]{};
};
struct Observer{
    bool top;
    const Dictionary& dict;
    struct Cache{u32 key=0;Land dst{};};
    vector<Cache> cache;
    map<vector<u16>,int> ids;
    int stamp=0,marks[4096]{};
    u64 tests=0,walks=0,elapsed=0;
    Observer(bool hi,const Dictionary&d):top(hi),dict(d),cache(1<<17){
       for(int i=0;i<int(d.masks.size());i++)if(!ids.emplace(d.masks[i],i).second)fail("duplicate observer support");
    }
    int address(int x,int y)const{
       int h=x+y,j=top?7-x:y;
       if(x>=y||h<0||h>14||j<1||j>3)return -1;
       int u=top?14-h:h;
       if(u<0||u>=2*j)fail("observer address");
       return j*(j-1)+u;
    }
    template<class F>void cells(const F&f)const{
       for(int j=1;j<=3;j++)for(int h=0;h<2*j;h++){
          int x=top?7-j:h-j,y=top?7+j-h:j;
          f(x,y,address(x,y));
       }
    }
    int clip(const Board&b,int d)const{
       if(d==0)return 0;
       int value=0;cells([&](int x,int y,int i){
          x+=d;y-=d;if(x>=y)value|=((b[(x-y)/2]>>(x+y))&1)<<i;
       });return value;
    }
    int project(int b,int d,int value)const{
       if(d==0)return b;
       if(d<3)cells([&](int x,int y,int i){
          x+=d;y-=d;if(x<y){
             int k=address(x,y);if(k<0)fail("lost history");
             value|=((b>>k)&1)<<i;
          }
       });return value;
    }
    Land closure(int sid,int h,int d,int value,bool initial=false){
       int clipped=min(d,3);
       u32 key=((((static_cast<u32>(sid)<<12)|value)<<2)|clipped)<<3|(h>>1);
       auto&result=cache[hash64(key)&(cache.size()-1)];
       if(!initial&&result.key==key)return result.dst;
       tests++;stamp++;
       vector<u16> outside,lanes[15];
       auto exterior=[&](int b){if(marks[b]!=stamp){marks[b]=stamp;outside.push_back(b);}};
       auto walk=[&](int b,int x,int y,int dir){
          walks++;
          for(int t=0;t<512;t++){
             elapsed++;
             int ht=x+y;if(ht<0||ht>14)return;
             if(x==y){
                int u=address(x-1,y);
                if(dir!=E||u<0||ht==0||ht%2)fail("invalid east port");
                int e=ht-((b>>u)&1);lanes[e].push_back(b);return;
             }
             int i=address(x,y);
             if(i<0){exterior(b);return;}
             int bit=(b>>i)&1;b^=1<<i;
             advance(x,y,dir,bit);
          }
          fail("silent cycle");
       };
       if(initial)exterior(0);
       else for(auto b:dict.masks.at(sid)){
           int x=h/2-d,y=h/2+1+d;
           int c=project(b,d,value);
           if(!d&&address(x,y)<0)lanes[h].push_back(c);
           walk(c,x,y,N);
           if(d>=3)break;
       }
       for(unsigned i=0;i<outside.size();i++){
           auto b=outside[i];
           if(top){for(int a=10;a<=14;a+=2)walk(b,4,a-4,E);}
           else{for(int a=1;a<=5;a+=2)walk(b,a-3,3,S);}
       }
       for(int e=2;e<=14;e+=2)if(address(e/2-1,e/2)<0)lanes[e]=outside;
       Land ret;
       for(int a=1;a<=14;a++)if(!lanes[a].empty()){
          auto&v=lanes[a];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
          auto it=ids.find(v);
          if(it==ids.end())fail("unrecorded transfer");
          ret.lane[a]=it->second;
       }
       if(!initial){result.key=key;result.dst=ret;}return ret;
    }
};

#include <unistd.h>
struct Disk{
   static constexpr u32 B=128,NC=1<<14;
   struct Page{u64 tag=0;Entry rows[B];};
   vector<Page> cache;
   struct Part{FILE*f;u32 size;vector<u64> starts;};
   Part parts[NP];u32 base[NP]{},selected=0;
   u64 reads=0,hits=0,count=0;
   Disk():cache(NC){
      for(int j=0;j<NP;j++){
         auto&s=parts[j];auto path=name(j)+".cmp";s.f=reader(path);
         s.size=filesystem::file_size(path)/10;
         if(filesystem::file_size(path)%10)fail("truncated compact");
         Entry prev{};for(u32 i=0;i<s.size;i++){
            auto v=readbin<Entry>(s.f);
            if(v.sid()%NP!=j||!suffixes[v.sid()]||!v.shot()||v.shot()>14)fail("index corruption");
            if(i&&!(prev<v))fail("sort corruption");
            if(i%B==0)s.starts.push_back(v.slot());prev=v;
         }
         base[j]=count;count+=s.size;
      }
   }
   const Entry* get(int j,u32 page){
      u64 tag=u64(page)*NP+j+1;
      auto&p=cache[hash64(tag)&(NC-1)];
      if(p.tag==tag){hits++;return p.rows;}
      reads++;p.tag=tag;auto&s=parts[j];u32 n=min(B,s.size-page*B);
      if(pread(fileno(s.f),p.rows,n*10,u64(page)*B*10)!=n*10)fail("short page");
      return p.rows;
   }
   bool covers(u64 key,int shot,int l,int r,int q){
      int j=(key>>15)%NP;auto&s=parts[j];u64 slot=key*16+shot;
      u32 g=lower_bound(s.starts.begin(),s.starts.end(),slot)-s.starts.begin();
      if(g)g--;
      for(;g<s.starts.size()&&s.starts[g]<=slot;g++){
         auto a=get(j,g);auto b=a+min(B,s.size-g*B);
         auto t=lower_bound(a,b,slot,[](Entry v,u64 k){return v.slot()<k;});
         for(;t!=b&&t->slot()==slot;t++)
           if(t->rank()<=q&&L.sup(t->left(),l)&&R.sup(t->right(),r)){selected=base[j]+g*B+(t-a);return true;}
      }
      return false;
   }
};

struct Checker{
   Disk disk;LUT lo{"low"},hi{"high"};
   FILE*headers=nullptr,*details=nullptr;
   vector<u32> renumber;
   u64 live=0,kept=0;
   u32 pattern=0;
   u64 many[15]{};
   void start(){
      auto f=reader("live.bin");if(readbin<u8>(f)!=2)fail("missing origin");
      for(u32 i=0;i<disk.count;i++){
         auto a=readbin<u8>(f);if(a&&a!=2)fail("unfinished");
         renumber.push_back(a?live++:UINT32_MAX);
      }
      if(fgetc(f)!=EOF||live>=33554432)fail("live count");finish(f);
      headers=writer("heads.bin");details=writer("links.bin");trace=writer("patterns.bin");
   }
   void save(){
      finish(headers);finish(details);finish(trace);
      if(kept!=live)fail("wrong live count");
      cout<<"exported="<<live<<" patterns="<<patterns.size()<<" steps="<<patSteps
          <<" len="<<patLen<<" price="<<patPrice<<" fanout=";
      for(auto n:many)cout<<n<<",";cout<<"\n";
   }
   void head(const Entry&e){
      wide b=e.mask(),t=suffixes[e.sid()];int n=15;
      while(t>1){b|=wide(t&32767)<<n;n+=15;t>>=15;}
      wide v=(b<<42)|(wide(e.rank())<<36)|(u64(e.right())<<20)|(e.left()<<4)|e.shot();
      if(n>75||v>>117)fail("bad header");
      if(fwrite(&v,15,1,headers)!=1)fail("header write");
   }
   Observer low{false,L},high{true,R};
   unordered_map<u64,u32> reverse;
   u64 checks=0,active=0,dead=0,edges=0,walls=0,seeds=0,riders=0,sections=0;
   int maxPrice=0;
   Checker(){
      for(u32 j=0;j<DATA;j++)if(suffixes[j]){
         if(!reverse.emplace(suffixes[j],j).second)fail("duplicate suffix");
      }
   }
   u64 key(const Board&b,int d)const{
      u64 v=1;int n=b.size();while(n&&!b[n-1])n--;
      if(n-d>5||d>=n)fail("projection length");
      for(int i=n-1;i>d;i--)v=v*32768+b[i];
      auto it=reverse.find(v);if(it==reverse.end())return UINT64_MAX;
      return (u64(it->second)<<15)|b[d];
   }
   struct Image{
      u64 key;int h,d,a,c,lo,hi;Board b;int ports[8]{};u32 codes[8]{};
   } im{};
   void prepare(const Board&b,int h,int d,int a,bool root=false){
      sections++;im.h=h;im.d=d;im.a=a;im.c=root?1:0;
      im.lo=low.clip(b,d);im.hi=high.clip(b,d);
      im.key=root?u64(reverse.at(1))<<15:key(b,d);
      im.b.fill(0);copy(b.begin()+d,b.end(),im.b.begin());
      fill(begin(im.ports),end(im.ports),0);
   }
   void visit(int left,int right,int q){
      if(q<1)fail("nonpositive residual rank");
      auto[h,d,a,c]=tuple{im.h,im.d,im.a,im.c};
      Land x=low.closure(left,h,d,im.lo,c);
      
      Land y{};if(c||any_of(begin(x.lane),end(x.lane),[](int z){return z!=0;}))y=high.closure(right,h,d,im.hi,c);
      u32 out[14]{};int arity=0;
      u64 v=0;
      if(!c)v=pattern|(u64(lo(left,h,d,im.lo))<<20)|(u64(hi(right,h,d,im.hi))<<36)|(u64(d)<<52);
      for(int shot=14;shot;--shot){
         if(c&&(L.initial[shot]!=x.lane[shot]||R.initial[shot]!=y.lane[shot]))fail("incorrect root");
         if(!x.lane[shot]||!y.lane[shot])continue;
         bool permit=(d||c)?!(shot&1):(a==h+1)?shot==h:(!(shot&1)||(a!=h&&shot==h));
         if(!permit)continue;
         edges++;
         auto&cost=im.ports[(shot+1)/2];
         if(!cost){Visible v;v.b=im.b;v.ride(shot);if(v.kind<=0)im.codes[(shot+1)/2]=(1U<<25)|putPattern(v.ptn);cost=v.kind>0?-1:(v.kind==-2?100:0)+v.rank;}
         if(cost<0){
            active++;if(im.key==UINT64_MAX||!disk.covers(im.key,shot,x.lane[shot],y.lane[shot],q)){
               cerr<<"missing at "<<checks<<" parent ("<<a<<","<<left<<","<<right<<") ret "<<h<<" shift "<<d<<" -> ("<<im.key<<","<<shot<<","<<x.lane[shot]<<","<<y.lane[shot]<<") q="<<q<<"\n";
               fail("incomplete transfer");
            }
            auto z=renumber.at(disk.selected);if(z==UINT32_MAX)fail("not live");out[arity++]=z;
         }else{
            if(cost%100>q)fail("terminal price");
            if(cost>=100)seeds++;else walls++;out[arity++]=im.codes[(shot+1)/2];
         }
      }
      if(!arity)dead++;
      many[arity]++;
      putbin(details,v|(u64(arity)<<55));
      for(int i=0;i<arity;i++)putbin(details,out[i]);
   }
   void verify(){
      start();prepare(Board{},1,0,0,true);visit(0,0,43);
      for(int j=0;j<NP;j++){
         auto f=reader(name(j)+".cmp");
         u64 previous=UINT64_MAX;int d0=-1;Visible v;
         for(unsigned i=0;i<disk.parts[j].size;i++){
            auto e=readbin<Entry>(f);
            if(!e.left()||!e.right()||e.left()>=int(L.masks.size())||e.right()>=int(R.masks.size()))fail("invalid support");
            if(renumber.at(checks++)==UINT32_MAX)continue;
            kept++;head(e);
            if(e.slot()!=previous){
               v.reset(e.key());v.ride(e.shot());pattern=putPattern(v.ptn);riders++;
               if(v.kind<=0)fail("terminal stored");previous=e.slot();d0=-1;
               maxPrice=max(maxPrice,v.rank);
            }
            if(e.rank()<v.rank||e.rank()>43||e.shift()>=e.rank())fail("invalid rank");
            if(e.shift()!=d0){d0=e.shift();prepare(v.b,v.kind,d0,e.shot());}
            visit(e.left(),e.right(),e.rank()-d0);
         }
         finish(f);
         if(j%4==3)cerr<<"part "<<j<<" checked="<<checks<<" edges="<<edges<<" reads="<<disk.reads<<" cache="<<disk.hits<<" sec="<<double(clock())/CLOCKS_PER_SEC<<"\n";
      }
      if(checks!=disk.count)fail("bad count");
      cout<<"PASS q=43 rows="<<checks<<" rides="<<riders<<" sections="<<sections<<" maxPrice="<<maxPrice<<" edges="<<edges<<" active="<<active<<" wall="<<walls<<" seed="<<seeds<<" dead="<<dead<<"\n";
      for(auto s:{&low,&high})cout<<(s->top?"high":"low")<<" tests="<<s->tests<<" walks="<<s->walks<<" elapsed="<<s->elapsed<<"\n";
   }
};
int main(){setup();Checker check;check.verify();check.save();}

