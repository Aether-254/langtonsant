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

enum Dir{N,E,S,W};
constexpr int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
inline void advance(int&x,int&y,int&dir,int bit){
   dir=(dir+(bit?3:1))&3;x+=dx[dir];y+=dy[dir];
}
using Board=array<u16,48>;
struct Visible{
   Board b{};int rank=0;int kind=0;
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
      for(int steps=0;steps<12000;steps++){
         int h=x+y;
         if(h<0||h>14){kind=-1;return;}
         if(x<y){if(x+1!=y||dir!=N)fail("bad west");kind=h;return;}
         int p=(x-y)/2;if(p>=46)fail("out of budget");
         rank=max(rank,p+1);
         if(dir==E&&standard(x,y)){kind=-2;return;}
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
          if(it==ids.end()){ret.lane[a]=65535;continue;}
          ret.lane[a]=it->second;
       }
       if(!initial){result.key=key;result.dst=ret;}return ret;
    }
};

#include <unistd.h>
struct Disk{
   static constexpr u32 B=128,NC=1<<15;
   struct Page{u64 tag=0;Entry rows[B];};
   vector<Page> cache;
   struct Part{FILE*f;u32 size;vector<u64> starts;};
   Part parts[NP];
   u64 reads=0,hits=0,count=0;u32 base[NP]{},selected=0;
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
         base[j]=count+1;count+=s.size;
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
           if(t->rank()<=q&&L.sup(t->left(),l)&&R.sup(t->right(),r)){selected=base[j]+g*B+u32(t-a);return true;}
      }
      return false;
   }
};

struct Checker{
   FILE* graph=nullptr;
   void edge(int v){putbin(graph,u32(v));}
   void saturate(){
     finish(graph);
     vector<u8> mark(disk.count+1);mark[0]=1;
     u64 live=1,done=0,edges=0;
     FILE*input=reader("new/edges.bin");
     for(int i=0;i<400&&done<live;i++){
       rewind(input);
       u64 before=done;for(u32 r=0;r<mark.size();r++){
          bool active=mark[r]==1;
          if(active)mark[r]=2,done++;
          while(true){
             auto x=readbin<u32>(input);
             if(active&&(x&0x7fffffffU)){
               u32 j=x&0x7fffffffU;
               if(j>=mark.size())fail("edge out of range");
               if(!mark[j]){mark[j]=1;live++;}
               edges++;
             }
             if(x&0x80000000U)break;
          }
       }
       if(i%5==0||done==live)cerr<<"round "<<i<<" live="<<live<<" done="<<done<<" delta="<<done-before<<" sec="<<double(clock())/CLOCKS_PER_SEC<<"\n";
       if(done==before&&done!=live)fail("no progress");
     }
     if(done!=live)fail("failed saturation");
     finish(input);
     FILE*out=writer("new/live.bin");if(fwrite(mark.data(),1,mark.size(),out)!=mark.size())fail("save live");finish(out);
     cerr<<"live-stat count="<<live-1<<" edges="<<edges<<"\n";
   }
 
   Disk disk;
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
      if(n-d>5)fail("projection length");if(d>=n)return u64(reverse.at(1))<<15;
      for(int i=n-1;i>d;i--)v=v*32768+b[i];
      auto it=reverse.find(v);if(it==reverse.end())return UINT64_MAX;
      return (u64(it->second)<<15)|b[d];
   }
   struct Image{
      u64 key;int h,d,a,c,lo,hi;Board b;int ports[8]{};
   } im{};
   void prepare(const Board&b,int h,int d,int a,bool root=false){
      sections++;im.h=h;im.d=d;im.a=a;im.c=root?1:0;
      im.lo=low.clip(b,d);im.hi=high.clip(b,d);
      im.key=root?u64(reverse.at(1))<<15:key(b,d);
      im.b.fill(0);copy(b.begin()+d,b.end(),im.b.begin());
      fill(begin(im.ports),end(im.ports),0);
   }
   u64 trials=0,swaps=0,diffs[8]{},lost=0;
   bool can(int left,int right,int q){
      trials++;if(q<=0)return false;
      auto[h,d,a,c]=tuple{im.h,im.d,im.a,im.c};
      Land x=low.closure(left,h,d,im.lo,c);
      if(none_of(begin(x.lane),end(x.lane),[](int z){return z!=0;}))return true;
      Land y=high.closure(right,h,d,im.hi,c);
      if(*max_element(begin(x.lane),end(x.lane))==65535||*max_element(begin(y.lane),end(y.lane))==65535){lost++;return false;}
      for(int shot=1;shot<=14;shot++){
         if(!x.lane[shot]||!y.lane[shot])continue;
         bool permit=d?!(shot&1):(a==h+1)?shot==h:(!(shot&1)||(a!=h&&shot==h));
         if(!permit)continue;
         auto&cost=im.ports[(shot+1)/2];
         if(!cost){Visible v;v.b=im.b;v.ride(shot);cost=v.kind>0?-1:(v.kind==-2?100:0)+v.rank;}
         if(cost<0){
            if(im.key==UINT64_MAX||!disk.covers(im.key,shot,x.lane[shot],y.lane[shot],q))return false;
         }else if(cost%100>q)return false;
      }
      return true;
   }
   void visit(int left,int right,int q){
      if(q<1)fail("nonpositive residual rank");u32 last=0;
      auto[h,d,a,c]=tuple{im.h,im.d,im.a,im.c};
      Land x=low.closure(left,h,d,im.lo,c);
      if(!c&&none_of(begin(x.lane),end(x.lane),[](int z){return z!=0;})){dead++;edge(0x80000000U);return;}
      Land y=high.closure(right,h,d,im.hi,c);
      bool found=false;
      for(int shot=1;shot<=14;shot++){
         if(c&&(L.initial[shot]!=x.lane[shot]||R.initial[shot]!=y.lane[shot]))fail("incorrect root");
         if(!x.lane[shot]||!y.lane[shot])continue;
         bool permit=(d||c)?!(shot&1):(a==h+1)?shot==h:(!(shot&1)||(a!=h&&shot==h));
         if(!permit)continue;
         found=true;edges++;
         auto&cost=im.ports[(shot+1)/2];
         if(!cost){Visible v;v.b=im.b;v.ride(shot);cost=v.kind>0?-1:(v.kind==-2?100:0)+v.rank;}
         if(cost<0){
            active++;if(im.key==UINT64_MAX||!disk.covers(im.key,shot,x.lane[shot],y.lane[shot],q)){
               cerr<<"missing at "<<checks<<" parent ("<<a<<","<<left<<","<<right<<") ret "<<h<<" shift "<<d<<" -> ("<<im.key<<","<<shot<<","<<x.lane[shot]<<","<<y.lane[shot]<<") q="<<q<<"\n";
               fail("incomplete transfer");
            }
            if(last)edge(last);last=disk.selected;
         }else{
            if(cost%100>q)fail("terminal price");
            if(cost>=100)seeds++;else walls++;
         }
      }
      if(!found)dead++;edge(last|0x80000000U);
   }
   void verify(){
      graph=writer("new/edges.bin");prepare(Board{},1,0,0,true);visit(0,0,43);
      for(int j=0;j<NP;j++){
         auto f=reader(name(j)+".cmp");auto of=writer("new/"+name(j)+".cmp");
         u64 previous=UINT64_MAX;int d0=-1;Visible v;
         for(unsigned i=0;i<disk.parts[j].size;i++){
            auto e=readbin<Entry>(f);
            if(!e.left()||!e.right()||e.left()>=int(L.masks.size())||e.right()>=int(R.masks.size()))fail("invalid support");
            if(e.slot()!=previous){
               v.reset(e.key());v.ride(e.shot());riders++;
               if(v.kind<=0)fail("terminal stored");previous=e.slot();d0=-1;
               maxPrice=max(maxPrice,v.rank);
            }
            if(e.rank()<v.rank||e.rank()>43||e.shift()>=e.rank())fail("invalid rank");
            int hi=min({7,e.rank()-1,v.len()-2});
            for(int d=hi;d>e.shift();d--){
                if(d!=d0){d0=d;prepare(v.b,v.kind,d0,e.shot());}
                if(can(e.left(),e.right(),e.rank()-d)){
                   swaps++;diffs[d-e.shift()]++;e.z=(e.z&~(15<<6))|(d<<6);break;
                }
            }
            putbin(of,e);
            if(e.shift()!=d0){d0=e.shift();prepare(v.b,v.kind,d0,e.shot());}
            checks++;visit(e.left(),e.right(),e.rank()-d0);
         }
         finish(f);finish(of);
         if(j%4==3)cerr<<"part "<<j<<" checked="<<checks<<" edges="<<edges<<" reads="<<disk.reads<<" cache="<<disk.hits<<" sec="<<double(clock())/CLOCKS_PER_SEC<<"\n";
      }
      cerr<<"trials="<<trials<<" replacements="<<swaps<<" unknown="<<lost<<" shifts=";for(auto n:diffs)cerr<<n<<",";cerr<<"\n";
      if(checks!=disk.count)fail("bad count");
      cout<<"PASS q=43 rows="<<checks<<" rides="<<riders<<" sections="<<sections<<" maxPrice="<<maxPrice<<" edges="<<edges<<" active="<<active<<" wall="<<walls<<" seed="<<seeds<<" dead="<<dead<<"\n";
      for(auto s:{&low,&high})cout<<(s->top?"high":"low")<<" tests="<<s->tests<<" walks="<<s->walks<<" elapsed="<<s->elapsed<<"\n";
   }
};
int main(){setup();Checker check;check.verify();check.saturate();}

